module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.ComplexityChains
public import Papers.arxiv_2202_00920.RootedInTree

/-!
# The Tree of Numerical Semigroups with Fixed Multiplicity and Complexity

This module formalizes the first half of Section 4 of J. I. García-García, M. A. Moreno-Frías,
J. C. Rosales, and A. Vigneron-Tenorio, *The complexity of a numerical semigroup*
(`main.tex`, arXiv:2202.00920), on canonical `AddSubmonoid ℕ`
numerical semigroups and `Digraph` trees.

It develops the fixed-multiplicity family $\mathcal{L}_m$, the stabilized $\gamma$-step sequence
$S_n$ ending at $\{0, m, \to\}$, the tree $G(m)$ on $\mathcal{L}_m$ for $m \ge 2$ (connecting both
to `Digraph.IsRootedInTree` and `Digraph.IsRootedTree`), the characterization of complexity
levels via root-path lengths, the characterization of children in $G(m)$ via minimal
generators above $(\lfloor F(T)/m(T) \rfloor + 1)m$, and $C(S) = d(S) + 1$.

## Main declarations

- `ordinarySemigroup`, `fixedMultiplicitySemigroups`,
  `gammaStepSeq`, `corollary27_gammaStepSeq`.
- `multiplicityDigraph`, `multiplicityRoot`,
  `corollary28_isRootedInTree`, `corollary28_reverse_isRootedTree`,
  `corollary28_complexity_eq_set_path_length`,
  `corollary28_complexity_eq_set_path_length_sub_one`.
- `eraseGeneratorsSubmonoid`, `childrenThreshold`,
  `proposition29_children_eq`,
  `proposition32_numericalComplexity_eq_treeDepth_add_one`.

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920, lines 536–644).

- Lines 538–550: `ordinarySemigroup`, `fixedMultiplicitySemigroups`, `gammaStepSeq`.
- : `corollary27_gammaStepSeq`.
- Line 573: `multiplicityDigraph`, `multiplicityRoot`.
- : `corollary28_isRootedInTree`, `corollary28_reverse_isRootedTree`,
  `corollary28_complexity_eq_set_path_length`,
  `corollary28_complexity_eq_set_path_length_sub_one`.
- : `eraseGeneratorsSubmonoid`, `childrenThreshold`,
  `proposition29_children_eq`.
- : `proposition32_numericalComplexity_eq_treeDepth_add_one`.

## Formalization Notes

- Line 573 defines $G(m)$ for $m \in \{0, 1\}$, a typographical inversion of
  $m \in \mathbb{N} \setminus \{0, 1\}$ (`2 ≤ m`); formalization proves the tree structure for
  `2 ≤ m`.
- Line 641 prints $G(S) = d(S) + 1$ in place of $C(S) = d(S) + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid Digraph

section OrdinaryAndFixedMultiplicity

/-- The ordinary numerical semigroup `{0, m, →}` associated to `m : ℕ`. -/
def ordinarySemigroup (m : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ m ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb) <;>
      [exact Or.inl rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)]

/-- Underlying-set identity for `ordinarySemigroup`. -/
theorem coe_ordinarySemigroup (m : ℕ) :
    (ordinarySemigroup m : Set ℕ) = {n : ℕ | n = 0 ∨ m ≤ n} :=
  rfl

/-- Membership characterization for `ordinarySemigroup`. -/
@[simp, grind =]
theorem mem_ordinarySemigroup_iff (m n : ℕ) :
    n ∈ ordinarySemigroup m ↔ n = 0 ∨ m ≤ n :=
  Iff.rfl

/-- At `m = 0`, `ordinarySemigroup 0 = ⊤`. -/
@[simp]
theorem ordinarySemigroup_zero : ordinarySemigroup 0 = ⊤ := by
  ext n; simp

/-- At `m = 1`, `ordinarySemigroup 1 = ⊤`. -/
@[simp]
theorem ordinarySemigroup_one : ordinarySemigroup 1 = ⊤ := by
  ext n; simp; omega

/-- Every `ordinarySemigroup m` is a numerical semigroup. -/
theorem isNumericalSemigroup_ordinarySemigroup (m : ℕ) :
    (ordinarySemigroup m).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨m, fun _ hn ↦ Or.inr hn⟩

/-- For `1 ≤ m`, `ordinarySemigroup m` has multiplicity `m`. -/
@[simp]
theorem numericalMultiplicity_ordinarySemigroup {m : ℕ} (hm : 1 ≤ m) :
    (ordinarySemigroup m).numericalMultiplicity = m := by
  refine le_antisymm (numericalMultiplicity_le (Or.inr le_rfl) hm) ?_
  have hmem := numericalMultiplicity_mem (isNumericalSemigroup_ordinarySemigroup m)
  have hpos := numericalMultiplicity_pos (isNumericalSemigroup_ordinarySemigroup m)
  exact (mem_ordinarySemigroup_iff m _).mp hmem |>.resolve_left hpos.ne'

/-- For `2 ≤ m`, `ordinarySemigroup m ≠ ⊤`. -/
theorem ordinarySemigroup_ne_top {m : ℕ} (hm : 2 ≤ m) : ordinarySemigroup m ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ ordinarySemigroup m := htop.symm ▸ trivial
  rw [mem_ordinarySemigroup_iff] at h1
  omega

/-- For `2 ≤ m`, `ordinarySemigroup m` has Frobenius number `m - 1`. -/
theorem numericalFrobenius_ordinarySemigroup {m : ℕ} (hm : 2 ≤ m) :
    (ordinarySemigroup m).numericalFrobenius = ((m - 1 : ℕ) : ℤ) :=
  (numericalFrobenius_eq_natCast_iff _ _).mpr
    ⟨by rw [mem_ordinarySemigroup_iff]; omega, fun _ hk ↦ Or.inr (by omega)⟩

/-- For `1 ≤ m`, `ordinarySemigroup m` is an ordinary numerical semigroup. -/
theorem isOrdinaryNumerical_ordinarySemigroup {m : ℕ} (hm : 1 ≤ m) :
    IsOrdinaryNumerical (ordinarySemigroup m) := by
  rw [isOrdinaryNumerical_iff, numericalMultiplicity_ordinarySemigroup hm]
  exact ⟨isNumericalSemigroup_ordinarySemigroup m, coe_ordinarySemigroup m⟩

/-- Any ordinary numerical semigroup equals `ordinarySemigroup S.numericalMultiplicity`. -/
theorem ordinarySemigroup_eq_of_isOrdinaryNumerical {S : AddSubmonoid ℕ}
    (hS : IsOrdinaryNumerical S) : S = ordinarySemigroup S.numericalMultiplicity := by
  ext n
  rw [← SetLike.mem_coe, hS.2, mem_ordinarySemigroup_iff]
  rfl

/-- For `2 ≤ m`, `ordinarySemigroup m` has complexity `1`. -/
theorem numericalComplexity_ordinarySemigroup {m : ℕ} (hm : 2 ≤ m) :
    numericalComplexity (ordinarySemigroup m) = 1 :=
  (proposition18_numericalComplexity_eq_one_iff
    (isNumericalSemigroup_ordinarySemigroup m)).mpr
    ⟨isOrdinaryNumerical_ordinarySemigroup (by omega), ordinarySemigroup_ne_top hm⟩

/-- For `2 ≤ m`, the minimal generating set of `ordinarySemigroup m` is `[m, 2 * m)`. -/
theorem minimalGenerators_ordinarySemigroup {m : ℕ} (hm : 2 ≤ m) :
    (ordinarySemigroup m).minimalGenerators = Set.Ico m (2 * m) := by
  ext g
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff, Set.mem_Ico]
  simp only [mem_ordinarySemigroup_iff]
  constructor
  · rintro ⟨hg0 | hgm, hg_pos, hnd⟩
    · omega
    · refine ⟨hgm, ?_⟩
      by_contra! hge
      exact hnd m (Or.inr le_rfl) (g - m) (Or.inr (by omega)) (by omega) (by omega) (by omega)
  · rintro ⟨hlo, hhi⟩
    refine ⟨Or.inr hlo, by omega, fun a ha b hb ha0 hb0 ↦ ?_⟩
    rcases ha with rfl | ham <;> rcases hb with rfl | hbm <;> omega

/-- The set `L_m` of numerical semigroups with fixed multiplicity `m`. -/
def fixedMultiplicitySemigroups (m : ℕ) : Set (AddSubmonoid ℕ) :=
  {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m}

/-- Definitional unfolding of `fixedMultiplicitySemigroups`. -/
theorem fixedMultiplicitySemigroups_def (m : ℕ) :
    fixedMultiplicitySemigroups m =
      {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m} :=
  rfl

/-- Membership characterization of `fixedMultiplicitySemigroups`. -/
@[simp, grind =]
theorem mem_fixedMultiplicitySemigroups_iff {m : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ fixedMultiplicitySemigroups m ↔ S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m :=
  Iff.rfl

/-- For `1 ≤ m`, `ordinarySemigroup m ∈ fixedMultiplicitySemigroups m`. -/
theorem ordinarySemigroup_mem_fixedMultiplicitySemigroups {m : ℕ} (hm : 1 ≤ m) :
    ordinarySemigroup m ∈ fixedMultiplicitySemigroups m :=
  ⟨isNumericalSemigroup_ordinarySemigroup m, numericalMultiplicity_ordinarySemigroup hm⟩

/-- Any member of `fixedMultiplicitySemigroups m` with `2 ≤ m` is proper (`S ≠ ⊤`). -/
theorem ne_top_of_mem_fixedMultiplicitySemigroups {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ fixedMultiplicitySemigroups m) : S ≠ ⊤ := by
  intro htop
  have hm1 := hS.2
  rw [htop, numericalMultiplicity_top] at hm1
  omega

/-- Any member of `fixedMultiplicitySemigroups m` with `2 ≤ m` has complexity at least `1`. -/
theorem one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups {m : ℕ} (hm : 2 ≤ m)
    {S : AddSubmonoid ℕ} (hS : S ∈ fixedMultiplicitySemigroups m) :
    1 ≤ numericalComplexity S := by
  have hne := ne_top_of_mem_fixedMultiplicitySemigroups hm hS
  have hne0 := (numericalComplexity_eq_zero_iff hS.1).not.mpr hne
  omega

/-- No numerical semigroup has multiplicity `0`: `fixedMultiplicitySemigroups 0 = ∅`. -/
@[simp]
theorem fixedMultiplicitySemigroups_zero : fixedMultiplicitySemigroups 0 = ∅ := by
  ext S
  simp only [mem_fixedMultiplicitySemigroups_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hS hm0
  have := numericalMultiplicity_pos hS
  omega

/-- The unique numerical semigroup with multiplicity `1` is `⊤`:
`fixedMultiplicitySemigroups 1 = {⊤}`. -/
@[simp]
theorem fixedMultiplicitySemigroups_one : fixedMultiplicitySemigroups 1 = {⊤} := by
  ext S
  simp only [mem_fixedMultiplicitySemigroups_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hS, hm1⟩ ↦ ?_,
    fun htop ↦ htop ▸ ⟨isNumericalSemigroup_top, numericalMultiplicity_top⟩⟩
  have h1 : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hS
  exact top_unique fun n _ ↦ by simpa using S.nsmul_mem h1 n

end OrdinaryAndFixedMultiplicity

section GammaStepSequence

/-- The stabilized `γ`-step sequence on `L_m`: `S_0 = S`, and `S_{n+1} = S_n ∪ γ(S_n)` if
`S_n ≠ ordinarySemigroup m` and `ordinarySemigroup m` otherwise. -/
noncomputable def gammaStepSeq (m : ℕ) (S : AddSubmonoid ℕ) : ℕ → AddSubmonoid ℕ
  | 0 => S
  | n + 1 =>
    @ite _ (gammaStepSeq m S n = ordinarySemigroup m) (Classical.propDecidable _)
      (ordinarySemigroup m)
      (unionIntSubset (gammaStepSeq m S n) (gammaSet (gammaStepSeq m S n)))

/-- Definitional unfolding of `gammaStepSeq`. -/
theorem gammaStepSeq_def (m : ℕ) (S : AddSubmonoid ℕ) :
    gammaStepSeq m S 0 = S ∧
      ∀ n, gammaStepSeq m S (n + 1) =
        @ite _ (gammaStepSeq m S n = ordinarySemigroup m) (Classical.propDecidable _)
          (ordinarySemigroup m)
          (unionIntSubset (gammaStepSeq m S n) (gammaSet (gammaStepSeq m S n))) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Base case `gammaStepSeq m S 0 = S`. -/
@[simp]
theorem gammaStepSeq_zero (m : ℕ) (S : AddSubmonoid ℕ) : gammaStepSeq m S 0 = S :=
  rfl

/-- Step equation for `gammaStepSeq m S (n + 1)`. -/
theorem gammaStepSeq_succ (m : ℕ) (S : AddSubmonoid ℕ) (n : ℕ) :
    gammaStepSeq m S (n + 1) =
      @ite _ (gammaStepSeq m S n = ordinarySemigroup m) (Classical.propDecidable _)
        (ordinarySemigroup m)
        (unionIntSubset (gammaStepSeq m S n) (gammaSet (gammaStepSeq m S n))) :=
  rfl

/-- If `gammaStepSeq m S n = ordinarySemigroup m`, then the sequence remains at
`ordinarySemigroup m`. -/
theorem gammaStepSeq_succ_of_eq {m : ℕ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : gammaStepSeq m S n = ordinarySemigroup m) :
    gammaStepSeq m S (n + 1) = ordinarySemigroup m := by
  rw [gammaStepSeq_succ]
  exact (@ite_eq_left_iff _ (gammaStepSeq m S n = ordinarySemigroup m)
    (Classical.propDecidable _) _ _).mpr (absurd h)

/-- If `gammaStepSeq m S n ≠ ordinarySemigroup m`, then `gammaStepSeq m S (n + 1)` adjoins
`γ(S_n)`. -/
theorem gammaStepSeq_succ_of_ne {m : ℕ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : gammaStepSeq m S n ≠ ordinarySemigroup m) :
    gammaStepSeq m S (n + 1) =
      unionIntSubset (gammaStepSeq m S n) (gammaSet (gammaStepSeq m S n)) := by
  rw [gammaStepSeq_succ]
  exact (@ite_eq_right_iff _ (gammaStepSeq m S n = ordinarySemigroup m)
    (Classical.propDecidable _) _ _).mpr fun heq ↦ absurd heq h

/-- Starting at `ordinarySemigroup m`, `gammaStepSeq` is constant. -/
@[simp]
theorem gammaStepSeq_ordinarySemigroup (m k : ℕ) :
    gammaStepSeq m (ordinarySemigroup m) k = ordinarySemigroup m := by
  induction k with
  | zero => rfl
  | succ k ih => exact gammaStepSeq_succ_of_eq ih

private lemma gammaStepSeq_add_one (m : ℕ) (S : AddSubmonoid ℕ) (hneq : S ≠ ordinarySemigroup m)
    (k : ℕ) :
    gammaStepSeq m S (k + 1) = gammaStepSeq m (unionIntSubset S (gammaSet S)) k := by
  induction k with
  | zero => exact gammaStepSeq_succ_of_ne (n := 0) hneq
  | succ k ih => rw [gammaStepSeq_succ, ih, ← gammaStepSeq_succ]

private lemma lt_unionIntSubset_gammaSet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) : S < unionIntSubset S (gammaSet S) := by
  obtain ⟨⟨x, hx⟩, _⟩ := isIPertinentMap_gammaSet S hS hSne
  have hx_pos := pos_of_mem_pseudoFrobeniusSet hS hSne ((isIPertinentMap_gammaSet S hS hSne).2.1 hx)
  have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
  have hnot : x.toNat ∉ S := fun hm ↦ hx.1 x.toNat hm hto
  have hmem : x.toNat ∈ unionIntSubset S (gammaSet S) := mem_unionIntSubset_of_mem (hto ▸ hx)
  exact lt_of_le_of_ne (le_unionIntSubset _ _) fun heq ↦ hnot (heq ▸ hmem)

/-- Properties of the stabilized `γ`-step sequence `S_n` starting at `S ∈ L_m` (`2 ≤ m`):
`S = S_0 < S_1 < ⋯ < S_{C(S)-1} = {0, m, →}`, with `S_i ∈ L_m`, `S_i \ {0}` an ideal of
`S_{i+1}`, and `C(S_i) = C(S) - i`. -/
theorem corollary27_gammaStepSeq {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ fixedMultiplicitySemigroups m) :
    1 ≤ numericalComplexity S ∧
      gammaStepSeq m S 0 = S ∧
      gammaStepSeq m S (numericalComplexity S - 1) = ordinarySemigroup m ∧
      (∀ i < numericalComplexity S - 1, gammaStepSeq m S i < gammaStepSeq m S (i + 1)) ∧
      (∀ i ≤ numericalComplexity S - 1,
        gammaStepSeq m S i ∈ fixedMultiplicitySemigroups m) ∧
      (∀ i < numericalComplexity S - 1,
        IsSemigroupIdeal (gammaStepSeq m S (i + 1)) ((gammaStepSeq m S i : Set ℕ) \ {0}) ∧
        IsIdealExtension (gammaStepSeq m S (i + 1)) (gammaStepSeq m S i)) ∧
      (∀ i ≤ numericalComplexity S - 1,
        numericalComplexity (gammaStepSeq m S i) = numericalComplexity S - i) := by
  suffices h : ∀ k : ℕ, ∀ {S : AddSubmonoid ℕ}, S ∈ fixedMultiplicitySemigroups m →
      numericalComplexity S = k + 1 →
      gammaStepSeq m S k = ordinarySemigroup m ∧
      (∀ i < k, gammaStepSeq m S i < gammaStepSeq m S (i + 1)) ∧
      (∀ i ≤ k, gammaStepSeq m S i ∈ fixedMultiplicitySemigroups m) ∧
      (∀ i < k,
        IsSemigroupIdeal (gammaStepSeq m S (i + 1)) ((gammaStepSeq m S i : Set ℕ) \ {0}) ∧
        IsIdealExtension (gammaStepSeq m S (i + 1)) (gammaStepSeq m S i)) ∧
      (∀ i ≤ k, numericalComplexity (gammaStepSeq m S i) = k + 1 - i) by
    have hC1 := one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups hm hS
    obtain ⟨hroot, hlt, hmem, hideal, hcomp⟩ := h (numericalComplexity S - 1) hS (by omega)
    refine ⟨hC1, rfl, hroot, hlt, hmem, hideal, fun i hi ↦ ?_⟩
    rw [hcomp i hi, Nat.sub_add_cancel hC1]
  intro k
  induction k with
  | zero =>
    intro S hS hC1
    have hord := ((proposition18_numericalComplexity_eq_one_iff hS.1).mp hC1).1
    have hEq : S = ordinarySemigroup m :=
      hS.2 ▸ ordinarySemigroup_eq_of_isOrdinaryNumerical hord
    refine ⟨hEq, fun i hi ↦ by omega, fun i hi ↦ ?_, fun i hi ↦ by omega, fun i hi ↦ ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      simpa using hS
    · have hi0 : i = 0 := by omega
      subst hi0
      simpa using hC1
  | succ k ih =>
    intro S hS hCk
    have hSne : S ≠ ⊤ := ne_top_of_mem_fixedMultiplicitySemigroups hm hS
    have hnot_ord : ¬ IsOrdinaryNumerical S := fun hord ↦ by
      have := (proposition18_numericalComplexity_eq_one_iff hS.1).mpr ⟨hord, hSne⟩
      omega
    have hnot_eq : S ≠ ordinarySemigroup m := fun heq ↦
      hnot_ord (heq ▸ isOrdinaryNumerical_ordinarySemigroup (by omega))
    obtain ⟨hT_ns, hT_ext, hT_m, hT_C⟩ := proposition24_gammaSet_step hS.1 hnot_ord
    let T := unionIntSubset S (gammaSet S)
    have hT_L : T ∈ fixedMultiplicitySemigroups m := ⟨hT_ns, hT_m.trans hS.2⟩
    have hT_Ck : numericalComplexity T = k + 1 := by rw [hT_C, hCk]; simp
    obtain ⟨hT_root, hT_lt, hT_mem, hT_ideal, hT_comp⟩ := ih hT_L hT_Ck
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [gammaStepSeq_add_one m S hnot_eq k]
      exact hT_root
    · intro i hi
      cases i with
      | zero =>
        rw [gammaStepSeq_zero, gammaStepSeq_succ_of_ne (n := 0) hnot_eq]
        exact lt_unionIntSubset_gammaSet hS.1 hSne
      | succ i' =>
        rw [gammaStepSeq_add_one m S hnot_eq i', gammaStepSeq_add_one m S hnot_eq (i' + 1)]
        exact hT_lt i' (by omega)
    · intro i hi
      cases i with
      | zero => exact hS
      | succ i' =>
        rw [gammaStepSeq_add_one m S hnot_eq i']
        exact hT_mem i' (by omega)
    · intro i hi
      cases i with
      | zero =>
        rw [gammaStepSeq_zero, gammaStepSeq_succ_of_ne (n := 0) hnot_eq]
        exact ⟨hT_ext.2.2, hT_ext⟩
      | succ i' =>
        rw [gammaStepSeq_add_one m S hnot_eq i', gammaStepSeq_add_one m S hnot_eq (i' + 1)]
        exact hT_ideal i' (by omega)
    · intro i hi
      cases i with
      | zero => exact hCk
      | succ i' =>
        rw [gammaStepSeq_add_one m S hnot_eq i', hT_comp i' (by omega)]
        omega

end GammaStepSequence

section MultiplicityTree

/-- The directed graph `G(m)` on `↥(fixedMultiplicitySemigroups m)`, where `(S, T)` is an edge
whenever `S ≠ T` and `T = S ∪ γ(S)`. -/
def multiplicityDigraph (m : ℕ) : Digraph ↥(fixedMultiplicitySemigroups m) where
  Adj S T := S ≠ T ∧ T.1 = unionIntSubset S.1 (gammaSet S.1)

/-- Adjacency characterization of `multiplicityDigraph`. -/
@[simp, grind =]
theorem multiplicityDigraph_adj (m : ℕ) (S T : ↥(fixedMultiplicitySemigroups m)) :
    (multiplicityDigraph m).Adj S T ↔ S ≠ T ∧ T.1 = unionIntSubset S.1 (gammaSet S.1) :=
  Iff.rfl

/-- Every `multiplicityDigraph m` is loopless. -/
theorem isLoopless_multiplicityDigraph (m : ℕ) : (multiplicityDigraph m).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- For `2 ≤ m`, adjacency `(S, T)` in `multiplicityDigraph m` is equivalent to
`T.1 = unionIntSubset S.1 (gammaSet S.1)`. -/
theorem multiplicityDigraph_adj_iff_of_two_le {m : ℕ} (hm : 2 ≤ m)
    {S T : ↥(fixedMultiplicitySemigroups m)} :
    (multiplicityDigraph m).Adj S T ↔ T.1 = unionIntSubset S.1 (gammaSet S.1) := by
  rw [multiplicityDigraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  have hlt := lt_unionIntSubset_gammaSet S.2.1 (ne_top_of_mem_fixedMultiplicitySemigroups hm S.2)
  rw [← h, heq] at hlt
  exact lt_irrefl _ hlt

/-- The canonical root vertex `{0, m, →}` of `multiplicityDigraph m` for `2 ≤ m`. -/
def multiplicityRoot {m : ℕ} (hm : 2 ≤ m) : ↥(fixedMultiplicitySemigroups m) :=
  ⟨ordinarySemigroup m, ordinarySemigroup_mem_fixedMultiplicitySemigroups (by omega)⟩

/-- Coercion of `multiplicityRoot hm` to `AddSubmonoid ℕ`. -/
@[simp]
theorem coe_multiplicityRoot {m : ℕ} (hm : 2 ≤ m) :
    (multiplicityRoot hm : AddSubmonoid ℕ) = ordinarySemigroup m :=
  rfl

/-- The root vertex `multiplicityRoot hm` is a sink in `multiplicityDigraph m`. -/
theorem isSink_multiplicityRoot {m : ℕ} (hm : 2 ≤ m) :
    (multiplicityDigraph m).IsSink (multiplicityRoot hm) := by
  intro T hT
  rw [multiplicityDigraph_adj_iff_of_two_le hm, coe_multiplicityRoot] at hT
  have htop : unionIntSubset (ordinarySemigroup m) (gammaSet (ordinarySemigroup m)) = ⊤ := by
    refine top_unique fun n _ ↦ ?_
    by_cases hn0 : n = 0
    · exact hn0 ▸ zero_mem _
    · by_cases hnm : m ≤ n
      · exact le_unionIntSubset _ _ (Or.inr hnm)
      · refine mem_unionIntSubset_of_mem ?_
        rw [mem_gammaSet_iff, numericalMultiplicity_ordinarySemigroup (by omega),
          numericalFrobenius_ordinarySemigroup hm]
        have hfl : ⌊(((m - 1 : ℕ) : ℤ) : ℚ) / (m : ℚ)⌋ = 0 := by
          rw [Int.floor_eq_iff, le_div_iff₀ (Nat.cast_pos.mpr (by omega)),
            div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
          norm_cast
          omega
        rw [hfl, zero_mul]
        refine ⟨fun s hs hseq ↦ ?_, Int.natCast_nonneg n, Int.natCast_nonneg n, by omega⟩
        have hsn : s = n := Nat.cast_injective hseq
        rw [hsn, mem_ordinarySemigroup_iff] at hs
        omega
  rw [htop] at hT
  exact ne_top_of_mem_fixedMultiplicitySemigroups hm T.2 hT

private lemma gammaStepSeq_trail {m : ℕ} (hm : 2 ≤ m) (S : ↥(fixedMultiplicitySemigroups m)) :
    ∃ L : List ↥(fixedMultiplicitySemigroups m),
      IsTrailFromTo (multiplicityDigraph m) L S (multiplicityRoot hm) ∧
      L.length = numericalComplexity S.1 := by
  obtain ⟨hC1, h0, hroot, hlt, hmem, -, hcomp⟩ := corollary27_gammaStepSeq hm S.2
  let k : ℕ := numericalComplexity S.1 - 1
  let f : Fin (k + 1) → ↥(fixedMultiplicitySemigroups m) :=
    fun i ↦ ⟨gammaStepSeq m S.1 i.1, hmem i.1 (Nat.lt_succ_iff.mp i.2)⟩
  let L : List ↥(fixedMultiplicitySemigroups m) := List.ofFn f
  have hL_ne : L ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero k)
  have hL_head : L.head? = some S := by
    rw [List.head?_eq_some_head hL_ne, List.head_ofFn]
    exact congrArg some (Subtype.ext h0)
  have hL_last : L.getLast? = some (multiplicityRoot hm) := by
    rw [List.getLast?_eq_some_getLast hL_ne, List.getLast_ofFn]
    exact congrArg some (Subtype.ext hroot)
  have hL_chain : L.IsChain (multiplicityDigraph m).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.length_ofFn] at hi
    simp only [L, List.getElem_ofFn, f]
    rw [multiplicityDigraph_adj_iff_of_two_le hm]
    have hneq : gammaStepSeq m S.1 i ≠ ordinarySemigroup m := fun heq ↦ by
      have hc := hcomp i (by omega)
      rw [heq, numericalComplexity_ordinarySemigroup hm] at hc
      omega
    exact gammaStepSeq_succ_of_ne hneq
  have hL_nodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [L, List.length_ofFn] at hi hj
    simp only [L, List.getElem_ofFn, f, Subtype.mk.injEq] at heq
    have hik : i ≤ numericalComplexity S.1 - 1 := by dsimp [k] at hi; omega
    have hjk : j ≤ numericalComplexity S.1 - 1 := by dsimp [k] at hj; omega
    have hci := hcomp i hik
    have hcj := hcomp j hjk
    have hc_eq : numericalComplexity S.1 - i = numericalComplexity S.1 - j := by
      rw [← hci, heq, hcj]
    have hi_lt : i < numericalComplexity S.1 := by omega
    have hj_lt : j < numericalComplexity S.1 := by omega
    have hij : i = j := by omega
    exact Fin.ext hij
  refine ⟨L, isTrailFromTo_of_nodup hL_ne hL_head hL_last hL_chain hL_nodup, ?_⟩
  simp only [L, List.length_ofFn, k]
  omega

/-- For `2 ≤ m`, `multiplicityDigraph m` is a rooted in-tree with root `{0, m, →}`. -/
theorem corollary28_isRootedInTree {m : ℕ} (hm : 2 ≤ m) :
    IsRootedInTree (multiplicityDigraph m) (multiplicityRoot hm) := by
  refine ⟨isLoopless_multiplicityDigraph m, isSink_multiplicityRoot hm, fun S ↦ ?_⟩
  obtain ⟨L, hL, -⟩ := gammaStepSeq_trail hm S
  refine ⟨L, hL, fun L' hL' ↦ ?_⟩
  have hwalk_eq : ∀ {n : ℕ} {A B : List ↥(fixedMultiplicitySemigroups m)}
      (X : ↥(fixedMultiplicitySemigroups m)),
      IsTrailFromTo (multiplicityDigraph m) A X (multiplicityRoot hm) →
      IsTrailFromTo (multiplicityDigraph m) B X (multiplicityRoot hm) →
      A.length = n → A = B := by
    intro n
    induction n with
    | zero =>
      intro A _ X hA _ hlen
      exact absurd hlen (Nat.ne_of_gt (List.length_pos_of_ne_nil hA.1))
    | succ n ih =>
      intro A B X hA hB hlen
      rcases A with _ | ⟨a, ta⟩
      · exact absurd rfl hA.1
      rcases B with _ | ⟨b, tb⟩
      · exact absurd rfl hB.1
      have ha : a = X := Option.some.inj hA.2.1
      subst a
      have hb : b = X := Option.some.inj hB.2.1
      subst b
      rcases ta with _ | ⟨a', ta'⟩
      · have hXr : X = multiplicityRoot hm := Option.some.inj hA.2.2.1
        rcases tb with _ | ⟨b', tb'⟩
        · rfl
        · exact absurd (hXr ▸ (List.isChain_cons_cons.mp hB.2.2.2.1).1)
            (isSink_multiplicityRoot hm b')
      · rcases tb with _ | ⟨b', tb'⟩
        · have hXr : X = multiplicityRoot hm := Option.some.inj hB.2.2.1
          exact absurd (hXr ▸ (List.isChain_cons_cons.mp hA.2.2.2.1).1)
            (isSink_multiplicityRoot hm a')
        · have hca := List.isChain_cons_cons.mp hA.2.2.2.1
          have hcb := List.isChain_cons_cons.mp hB.2.2.2.1
          have hab : a' = b' := Subtype.ext <| by
            rw [(multiplicityDigraph_adj_iff_of_two_le hm).mp hca.1,
              (multiplicityDigraph_adj_iff_of_two_le hm).mp hcb.1]
          subst hab
          have hA_tail : IsTrailFromTo (multiplicityDigraph m) (a' :: ta') a'
              (multiplicityRoot hm) := by
            refine ⟨List.cons_ne_nil _ _, rfl, ?_, hca.2, ?_⟩
            · simpa using hA.2.2.1
            · have := hA.2.2.2.2
              simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons] at this
              exact this.2
          have hB_tail : IsTrailFromTo (multiplicityDigraph m) (a' :: tb') a'
              (multiplicityRoot hm) := by
            refine ⟨List.cons_ne_nil _ _, rfl, ?_, hcb.2, ?_⟩
            · simpa using hB.2.2.1
            · have := hB.2.2.2.2
              simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons] at this
              exact this.2
          have htail_eq := ih a' hA_tail hB_tail (by simpa using hlen)
          exact congrArg (X :: ·) htail_eq
  exact (hwalk_eq S hL hL' rfl).symm

/-- For `2 ≤ m`, `(multiplicityDigraph m).reverse` is a rooted tree (`Digraph.IsRootedTree`). -/
theorem corollary28_reverse_isRootedTree {m : ℕ} (hm : 2 ≤ m) :
    (multiplicityDigraph m).reverse.IsRootedTree :=
  (corollary28_isRootedInTree hm).reverse_isRootedTree

/-- Characterization of `{S ∈ L_m | C(S) = k}` as vertices connected to the root `{0, m, →}` by
a trail of vertex length `k` (i.e., edge length `k - 1`). -/
theorem corollary28_complexity_eq_set_path_length {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = k} =
      {S : AddSubmonoid ℕ | ∃ hS : S ∈ fixedMultiplicitySemigroups m,
        ∃ L : List ↥(fixedMultiplicitySemigroups m),
          IsTrailFromTo (multiplicityDigraph m) L ⟨S, hS⟩ (multiplicityRoot hm) ∧
            L.length = k} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, rfl⟩
    obtain ⟨L, hL, hlen⟩ := gammaStepSeq_trail hm ⟨S, hS⟩
    exact ⟨hS, L, hL, hlen⟩
  · rintro ⟨hS, L, hL, rfl⟩
    refine ⟨hS, ?_⟩
    obtain ⟨L₀, hL₀, hlen₀⟩ := gammaStepSeq_trail hm ⟨S, hS⟩
    have heq := ((corollary28_isRootedInTree hm).existsUnique_trail ⟨S, hS⟩).unique hL hL₀
    rw [heq, hlen₀]

/-- Subtraction form of `corollary28_complexity_eq_set_path_length` for `1 ≤ k`:
`{S ∈ L_m | C(S) = k}` equals the set of `S ∈ L_m` connected to `{0, m, →}` via a path of edge
length `k - 1`. -/
theorem corollary28_complexity_eq_set_path_length_sub_one {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = k} =
      {S : AddSubmonoid ℕ | ∃ hS : S ∈ fixedMultiplicitySemigroups m,
        ∃ L : List ↥(fixedMultiplicitySemigroups m),
          IsTrailFromTo (multiplicityDigraph m) L ⟨S, hS⟩ (multiplicityRoot hm) ∧
            L.length - 1 = k - 1} := by
  rw [corollary28_complexity_eq_set_path_length hm k]
  ext S
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun hS ↦ exists_congr fun L ↦ and_congr_right fun hL ↦ ?_
  have hpos := List.length_pos_of_ne_nil hL.1
  omega

/-- Proposition 32: for `2 ≤ m` and `S ∈ L_m`, `numericalComplexity S = d(S) + 1`. -/
theorem proposition32_numericalComplexity_eq_treeDepth_add_one {m : ℕ} (hm : 2 ≤ m)
    (S : ↥(fixedMultiplicitySemigroups m)) :
    numericalComplexity S.1 = treeDepth (multiplicityDigraph m) (multiplicityRoot hm) S + 1 := by
  obtain ⟨L, hL, hlen⟩ := gammaStepSeq_trail hm S
  rw [(corollary28_isRootedInTree hm).treeDepth_eq_of_isTrailFromTo hL]
  have hpos := List.length_pos_of_ne_nil hL.1
  omega

/-- Removing a subset `A ⊆ T.minimalGenerators` from `T : AddSubmonoid ℕ` produces an
additive submonoid `T \ A`. -/
def eraseGeneratorsSubmonoid (T : AddSubmonoid ℕ) (A : Set ℕ)
    (hA : A ⊆ T.minimalGenerators) : AddSubmonoid ℕ where
  carrier := (T : Set ℕ) \ A
  zero_mem' := ⟨T.zero_mem, fun h0 ↦ T.zero_notMem_minimalGenerators (hA h0)⟩
  add_mem' := by
    rintro a b ⟨haT, haA⟩ ⟨hbT, hbA⟩
    refine ⟨T.add_mem haT hbT, fun hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact hbA (by simpa using hab)
    · rcases eq_or_ne b 0 with rfl | hb0
      · exact haA (by simpa using hab)
      · exact ((isMinimalGenerator_iff T _).mp
          ((mem_minimalGenerators_iff T).mp (hA hab))).2.2 a haT b hbT
          (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) rfl

/-- Underlying-set identity for `eraseGeneratorsSubmonoid`. -/
theorem coe_eraseGeneratorsSubmonoid (T : AddSubmonoid ℕ) (A : Set ℕ)
    (hA : A ⊆ T.minimalGenerators) :
    (eraseGeneratorsSubmonoid T A hA : Set ℕ) = (T : Set ℕ) \ A :=
  rfl

/-- Membership characterization for `eraseGeneratorsSubmonoid`. -/
@[simp, grind =]
theorem mem_eraseGeneratorsSubmonoid_iff {T : AddSubmonoid ℕ} {A : Set ℕ}
    (hA : A ⊆ T.minimalGenerators) {n : ℕ} :
    n ∈ eraseGeneratorsSubmonoid T A hA ↔ n ∈ T ∧ n ∉ A :=
  Iff.rfl

/-- Removing any subset of `T.minimalGenerators` from a numerical semigroup `T` yields a numerical
semigroup. -/
theorem isNumericalSemigroup_eraseGeneratorsSubmonoid {T : AddSubmonoid ℕ}
    (hT : T.IsNumericalSemigroup) {A : Set ℕ} (hA : A ⊆ T.minimalGenerators) :
    (eraseGeneratorsSubmonoid T A hA).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  have hsub : ((eraseGeneratorsSubmonoid T A hA : Set ℕ)ᶜ) ⊆ T.numericalGaps ∪ A := by
    intro n hn
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_eraseGeneratorsSubmonoid_iff] at hn
    by_cases hnT : n ∈ T
    · exact Or.inr (by tauto)
    · exact Or.inl ((mem_numericalGaps T).mpr hnT)
  exact (hT.finite_numericalGaps.union (T.finite_minimalGenerators.subset hA)).subset hsub

/-- The threshold `(⌊F(T)/m(T)⌋ + 1) * m` used in Proposition 29 and Algorithm 35. -/
noncomputable def childrenThreshold (m : ℕ) (T : AddSubmonoid ℕ) : ℤ :=
  (⌊(T.numericalFrobenius : ℚ) / (T.numericalMultiplicity : ℚ)⌋ + 1) * (m : ℤ)

/-- Definitional unfolding of `childrenThreshold`. -/
theorem childrenThreshold_def (m : ℕ) (T : AddSubmonoid ℕ) :
    childrenThreshold m T =
      (⌊(T.numericalFrobenius : ℚ) / (T.numericalMultiplicity : ℚ)⌋ + 1) * (m : ℤ) :=
  rfl

/-- Equivalence between `childrenThreshold m T` and `numericalComplexity T * m` when
`T ∈ L_m`. -/
theorem childrenThreshold_eq_complexity_mul {m : ℕ} {T : AddSubmonoid ℕ}
    (hT : T ∈ fixedMultiplicitySemigroups m) :
    childrenThreshold m T = (numericalComplexity T : ℤ) * m := by
  have hC := corollary22_numericalComplexity_eq_floor_add_one hT.1
  rw [childrenThreshold_def, ← hC]

/-- Proposition 29: for `2 ≤ m` and `T ∈ L_m`, the children of `T` in the tree `G(m)` are
precisely `{T \ A | ∅ ≠ A ⊆ {x ∈ msg(T) | (⌊F(T)/m(T)⌋ + 1) * m < x}}`. -/
theorem proposition29_children_eq {m : ℕ} (hm : 2 ≤ m)
    (T : ↥(fixedMultiplicitySemigroups m)) :
    {S : AddSubmonoid ℕ | ∃ hS : S ∈ fixedMultiplicitySemigroups m,
        (multiplicityDigraph m).Adj ⟨S, hS⟩ T} =
      {S : AddSubmonoid ℕ | ∃ A : Set ℕ, A.Nonempty ∧
        ∃ hA : A ⊆ {x ∈ T.1.minimalGenerators | childrenThreshold m T.1 < (x : ℤ)},
        S = eraseGeneratorsSubmonoid T.1 A (fun _ hx ↦ (hA hx).1)} := by
  have hm_pos : 0 < m := by omega
  have hT_ne : T.1 ≠ ⊤ := ne_top_of_mem_fixedMultiplicitySemigroups hm T.2
  have hthresh : childrenThreshold m T.1 = (numericalComplexity T.1 : ℤ) * m :=
    childrenThreshold_eq_complexity_mul T.2
  have hT_F := (theorem21_numericalComplexity_eq_iff T.2.1 hT_ne (numericalComplexity T.1)).mp rfl
  rw [T.2.2] at hT_F
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hadj⟩
    have hadj' := (multiplicityDigraph_adj_iff_of_two_le hm).mp hadj
    have hSne : S ≠ ⊤ := ne_top_of_mem_fixedMultiplicitySemigroups hm hS
    have hnot_ord : ¬ IsOrdinaryNumerical S := fun hord ↦ by
      have hEq : S = ordinarySemigroup m := by
        rw [← hS.2]
        exact ordinarySemigroup_eq_of_isOrdinaryNumerical hord
      have hroot : (⟨S, hS⟩ : ↥(fixedMultiplicitySemigroups m)) = multiplicityRoot hm :=
        Subtype.ext hEq
      have hadj_root : (multiplicityDigraph m).Adj (multiplicityRoot hm) T := by
        rwa [← hroot]
      exact isSink_multiplicityRoot hm T hadj_root
    obtain ⟨_, _, _, hCT⟩ := proposition24_gammaSet_step hS.1 hnot_ord
    have hC1 : 1 ≤ numericalComplexity S :=
      one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups hm hS
    have hC2 : 2 ≤ numericalComplexity S := by
      by_contra! hlt
      have hC_eq1 : numericalComplexity S = 1 := by omega
      exact hnot_ord ((proposition18_numericalComplexity_eq_one_iff hS.1).mp hC_eq1).1
    have hCT_eq : numericalComplexity T.1 = numericalComplexity S - 1 := hadj' ▸ hCT
    have hqS : ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ =
        (numericalComplexity T.1 : ℤ) := by
      have := corollary22_numericalComplexity_eq_floor_add_one hS.1
      omega
    let A : Set ℕ := Int.toNat '' gammaSet S
    have hA_ne : A.Nonempty := by
      obtain ⟨⟨x, hx⟩, _⟩ := isIPertinentMap_gammaSet S hS.1 hSne
      exact ⟨x.toNat, x, hx, rfl⟩
    have hIP := (isIPertinentMap_gammaSet S hS.1 hSne).2
    have hA_sub : A ⊆ {x ∈ T.1.minimalGenerators | childrenThreshold m T.1 < (x : ℤ)} := by
      rintro x ⟨z, hz, rfl⟩
      have hz_nn := hz.2.1
      have hto : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nn
      have hnotS : z.toNat ∉ S := fun hmS ↦ hz.1 z.toNat hmS hto
      have hmemT : z.toNat ∈ T.1 := by
        rw [hadj']
        exact mem_unionIntSubset_of_mem (hto ▸ hz)
      have hz_gt : (numericalComplexity T.1 : ℤ) * m < z := by
        have hge : (numericalComplexity T.1 : ℤ) * m ≤ z := by
          rw [← hqS, ← hS.2]
          exact hz.2.2.1
        refine lt_of_le_of_ne hge fun heq ↦ hnotS ?_
        have hmul : numericalComplexity T.1 * m ∈ S := by
          have := S.nsmul_mem (hS.2 ▸ numericalMultiplicity_mem hS.1) (numericalComplexity T.1)
          simpa [smul_eq_mul] using this
        have hzeq : z.toNat = numericalComplexity T.1 * m := by
          have : (z.toNat : ℤ) = (numericalComplexity T.1 : ℤ) * m := by omega
          exact_mod_cast this
        exact hzeq ▸ hmul
      have hS_F := (theorem21_numericalComplexity_eq_iff hS.1 hSne (numericalComplexity S)).mp rfl
      rw [hS.2] at hS_F
      have hz_lt : z < ((numericalComplexity T.1 : ℤ) + 1) * m := by
        have hleF := hz.2.2.2
        have hCS : ((numericalComplexity S : ℤ)) = (numericalComplexity T.1 : ℤ) + 1 := by omega
        rw [← hCS]
        linarith [hS_F.2]
      have hz_pos : 0 < z.toNat := by
        have hC1T : (1 : ℤ) ≤ (numericalComplexity T.1 : ℤ) := by
          exact_mod_cast one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups hm T.2
        have : (1 : ℤ) * m ≤ (numericalComplexity T.1 : ℤ) * m :=
          mul_le_mul_of_nonneg_right hC1T (Int.natCast_nonneg m)
        omega
      refine ⟨(mem_minimalGenerators_iff T.1).mpr ((isMinimalGenerator_iff T.1 _).mpr
          ⟨hmemT, hz_pos, fun a haT b hbT ha0 hb0 hab ↦ ?_⟩), ?_⟩
      · have ham : m ≤ a := T.2.2 ▸ numericalMultiplicity_le haT ha0
        have hbm : m ≤ b := T.2.2 ▸ numericalMultiplicity_le hbT hb0
        have haS : a ∈ S := by
          rw [hadj', mem_unionIntSubset_iff_of_isIPertinentSet hS.1 hSne hIP] at haT
          rcases haT with haS | haG
          · exact haS
          · have hage : (numericalComplexity T.1 : ℤ) * m ≤ (a : ℤ) := by
              rw [← hqS, ← hS.2]
              exact haG.2.2.1
            exfalso
            have : z = (a : ℤ) + (b : ℤ) := by omega
            nlinarith
        have hbS : b ∈ S := by
          rw [hadj', mem_unionIntSubset_iff_of_isIPertinentSet hS.1 hSne hIP] at hbT
          rcases hbT with hbS | hbG
          · exact hbS
          · have hbge : (numericalComplexity T.1 : ℤ) * m ≤ (b : ℤ) := by
              rw [← hqS, ← hS.2]
              exact hbG.2.2.1
            exfalso
            have : z = (a : ℤ) + (b : ℤ) := by omega
            nlinarith
        exact hnotS (hab ▸ S.add_mem haS hbS)
      · rw [hthresh, hto]
        exact hz_gt
    refine ⟨A, hA_ne, hA_sub, ?_⟩
    ext n
    change n ∈ S ↔ n ∈ T.1 ∧ n ∉ A
    rw [hadj', mem_unionIntSubset_iff_of_isIPertinentSet hS.1 hSne hIP]
    constructor
    · intro hnS
      refine ⟨Or.inl hnS, ?_⟩
      rintro ⟨z, hz, hzn⟩
      have hto : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.2.1
      exact hz.1 n hnS (hzn.symm ▸ hto)
    · rintro ⟨hnS | hnG, hnotA⟩
      · exact hnS
      · exfalso
        exact hnotA ⟨(n : ℤ), hnG, Int.toNat_natCast n⟩
  · rintro ⟨A, hA_ne, hA_sub, rfl⟩
    have hA_bound : ∀ x ∈ A,
        (numericalComplexity T.1 : ℤ) * m < (x : ℤ) ∧
          (x : ℤ) < ((numericalComplexity T.1 : ℤ) + 1) * m := by
      intro x hxA
      have hx := hA_sub hxA
      rw [hthresh] at hx
      have hx_le := le_numericalFrobenius_add_multiplicity_of_mem_minimalGenerators T.2.1 hT_ne hx.1
      rw [T.2.2] at hx_le
      refine ⟨hx.2, ?_⟩
      linarith [hT_F.2]
    let S' := eraseGeneratorsSubmonoid T.1 A (fun _ hx ↦ (hA_sub hx).1)
    have hS'_ns : S'.IsNumericalSemigroup :=
      isNumericalSemigroup_eraseGeneratorsSubmonoid T.2.1 _
    have hm_notA : m ∉ A := fun hmA ↦ by
      have := (hA_bound m hmA).1
      have hC1 := one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups hm T.2
      have hmul : (1 : ℤ) * m ≤ (numericalComplexity T.1 : ℤ) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hC1) (Int.natCast_nonneg m)
      linarith
    have hm_T : m ∈ T.1 := by
      have hm0 := numericalMultiplicity_mem T.2.1
      rw [T.2.2] at hm0
      exact hm0
    have hm_S' : m ∈ S' := ⟨hm_T, hm_notA⟩
    have hS'_m : S'.numericalMultiplicity = m := by
      refine le_antisymm (numericalMultiplicity_le hm_S' hm_pos) ?_
      have hmem := numericalMultiplicity_mem hS'_ns
      have hpos := numericalMultiplicity_pos hS'_ns
      rw [← T.2.2]
      exact numericalMultiplicity_le hmem.1 hpos
    have hS'_L : S' ∈ fixedMultiplicitySemigroups m := ⟨hS'_ns, hS'_m⟩
    have hS'_ne : S' ≠ ⊤ := ne_top_of_mem_fixedMultiplicitySemigroups hm hS'_L
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have ha₀_b := hA_bound a₀ ha₀
    have ha₀_not : a₀ ∉ S' := fun hmem ↦ hmem.2 ha₀
    have hS'_cond_le : (S'.numericalConductor : ℤ) ≤ ((numericalComplexity T.1 : ℤ) + 1) * m := by
      have hS'_cond : S'.numericalConductor ≤ (numericalComplexity T.1 + 1) * m := by
        rw [numericalConductor_le_iff hS'_ns]
        intro n hn
        have hn_gtF : T.1.numericalFrobenius < (n : ℤ) := by
          have hle_mul : ((numericalComplexity T.1 : ℤ) * m) ≤ (n : ℤ) := by
            have : numericalComplexity T.1 * m ≤ (numericalComplexity T.1 + 1) * m := by
              rw [add_mul, one_mul]
              omega
            exact_mod_cast this.trans hn
          linarith [hT_F.2]
        refine ⟨mem_of_numericalFrobenius_lt T.2.1 hn_gtF, fun hnA ↦ ?_⟩
        have hlt_n := (hA_bound n hnA).2
        have hle_n : (((numericalComplexity T.1 : ℤ) + 1) * m) ≤ (n : ℤ) := by exact_mod_cast hn
        linarith
      exact_mod_cast hS'_cond
    have hS'_F_ge : (numericalComplexity T.1 : ℤ) * m < S'.numericalFrobenius := by
      have hle : (a₀ : ℤ) ≤ S'.numericalFrobenius := by
        by_contra! hlt
        exact ha₀_not (mem_of_numericalFrobenius_lt hS'_ns hlt)
      linarith [ha₀_b.1]
    have hS'_F_lt : S'.numericalFrobenius < ((numericalComplexity T.1 : ℤ) + 1) * m := by
      have := S'.numericalFrobenius_add_one
      omega
    have hfl_S' : ⌊(S'.numericalFrobenius : ℚ) / (S'.numericalMultiplicity : ℚ)⌋ =
        (numericalComplexity T.1 : ℤ) := by
      rw [hS'_m, Int.floor_eq_iff, le_div_iff₀ (Nat.cast_pos.mpr hm_pos),
        div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
      norm_cast
      exact ⟨hS'_F_ge.le, hS'_F_lt⟩
    have hgamma_eq : gammaSet S' = Nat.cast '' A := by
      ext z
      rw [mem_gammaSet_iff, hfl_S', hS'_m, Set.mem_image]
      constructor
      · rintro ⟨hznot, hz0, hzlo, hzhi⟩
        have hto : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
        have hz_gtF : T.1.numericalFrobenius < z := by linarith [hT_F.2]
        have hzT : z.toNat ∈ T.1 := mem_of_numericalFrobenius_lt T.2.1 (by omega)
        have hznotS : z.toNat ∉ S' := fun hmS ↦ hznot z.toNat hmS hto
        change ¬ (z.toNat ∈ T.1 ∧ z.toNat ∉ A) at hznotS
        exact ⟨z.toNat, by tauto, hto⟩
      · rintro ⟨x, hxA, rfl⟩
        have hxb := hA_bound x hxA
        refine ⟨fun s hs hseq ↦ ?_, Int.natCast_nonneg x, hxb.1.le, ?_⟩
        · have hsx : s = x := Nat.cast_injective hseq
          exact (hsx ▸ hs).2 hxA
        · by_contra! hgt
          have hxS' := mem_of_numericalFrobenius_lt hS'_ns hgt
          exact hxS'.2 hxA
    have hIP := (isIPertinentMap_gammaSet S' hS'_ns hS'_ne).2
    refine ⟨hS'_L, (multiplicityDigraph_adj_iff_of_two_le hm).mpr ?_⟩
    ext n
    change n ∈ T.1 ↔ n ∈ unionIntSubset S' (gammaSet S')
    rw [mem_unionIntSubset_iff_of_isIPertinentSet hS'_ns hS'_ne hIP, hgamma_eq]
    have hmem_S' : n ∈ S' ↔ n ∈ T.1 ∧ n ∉ A := Iff.rfl
    rw [hmem_S']
    simp only [Set.mem_image, Nat.cast_inj, exists_eq_right]
    refine ⟨fun hnT ↦ by tauto, ?_⟩
    rintro (⟨hnT, -⟩ | hnA)
    · exact hnT
    · exact T.1.minimalGenerators_subset (hA_sub hnA).1

end MultiplicityTree

end Papers.arxiv_2202_00920
