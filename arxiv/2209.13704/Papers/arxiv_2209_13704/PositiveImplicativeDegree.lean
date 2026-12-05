module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.RomanowskaTraczyk
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-!
# Positive Implicative Degree of Finite BCK-Algebras

This module formalizes Section 5.2 (and the corresponding summary bullets of Section 1) of
C. Matthew Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`), using standard
Lean axioms only:

- General memberships, upper bound $(n^2 - 1)/n^2$ for non-positive-implicative algebras, atom
  theory (`IsBCKAtom`, `exists_bckAtom_le`), general lower bound $(4n - 4)/n^2$, strict lower
  bound $(4n - 3)/n^2$ in the presence of at least two atoms, and linear lower bound
  $(n^2 + 3n - 2)/(2n^2)$.
- Exact formulas for the positive implicative degree of binary BCK-unions $A \sqcup B$ and
  $A \sqcup \mathbf{2}$ (Proposition 5.8).
- Sharpness of the upper bound $(n^2 - 1)/n^2$ for every $n \ge 3$ via the commutative family
  $\mathbf{P}_n$ (`MaxPIDAlg`) and absence of a finite satisfiability gap in the class of all
  BCK-algebras (Theorem 5.9).
- Exact formula for Iséki's extension $A \oplus \top$ (Proposition 5.10) and the alternative
  linear maximal family $\mathbf{P}'_n$ (`MaxPIDLinearAlg`).
- The commutative family $\mathbf{Q}_n$ (`EvansQ`) from Figure 2 and sharpness of the general
  lower bound $(4n - 4)/n^2$ for every $n \ge 3$ (Theorem 5.11).
- Sharpness of the linear lower bound $(n^2 + 3n - 2)/(2n^2)$ via $\mathbf{C}_n$ (Theorem 5.12),
  the linear range $1/2 < \mathrm{pid}(A) \le 1$ (Corollary 5.13), and the repaired finite
  satisfiability gap $1/9$ among finite *bounded* commutative BCK-algebras together with the
  unbounded commutative counterexample and non-gap theorem (Corollary 5.14).

## Main declarations

- `Papers.arxiv_2209_13704.pid_eq_one_iff_isPositiveImplicative`,
  `Papers.arxiv_2209_13704.pid_le_max_bound_of_not_isPositiveImplicative`,
  `Papers.arxiv_2209_13704.IsBCKAtom`, `Papers.arxiv_2209_13704.exists_bckAtom_le`,
  `Papers.arxiv_2209_13704.card_pidSet_ge_of_two_atoms`,
  `Papers.arxiv_2209_13704.card_pidSet_ge`, `Papers.arxiv_2209_13704.pid_ge_min_bound`,
  `Papers.arxiv_2209_13704.pid_gt_min_bound_of_two_atoms`,
  `Papers.arxiv_2209_13704.two_mul_card_pidSet_ge_of_isLinearBCK`,
  `Papers.arxiv_2209_13704.pid_ge_linear_bound`: general bounds and atoms.
- `Papers.arxiv_2209_13704.card_pidSet_bckUnion`, `Papers.arxiv_2209_13704.pid_bckUnion`,
  `Papers.arxiv_2209_13704.pid_bckTwo`, `Papers.arxiv_2209_13704.pid_bckUnion_bckTwo`:
  Proposition 5.8.
- `Papers.arxiv_2209_13704.MaxPIDAlg`, `Papers.arxiv_2209_13704.exists_pid_eq_max`,
  `Papers.arxiv_2209_13704.pid_hasNoFiniteSatGap`,
  `Papers.arxiv_2209_13704.hasNoFiniteSatGap_pid`: Theorem 5.9.
- `Papers.arxiv_2209_13704.card_pidSet_isekiExt`, `Papers.arxiv_2209_13704.pid_isekiExt`,
  `Papers.arxiv_2209_13704.MaxPIDLinearAlg`,
  `Papers.arxiv_2209_13704.exists_linear_pid_eq_max`: Proposition 5.10 and linear maximal family.
- `Papers.arxiv_2209_13704.EvansQ`, `Papers.arxiv_2209_13704.evansQ_one_equiv_threeC`,
  `Papers.arxiv_2209_13704.pid_evansQ`, `Papers.arxiv_2209_13704.exists_pid_eq_min`:
  Figure 2 family $\mathbf{Q}_n$ and Theorem 5.11.
- `Papers.arxiv_2209_13704.pid_bckChain`, `Papers.arxiv_2209_13704.exists_linear_pid_eq_min`,
  `Papers.arxiv_2209_13704.pid_linear_bounds`,
  `Papers.arxiv_2209_13704.pid_eq_one_or_le_eight_ninths_of_bounded_comm`,
  `Papers.arxiv_2209_13704.hasFiniteSatGap_pid_bounded_comm`,
  `Papers.arxiv_2209_13704.pid_unbounded_comm_counterexample`,
  `Papers.arxiv_2209_13704.pid_unbounded_comm_hasNoFiniteSatGap`: Theorem 5.12, Corollary 5.13,
  and repaired Corollary 5.14.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:128, 130, 516-522`: `pid_eq_one_iff_isPositiveImplicative`,
  `mem_pidSet_of_le`, `zero_left_mem_pidSet`, `zero_right_mem_pidSet`, `self_mem_pidSet`,
  `card_pidSet_le_of_not_isPositiveImplicative`, `pid_le_max_bound_of_not_isPositiveImplicative`.
- `Sat_deg_for_BCK_algs.tex:523-538` (Proposition 5.8):
  `card_pidSet_bckUnion`, `pid_bckUnion`, `pid_bckTwo`, `pid_bckUnion_bckTwo`.
- `Sat_deg_for_BCK_algs.tex:540-554` (Theorem 5.9): `pid_threeC`, `MaxPIDAlg`,
  `card_maxPIDAlg`, `maxPIDAlg_isCommutative`, `pid_maxPIDAlg`,
  `maxPIDAlg_not_isPositiveImplicative`, `exists_pid_eq_max`, `pid_hasNoFiniteSatGap`,
  `hasNoFiniteSatGap_pid`.
- `Sat_deg_for_BCK_algs.tex:558-576` (Proposition 5.10): `card_pidSet_isekiExt`, `pid_isekiExt`,
  `MaxPIDLinearAlg`, `card_maxPIDLinearAlg`, `maxPIDLinearAlg_isLinearBCK`, `pid_maxPIDLinearAlg`,
  `maxPIDLinearAlg_not_isPositiveImplicative`, `exists_linear_pid_eq_max`.
- `Sat_deg_for_BCK_algs.tex:578-597`: `IsBCKAtom`, `bckSub_eq_self_of_isBCKAtom`,
  `exists_bckAtom_le`, `card_pidSet_ge_of_two_atoms`, `card_pidSet_ge`, `pid_ge_min_bound`,
  `pid_gt_min_bound_of_two_atoms`.
- `Sat_deg_for_BCK_algs.tex:598-648` (Figure 2 and Theorem 5.11):
  `EvansQ`, `evansQ_isCommutative`, `evansQ_one_equiv_threeC`, `card_pidSet_evansQ`, `pid_evansQ`,
  `exists_pid_eq_min`.
- `Sat_deg_for_BCK_algs.tex:650-686` (Theorem 5.12, and Corollary 5.13):
  `two_mul_card_pidSet_ge_of_isLinearBCK`, `pid_ge_linear_bound`, `pid_bckChain`,
  `exists_linear_pid_eq_min`, `pid_linear_bounds`.
- `Sat_deg_for_BCK_algs.tex:690-696` (Corollary 5.14):
  `pid_eq_one_or_le_eight_ninths_of_bounded_comm`, `hasFiniteSatGap_pid_bounded_comm`,
  `pid_unbounded_comm_counterexample`, `pid_unbounded_comm_hasNoFiniteSatGap`,
  `hasNoFiniteSatGap_pid_unbounded_comm`.

## Formalization Notes

- `Sat_deg_for_BCK_algs.tex:690-696` (Corollary 5.14) omits the boundedness hypothesis inherited
  from Theorems 2.2 and 3.2: among unbounded finite commutative BCK-algebras, the commutative
  family $\mathbf{P}_n$ (`MaxPIDAlg`) achieves $\mathrm{pid}(\mathbf{P}_n) = (n^2 - 1)/n^2$, so
  $\mathbf{P}_4 = \mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ has $\mathrm{pid} = 15/16 > 8/9$
  (`pid_unbounded_comm_counterexample`) and equation $(\mathrm{E}_1)$ has no finite satisfiability
  gap (`pid_unbounded_comm_hasNoFiniteSatGap`). With boundedness restored, the gap $1/9$ holds
  (`pid_eq_one_or_le_eight_ninths_of_bounded_comm`, `hasFiniteSatGap_pid_bounded_comm`).
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### General Properties, Atoms, and Lower/Upper Bounds -/

private theorem card_pos_of_bck (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] :
    0 < Fintype.card A :=
  Fintype.card_pos_iff.mpr ⟨0⟩

private theorem card_ne_zero_subtype (A : Type*) [Zero A] [Fintype A] [DecidableEq A] :
    Fintype.card {x : A // x ≠ 0} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl]
  have h0 : Fintype.card {x : A // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [h0]

/-- The positive implicative degree of a finite BCK-algebra equals $1$ if and only if the algebra
is positive implicative. -/
theorem pid_eq_one_iff_isPositiveImplicative (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : pid A = 1 ↔ IsPositiveImplicative A := by
  rw [pid_def, isPositiveImplicative_iff]
  have hpos : (0 : ℚ) < Fintype.card A := by exact_mod_cast card_pos_of_bck A
  rw [div_eq_one_iff_eq (by positivity)]
  have hcard : (Fintype.card (A × A) : ℚ) = (Fintype.card A : ℚ) ^ 2 := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [← hcard, Nat.cast_inj]
  have huniv : (pidSet A).card = Fintype.card (A × A) ↔ pidSet A = Finset.univ :=
    ⟨Finset.eq_univ_of_card _, fun h ↦ by rw [h, Finset.card_univ]⟩
  rw [huniv, Finset.eq_univ_iff_forall]
  simp only [mem_pidSet, Prod.forall]

/-- If $x \le y$ in a finite BCK-algebra $A$, then $(x, y) \in P(A)$. -/
theorem mem_pidSet_of_le {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {x y : A} (hxy : x ≤ y) : (x, y) ∈ pidSet A := by
  rw [mem_pidSet, (le_iff_bckSub_eq_zero x y).mp hxy, zero_bckSub]

/-- For every $x \in A$, $(0, x) \in P(A)$. -/
theorem zero_left_mem_pidSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : ((0 : A), x) ∈ pidSet A :=
  mem_pidSet_of_le (SubtractiveBCKAlgebra.zero_le x)

/-- For every $x \in A$, $(x, 0) \in P(A)$. -/
theorem zero_right_mem_pidSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : (x, (0 : A)) ∈ pidSet A := by
  simp [mem_pidSet]

/-- For every $x \in A$, $(x, x) \in P(A)$. -/
theorem self_mem_pidSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : (x, x) ∈ pidSet A :=
  mem_pidSet_of_le (SubtractiveBCKAlgebra.le_refl x)

/-- If a finite BCK-algebra $A$ is not positive implicative, then $|P(A)| \le |A|^2 - 1$. -/
theorem card_pidSet_le_of_not_isPositiveImplicative (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hnpi : ¬ IsPositiveImplicative A) :
    (pidSet A).card ≤ Fintype.card A ^ 2 - 1 := by
  rw [isPositiveImplicative_iff] at hnpi
  push Not at hnpi
  rcases hnpi with ⟨x, y, hxy⟩
  have hsub : pidSet A ⊆ Finset.univ.erase (x, y) := fun p hp ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hxy (by rwa [h, mem_pidSet] at hp), Finset.mem_univ p⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, ← sq]
    at hle

/-- Every finite BCK-algebra $A$ of order $n$ that is not positive implicative satisfies
$\mathrm{pid}(A) \le (n^2 - 1) / n^2$. -/
theorem pid_le_max_bound_of_not_isPositiveImplicative (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hnpi : ¬ IsPositiveImplicative A) :
    pid A ≤ ((Fintype.card A : ℚ) ^ 2 - 1) / (Fintype.card A : ℚ) ^ 2 := by
  rw [pid_def]
  have hcard := card_pidSet_le_of_not_isPositiveImplicative A hnpi
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  have hsq : 1 ≤ Fintype.card A ^ 2 := by rw [sq]; nlinarith
  have hcast : ((Fintype.card A ^ 2 - 1 : ℕ) : ℚ) = (Fintype.card A : ℚ) ^ 2 - 1 := by
    rw [Nat.cast_sub hsq]; push_cast; ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### Atoms in BCK-Algebras -/

/-- An element $a$ of a BCK-algebra $A$ is an *atom* if $a \ne 0$ and the only elements below $a$
are $0$ and $a$. -/
def IsBCKAtom {A : Type*} [SubtractiveBCKAlgebra A] (a : A) : Prop :=
  a ≠ 0 ∧ ∀ x : A, x ≤ a → x = 0 ∨ x = a

/-- Unfolding lemma for `IsBCKAtom`. -/
theorem isBCKAtom_def {A : Type*} [SubtractiveBCKAlgebra A] (a : A) :
    IsBCKAtom a = (a ≠ 0 ∧ ∀ x : A, x ≤ a → x = 0 ∨ x = a) := by
  rfl

@[simp]
theorem isBCKAtom_iff {A : Type*} [SubtractiveBCKAlgebra A] (a : A) :
    IsBCKAtom a ↔ a ≠ 0 ∧ ∀ x : A, x ≤ a → x = 0 ∨ x = a := by
  rfl

/-- If $a$ is an atom of a BCK-algebra and $a \not\le b$, then $a \cdot b = a$. -/
theorem bckSub_eq_self_of_isBCKAtom {A : Type*} [SubtractiveBCKAlgebra A] {a b : A}
    (ha : IsBCKAtom a) (hnotle : ¬ a ≤ b) : bckSub a b = a := by
  rcases ha.2 (bckSub a b) (bckSub_le_self a b) with h0 | hself
  · exact False.elim (hnotle ((le_iff_bckSub_eq_zero a b).mpr h0))
  · exact hself

/-- If $a$ and $b$ are distinct atoms of a BCK-algebra, then $a \cdot b = a$. -/
theorem bckSub_eq_self_of_isBCKAtom_ne {A : Type*} [SubtractiveBCKAlgebra A] {a b : A}
    (ha : IsBCKAtom a) (hb : IsBCKAtom b) (hne : a ≠ b) : bckSub a b = a := by
  apply bckSub_eq_self_of_isBCKAtom ha
  intro hle
  rcases hb.2 a hle with h0 | heq
  · exact ha.1 h0
  · exact hne heq

/-- Every nonzero element of a finite BCK-algebra lies above at least one atom. -/
theorem exists_bckAtom_le {A : Type*} [SubtractiveBCKAlgebra A] [Finite A] {x : A} (hx : x ≠ 0) :
    ∃ a : A, IsBCKAtom a ∧ a ≤ x := by
  classical
  have : Fintype A := Fintype.ofFinite A
  suffices h : ∀ n : ℕ, ∀ y : A, y ≠ 0 →
      (Finset.univ.filter fun z : A ↦ z ≤ y).card = n → ∃ a : A, IsBCKAtom a ∧ a ≤ y from
    h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hcard
    by_cases hatom : ∀ z : A, z ≤ y → z = 0 ∨ z = y
    · exact ⟨y, ⟨hy, hatom⟩, SubtractiveBCKAlgebra.le_refl y⟩
    · push Not at hatom
      rcases hatom with ⟨z, hzy, hz0, hzne⟩
      have hssub : (Finset.univ.filter fun w : A ↦ w ≤ z) ⊂
          (Finset.univ.filter fun w : A ↦ w ≤ y) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact SubtractiveBCKAlgebra.le_trans hw hzy
        · have hymem : y ∈ Finset.univ.filter (fun w : A ↦ w ≤ z) := by
            rw [heq]; simp [SubtractiveBCKAlgebra.le_refl]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hymem
          exact hzne (SubtractiveBCKAlgebra.le_antisymm hzy hymem)
      obtain ⟨a, ha, haz⟩ := ih _ (hcard ▸ Finset.card_lt_card hssub) z hz0 rfl
      exact ⟨a, ha, SubtractiveBCKAlgebra.le_trans haz hzy⟩

/-! ### General and Linear Lower Bounds on Positive Implicative Degree -/

private def basePidPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Finset (A × A) :=
  let nz := (Finset.univ : Finset A).erase 0
  Finset.univ.image (fun x : A ↦ ((0 : A), x)) ∪
    nz.image (fun x : A ↦ (x, (0 : A))) ∪
    nz.image (fun x : A ↦ (x, x))

private theorem basePidPairs_subset (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : basePidPairs A ⊆ pidSet A := by
  intro p hp
  simp only [basePidPairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase] at hp
  rcases hp with (⟨x, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
  · exact zero_left_mem_pidSet x
  · exact zero_right_mem_pidSet x
  · exact self_mem_pidSet x

private theorem card_basePidPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : (basePidPairs A).card = 3 * Fintype.card A - 2 := by
  let S₁ : Finset (A × A) := Finset.univ.image (fun x : A ↦ ((0 : A), x))
  let nz : Finset A := Finset.univ.erase (0 : A)
  let S₂ : Finset (A × A) := nz.image (fun x : A ↦ (x, (0 : A)))
  let S₃ : Finset (A × A) := nz.image (fun x : A ↦ (x, x))
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, and_true, Finset.mem_erase, S₁, S₂,
      nz] at hp1 hp2
    rcases hp1 with ⟨_, rfl⟩; rcases hp2 with ⟨_, hy0, hy⟩; exact hy0 (Prod.mk.inj hy).1
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p hp12 hp3 ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, S₁, S₂, S₃, nz] at hp12 hp3
    rcases hp3 with ⟨_, hz0, rfl⟩
    rcases hp12 with ⟨_, hx⟩ | ⟨_, _, hy⟩
    · exact hz0 (Prod.mk.inj hx).1.symm
    · exact hz0 (Prod.mk.inj hy).2.symm
  have h1 : S₁.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ]
  have h2 : S₂.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp [nz]
  have h3 : S₃.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp [nz]
  change (S₁ ∪ S₂ ∪ S₃).card = 3 * Fintype.card A - 2
  rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12, h1, h2, h3]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  omega

private theorem mem_basePidPairs_iff {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (p : A × A) :
    p ∈ basePidPairs A ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
  simp only [basePidPairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · rintro ((⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (h1 | h2 | h12)
    · left; left; exact ⟨p.2, Prod.ext h1.symm rfl⟩
    · by_cases hp1 : p.1 = 0
      · left; left; exact ⟨p.2, Prod.ext hp1.symm rfl⟩
      · left; right; exact ⟨p.1, ⟨hp1, trivial⟩, Prod.ext rfl h2.symm⟩
    · by_cases hp1 : p.1 = 0
      · left; left; exact ⟨p.2, Prod.ext hp1.symm rfl⟩
      · right; exact ⟨p.1, ⟨hp1, trivial⟩, Prod.ext rfl h12⟩

/-- If a finite BCK-algebra $A$ has at least two distinct atoms, then $|P(A)| \ge 4|A| - 3$. -/
theorem card_pidSet_ge_of_two_atoms (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (htwo : ∃ a₁ a₂ : A, IsBCKAtom a₁ ∧ IsBCKAtom a₂ ∧ a₁ ≠ a₂) :
    4 * Fintype.card A - 3 ≤ (pidSet A).card := by
  classical
  rcases htwo with ⟨a₁, a₂, ha₁, ha₂, hne⟩
  let S_atom : Finset (A × A) := {(a₁, a₂), (a₂, a₁)}
  let R : Finset A := ((Finset.univ.erase (0 : A)).erase a₁).erase a₂
  have hex : ∀ b ∈ R, ∃ c : A, c ≠ 0 ∧ c ≠ b ∧ (c, b) ∈ pidSet A := by
    intro b hb
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    rcases hb with ⟨_, hb_a₁, hb0⟩
    obtain ⟨a, ha, hab⟩ := exists_bckAtom_le hb0
    by_cases hba : a = b
    · subst hba
      refine ⟨a₁, ha₁.1, Ne.symm hb_a₁, ?_⟩
      simp only [mem_pidSet, bckSub_eq_self_of_isBCKAtom_ne ha₁ ha (Ne.symm hb_a₁)]
    · exact ⟨a, ha.1, hba, mem_pidSet_of_le hab⟩
  let g : A → A × A := fun b ↦ (if h : b ∈ R then Classical.choose (hex b h) else 0, b)
  let S_rest : Finset (A × A) := R.image g
  have hS_atom_sub : S_atom ⊆ pidSet A := by
    intro p hp
    simp only [S_atom, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp only [mem_pidSet, bckSub_eq_self_of_isBCKAtom_ne ha₁ ha₂ hne]
    · simp only [mem_pidSet, bckSub_eq_self_of_isBCKAtom_ne ha₂ ha₁ hne.symm]
  have hS_rest_sub : S_rest ⊆ pidSet A := by
    intro p hp
    simp only [S_rest, Finset.mem_image] at hp
    rcases hp with ⟨b, hb, rfl⟩
    simp only [g, hb, ↓reduceDIte]
    exact (Classical.choose_spec (hex b hb)).2.2
  have hdisj1 : Disjoint (basePidPairs A) S_atom := Finset.disjoint_left.mpr fun p hp0 hpA ↦ by
    rw [mem_basePidPairs_iff] at hp0
    simp only [S_atom, Finset.mem_insert, Finset.mem_singleton] at hpA
    rcases hpA with rfl | rfl <;> rcases hp0 with h | h | h
    · exact ha₁.1 h
    · exact ha₂.1 h
    · exact hne h
    · exact ha₂.1 h
    · exact ha₁.1 h
    · exact hne h.symm
  have hdisj2 : Disjoint (basePidPairs A ∪ S_atom) S_rest :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [S_rest, Finset.mem_image] at hp2
      rcases hp2 with ⟨b, hb, rfl⟩
      have hspec := Classical.choose_spec (hex b hb)
      have hb_mem := hb
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hb_mem
      simp only [Finset.mem_union, mem_basePidPairs_iff, S_atom, Finset.mem_insert,
        Finset.mem_singleton, g, hb, ↓reduceDIte, Prod.mk.injEq] at hp1
      rcases hp1 with (h1 | h2 | h12) | (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hspec.1 h1
      · exact hb_mem.2.2 h2
      · exact hspec.2.1 h12
      · exact hb_mem.1 h2
      · exact hb_mem.2.1 h2
  have hcard_atom : S_atom.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hcard_rest : S_rest.card = Fintype.card A - 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    have h1 : a₁ ∈ (Finset.univ : Finset A).erase 0 :=
      Finset.mem_erase.mpr ⟨ha₁.1, Finset.mem_univ _⟩
    have h2 : a₂ ∈ ((Finset.univ : Finset A).erase 0).erase a₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨ha₂.1, Finset.mem_univ _⟩⟩
    simp only [R, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]
    omega
  have hge3 : 3 ≤ Fintype.card A := by
    have h3 : ({0, a₁, a₂} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₁.1.symm, ha₂.1.symm]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact h3 ▸ Finset.card_le_univ _
  have hle := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (basePidPairs_subset A) hS_atom_sub) hS_rest_sub)
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_basePidPairs A, hcard_atom, hcard_rest] at hle
  omega

/-- Every finite BCK-algebra $A$ of order $n$ satisfies $|P(A)| \ge 4n - 4$. -/
theorem card_pidSet_ge (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    4 * Fintype.card A - 4 ≤ (pidSet A).card := by
  by_cases hle2 : Fintype.card A ≤ 2
  · have hbase := Finset.card_le_card (basePidPairs_subset A)
    rw [card_basePidPairs A] at hbase
    have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
    omega
  · have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : A)
    obtain ⟨a, ha, _⟩ := exists_bckAtom_le hx₀
    by_cases htwo : ∃ a₂ : A, IsBCKAtom a₂ ∧ a ≠ a₂
    · rcases htwo with ⟨a₂, ha₂, hne⟩
      have h := card_pidSet_ge_of_two_atoms A ⟨a, a₂, ha, ha₂, hne⟩
      omega
    · push Not at htwo
      let R : Finset A := (Finset.univ.erase (0 : A)).erase a
      let S_a : Finset (A × A) := R.image (fun b ↦ (a, b))
      have hS_a_sub : S_a ⊆ pidSet A := fun p hp ↦ by
        simp only [S_a, R, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hp
        rcases hp with ⟨b, ⟨_, hb0⟩, rfl⟩
        obtain ⟨a', ha', ha'b⟩ := exists_bckAtom_le hb0
        exact mem_pidSet_of_le ((htwo a' ha').symm ▸ ha'b)
      have hdisj : Disjoint (basePidPairs A) S_a := Finset.disjoint_left.mpr fun p hp0 hpA ↦ by
        rw [mem_basePidPairs_iff] at hp0
        simp only [S_a, R, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hpA
        rcases hpA with ⟨b, ⟨hba, hb0⟩, rfl⟩
        rcases hp0 with h | h | h
        · exact ha.1 h
        · exact hb0 h
        · exact hba h.symm
      have hcard_a : S_a.card = Fintype.card A - 2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
        have ha_mem : a ∈ (Finset.univ : Finset A).erase 0 :=
          Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ _⟩
        simp only [R, Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]
        omega
      have hle := Finset.card_le_card (Finset.union_subset (basePidPairs_subset A) hS_a_sub)
      rw [Finset.card_union_of_disjoint hdisj, card_basePidPairs A, hcard_a] at hle
      omega

/-- Every finite BCK-algebra $A$ of order $n$ satisfies $\mathrm{pid}(A) \ge (4n - 4) / n^2$. -/
theorem pid_ge_min_bound (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (4 * (Fintype.card A : ℚ) - 4) / (Fintype.card A : ℚ) ^ 2 ≤ pid A := by
  rw [pid_def]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  have hcast : ((4 * Fintype.card A - 4 : ℕ) : ℚ) = 4 * (Fintype.card A : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_pidSet_ge A) (by positivity)

/-- Every finite BCK-algebra $A$ of order $n$ with at least two distinct atoms satisfies
$\mathrm{pid}(A) > (4n - 4) / n^2$; hence the minimum value $(4n - 4)/n^2$ can only be achieved
by an algebra with a unique atom. -/
theorem pid_gt_min_bound_of_two_atoms (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (htwo : ∃ a₁ a₂ : A, IsBCKAtom a₁ ∧ IsBCKAtom a₂ ∧ a₁ ≠ a₂) :
    (4 * (Fintype.card A : ℚ) - 4) / (Fintype.card A : ℚ) ^ 2 < pid A := by
  rw [pid_def]
  have hcard := card_pidSet_ge_of_two_atoms A htwo
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  have hlt_nat : 4 * Fintype.card A - 4 < (pidSet A).card := by omega
  have hcast : ((4 * Fintype.card A - 4 : ℕ) : ℚ) = 4 * (Fintype.card A : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hden : (0 : ℚ) < (Fintype.card A : ℚ) ^ 2 := by
    have : (0 : ℚ) < Fintype.card A := by exact_mod_cast hpos
    positivity
  rw [← hcast]
  exact div_lt_div_of_pos_right (by exact_mod_cast hlt_nat) hden

/-- Every finite linear BCK-algebra $A$ of order $n$ satisfies $2 |P(A)| \ge n^2 + 3n - 2$. -/
theorem two_mul_card_pidSet_ge_of_isLinearBCK (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hlin : IsLinearBCK A) :
    Fintype.card A ^ 2 + 3 * Fintype.card A - 2 ≤ 2 * (pidSet A).card := by
  classical
  let U : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.1 ≤ p.2
  let L : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.2 ≤ p.1
  let Z : Finset (A × A) := (Finset.univ.erase (0 : A)).image (fun x : A ↦ (x, (0 : A)))
  have hUL : U ∪ L = Finset.univ := by
    ext ⟨x, y⟩
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (isLinearBCK_iff A).mp hlin x y
  have hInter : U ∩ L = Finset.univ.image (fun x : A ↦ (x, x)) := by
    ext ⟨x, y⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x, rfl, SubtractiveBCKAlgebra.le_antisymm h1 h2⟩,
      fun ⟨z, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ SubtractiveBCKAlgebra.le_refl z,
        h1 ▸ h2 ▸ SubtractiveBCKAlgebra.le_refl z⟩⟩
  have hcardL : L.card = U.card := Finset.card_bij (fun p _ ↦ Prod.swap p)
    (fun _ hp ↦ by simpa [L, U] using hp) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨Prod.swap p, by simpa [L, U] using hp, Prod.swap_swap p⟩)
  have hcardInter : (U ∩ L).card = Fintype.card A := by
    rw [hInter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have h2U : 2 * U.card = Fintype.card A ^ 2 + Fintype.card A := by
    have h := Finset.card_union_add_card_inter U L
    rw [hUL, Finset.card_univ, Fintype.card_prod, ← sq, hcardInter, hcardL] at h
    omega
  have hdisj : Disjoint U Z := Finset.disjoint_left.mpr fun p hpU hpZ ↦ by
    simp only [U, Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase] at hpU hpZ
    rcases hpZ with ⟨x, ⟨hx0, _⟩, rfl⟩
    exact hx0 (eq_zero_of_le_zero hpU)
  have hsub : U ∪ Z ⊆ pidSet A := fun p hp ↦ by
    simp only [Finset.mem_union, U, Z, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase] at hp
    rcases hp with hle | ⟨x, _, rfl⟩
    · exact mem_pidSet_of_le hle
    · exact zero_right_mem_pidSet x
  have hcardZ : Z.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hle : U.card + Z.card ≤ (pidSet A).card :=
    Finset.card_union_of_disjoint hdisj ▸ Finset.card_le_card hsub
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  omega

/-- Every finite linear BCK-algebra $A$ of order $n$ satisfies
$\mathrm{pid}(A) \ge (n^2 + 3n - 2) / (2n^2)$. -/
theorem pid_ge_linear_bound (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hlin : IsLinearBCK A) :
    ((Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2) / (2 * (Fintype.card A : ℚ) ^ 2) ≤
      pid A := by
  rw [pid_def]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  have hnat := two_mul_card_pidSet_ge_of_isLinearBCK A hlin
  have hge2 : 2 ≤ Fintype.card A ^ 2 + 3 * Fintype.card A := by rw [sq]; nlinarith
  have hrat : (Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2 ≤
      2 * ((pidSet A).card : ℚ) := by
    have hq : ((Fintype.card A ^ 2 + 3 * Fintype.card A - 2 : ℕ) : ℚ) ≤
        ((2 * (pidSet A).card : ℕ) : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hge2] at hq; push_cast at hq; linarith
  have hden : (0 : ℚ) < (Fintype.card A : ℚ) ^ 2 := by
    have : (0 : ℚ) < Fintype.card A := by exact_mod_cast hpos
    positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith

/-! ### Proposition 5.8: Positive Implicative Degree of Binary BCK-Unions -/

/-- The number of positive implicative pairs in the binary BCK-union $A \sqcup B$ equals
$|P(A)| + |P(B)| + 2(|A| - 1)(|B| - 1) - 1$. -/
theorem card_pidSet_bckUnion (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (pidSet (BCKUnion A B)).card =
      (pidSet A).card + (pidSet B).card +
        2 * (Fintype.card A - 1) * (Fintype.card B - 1) - 1 := by
  let fL : A × A → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedLeft p.1, BCKUnion.embedLeft p.2)
  let fR : B × B → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedRight p.1, BCKUnion.embedRight p.2)
  let fLR : {x : A // x ≠ 0} × {y : B // y ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inl p.1, BCKUnion.inr p.2)
  let fRL : {y : B // y ≠ 0} × {x : A // x ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inr p.1, BCKUnion.inl p.2)
  let S_A := (pidSet A).image fL
  let S_B := ((pidSet B).erase (0, 0)).image fR
  let S_LR := Finset.univ.image fLR
  let S_RL := Finset.univ.image fRL
  have hfL_inj : Function.Injective fL := fun _ _ h ↦
    Prod.ext (BCKUnion.embedLeft_injective (Prod.mk.inj h).1)
      (BCKUnion.embedLeft_injective (Prod.mk.inj h).2)
  have hfR_inj : Function.Injective fR := fun _ _ h ↦
    Prod.ext (BCKUnion.embedRight_injective (Prod.mk.inj h).1)
      (BCKUnion.embedRight_injective (Prod.mk.inj h).2)
  have hfLR_inj : Function.Injective fLR := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    injection h1 with ha; injection h2 with hb; exact Prod.ext ha hb
  have hfRL_inj : Function.Injective fRL := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ h
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    injection h1 with hb; injection h2 with ha; exact Prod.ext hb ha
  have hembedLeft_ne_inr : ∀ (x : A) (b : {y : B // y ≠ 0}),
      BCKUnion.embedLeft (B := B) x ≠ BCKUnion.inr b := fun x _ ↦ by
    by_cases hx : x = 0 <;> simp [hx, ← BCKUnion.zero_def]
  have hembedRight_ne_inl : ∀ (y : B) (a : {x : A // x ≠ 0}),
      BCKUnion.embedRight (A := A) y ≠ BCKUnion.inl a := fun y _ ↦ by
    by_cases hy : y = 0 <;> simp [hy, ← BCKUnion.zero_def]
  have heq : pidSet (BCKUnion A B) = S_A ∪ S_B ∪ S_LR ∪ S_RL := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and,
      mem_pidSet, S_A, S_B, S_LR, S_RL, fL, fR, fLR, fRL]
    cases x with
    | zero =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inl ⟨(0, 0), by simp, by simp⟩))
      | inl a =>
        simp only [BCKUnion.zero_def, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inl ⟨(0, a.1), by simp, by simp [a.2]⟩))
      | inr b =>
        simp only [BCKUnion.zero_def, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨(0, b.1), ⟨fun h ↦ b.2 (Prod.mk.inj h).2, by simp⟩,
          by simp [b.2]⟩))
    | inl a =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, bckSub_zero, true_iff]
        exact Or.inl (Or.inl (Or.inl ⟨(a.1, 0), by simp, by simp [a.2]⟩))
      | inl a' =>
        have hlhs : bckSub (bckSub (BCKUnion.inl a : BCKUnion A B) (BCKUnion.inl a'))
            (BCKUnion.inl a') = BCKUnion.embedLeft (bckSub (bckSub a.1 a'.1) a'.1) := by
          rw [BCKUnion.bckSub_inl_inl, ← BCKUnion.embedLeft_ne_zero a'.2, BCKUnion.embedLeft_bckSub]
        rw [hlhs, BCKUnion.bckSub_inl_inl, BCKUnion.embedLeft_injective.eq_iff]
        constructor
        · intro h
          exact Or.inl (Or.inl (Or.inl ⟨(a.1, a'.1), h, by simp [a.2, a'.2]⟩))
        · rintro (((⟨⟨u, v⟩, huv, hEq⟩ | ⟨⟨u, _⟩, _, hEq⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩)
          · have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2
            rw [← BCKUnion.embedLeft_ne_zero a.2] at h1
            rw [← BCKUnion.embedLeft_ne_zero a'.2] at h2
            rwa [← BCKUnion.embedLeft_injective h1, ← BCKUnion.embedLeft_injective h2]
          · exact False.elim (hembedRight_ne_inl u a (Prod.mk.inj hEq).1)
          · cases (Prod.mk.inj hEq).2
          · cases (Prod.mk.inj hEq).1
      | inr b =>
        simp only [BCKUnion.bckSub_inl_inr, true_iff]
        exact Or.inl (Or.inr ⟨(a, b), rfl⟩)
    | inr b =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, bckSub_zero, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨(b.1, 0), ⟨fun h ↦ b.2 (Prod.mk.inj h).1, by simp⟩,
          by simp [b.2]⟩))
      | inl a =>
        simp only [BCKUnion.bckSub_inr_inl, true_iff]
        exact Or.inr ⟨(b, a), rfl⟩
      | inr b' =>
        have hlhs : bckSub (bckSub (BCKUnion.inr b : BCKUnion A B) (BCKUnion.inr b'))
            (BCKUnion.inr b') = BCKUnion.embedRight (bckSub (bckSub b.1 b'.1) b'.1) := by
          rw [BCKUnion.bckSub_inr_inr, ← BCKUnion.embedRight_ne_zero b'.2,
            BCKUnion.embedRight_bckSub]
        rw [hlhs, BCKUnion.bckSub_inr_inr, BCKUnion.embedRight_injective.eq_iff]
        constructor
        · intro h
          exact Or.inl (Or.inl (Or.inr ⟨(b.1, b'.1), ⟨fun h0 ↦ b.2 (Prod.mk.inj h0).1, h⟩,
            by simp [b.2, b'.2]⟩))
        · rintro (((⟨⟨u, _⟩, _, hEq⟩ | ⟨⟨u, v⟩, ⟨_, huv⟩, hEq⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩)
          · exact False.elim (hembedLeft_ne_inr u b (Prod.mk.inj hEq).1)
          · have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2
            rw [← BCKUnion.embedRight_ne_zero b.2] at h1
            rw [← BCKUnion.embedRight_ne_zero b'.2] at h2
            rwa [← BCKUnion.embedRight_injective h1, ← BCKUnion.embedRight_injective h2]
          · cases (Prod.mk.inj hEq).1
          · cases (Prod.mk.inj hEq).2
  have hdisj_AB : Disjoint S_A S_B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    simp only [Finset.mem_image, Finset.mem_erase, S_A, S_B, fL, fR] at hpA hpB
    rcases hpA with ⟨⟨a1, a2⟩, _, rfl⟩
    rcases hpB with ⟨⟨b1, b2⟩, ⟨hbne, _⟩, hEq⟩
    by_cases hb1 : b1 = 0
    · by_cases hb2 : b2 = 0
      · exact hbne (Prod.ext hb1 hb2)
      · exact hembedLeft_ne_inr a2 ⟨b2, hb2⟩
          (by rw [← BCKUnion.embedRight_ne_zero hb2]; exact (Prod.mk.inj hEq).2.symm)
    · exact hembedLeft_ne_inr a1 ⟨b1, hb1⟩
        (by rw [← BCKUnion.embedRight_ne_zero hb1]; exact (Prod.mk.inj hEq).1.symm)
  have hdisj_AB_LR : Disjoint (S_A ∪ S_B) S_LR := Finset.disjoint_left.mpr fun p hpAB hpLR ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S_A, S_B, S_LR,
      fL, fR, fLR] at hpAB hpLR
    rcases hpLR with ⟨⟨a, b⟩, rfl⟩
    rcases hpAB with ⟨⟨_, a2⟩, _, hEq⟩ | ⟨⟨b1, _⟩, _, hEq⟩
    · exact hembedLeft_ne_inr a2 b (Prod.mk.inj hEq).2
    · exact hembedRight_ne_inl b1 a (Prod.mk.inj hEq).1
  have hdisj_ABLR_RL : Disjoint (S_A ∪ S_B ∪ S_LR) S_RL :=
    Finset.disjoint_left.mpr fun p hp hpRL ↦ by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S_A, S_B, S_LR,
        S_RL, fL, fR, fLR, fRL] at hp hpRL
      rcases hpRL with ⟨⟨b, a⟩, rfl⟩
      rcases hp with (⟨⟨a1, _⟩, _, hEq⟩ | ⟨⟨_, b2⟩, _, hEq⟩) | ⟨_, hEq⟩
      · exact hembedLeft_ne_inr a1 b (Prod.mk.inj hEq).1
      · exact hembedRight_ne_inl b2 a (Prod.mk.inj hEq).2
      · cases (Prod.mk.inj hEq).1
  have h00B : ((0 : B), (0 : B)) ∈ pidSet B := zero_left_mem_pidSet 0
  have hBpos : 1 ≤ (pidSet B).card := Finset.card_pos.mpr ⟨(0, 0), h00B⟩
  rw [heq, Finset.card_union_of_disjoint hdisj_ABLR_RL, Finset.card_union_of_disjoint hdisj_AB_LR,
    Finset.card_union_of_disjoint hdisj_AB, Finset.card_image_of_injective _ hfL_inj,
    Finset.card_image_of_injective _ hfR_inj, Finset.card_erase_of_mem h00B,
    Finset.card_image_of_injective _ hfLR_inj, Finset.card_image_of_injective _ hfRL_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    card_ne_zero_subtype A, card_ne_zero_subtype B, mul_comm (Fintype.card B - 1), mul_assoc 2]
  omega

/-- Positive implicative degree of a binary BCK-union $A \sqcup B$: if $|A| = n$, $|B| = m$,
$\mathrm{pid}(A) = k / n^2$, and $\mathrm{pid}(B) = \ell / m^2$, then
$\mathrm{pid}(A \sqcup B) = (k + \ell + 2(n - 1)(m - 1) - 1) / (n + m - 1)^2$. -/
theorem pid_bckUnion {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {n m k l : ℕ}
    (hn : Fintype.card A = n) (hm : Fintype.card B = m)
    (hA : pid A = (k : ℚ) / (n : ℚ) ^ 2) (hB : pid B = (l : ℚ) / (m : ℚ) ^ 2) :
    pid (BCKUnion A B) =
      ((k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1) / ((n : ℚ) + m - 1) ^ 2 := by
  have hn1 : 1 ≤ n := hn ▸ card_pos_of_bck A
  have hm1 : 1 ≤ m := hm ▸ card_pos_of_bck B
  have hn0 : ((n : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn1
    positivity
  have hm0 : ((m : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < m := by exact_mod_cast hm1
    positivity
  have hk : (pidSet A).card = k := by
    rw [pid_def, hn] at hA; exact_mod_cast (div_left_inj₀ hn0).mp hA
  have hl : (pidSet B).card = l := by
    rw [pid_def, hm] at hB; exact_mod_cast (div_left_inj₀ hm0).mp hB
  have hl1 : 1 ≤ l := hl ▸ Finset.card_pos.mpr ⟨(0, 0), zero_left_mem_pidSet 0⟩
  rw [pid_def, card_pidSet_bckUnion, BCKUnion.card_bckUnion, hn, hm, hk, hl]
  have hnum : ((k + l + 2 * (n - 1) * (m - 1) - 1 : ℕ) : ℚ) =
      (k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub hn1, Nat.cast_sub hm1]; ring
  have hden : ((n + m - 1 : ℕ) : ℚ) = (n : ℚ) + m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hnum, hden]

/-- The 2-element BCK-algebra $\mathbf{2}$ has positive implicative degree $1$. -/
theorem pid_bckTwo : pid BCKTwo = 1 :=
  (pid_eq_one_iff_isPositiveImplicative BCKTwo).mpr bckTwo_isPositiveImplicative

/-- Positive implicative degree of $A \sqcup \mathbf{2}$: if $|A| = n$ and
$\mathrm{pid}(A) = k / n^2$, then
$\mathrm{pid}(A \sqcup \mathbf{2}) = (k + 2n + 1) / (n + 1)^2$. -/
theorem pid_bckUnion_bckTwo {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n k : ℕ} (hn : Fintype.card A = n) (hA : pid A = (k : ℚ) / (n : ℚ) ^ 2) :
    pid (BCKUnion A BCKTwo) = ((k : ℚ) + 2 * n + 1) / ((n : ℚ) + 1) ^ 2 := by
  have h2 : pid BCKTwo = ((4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) ^ 2 := by rw [pid_bckTwo]; norm_num
  rw [pid_bckUnion hn (BCKChain.card_bckChain 2) hA h2]; push_cast; ring

/-! ### Family `MaxPIDAlg` ($\mathbf{P}_n$) and Theorem 5.9 -/

/-- The 3-element algebra $\mathbf{3}^{\mathrm{c}}$ has positive implicative degree $8/9$. -/
theorem pid_threeC : pid ThreeC = 8 / 9 := by
  rw [← satDeg_pidEq_eq_pid, satDeg_pidEq_bckChain_three]

/-- Recursive carrier and finite BCK-algebra structure for the family $\mathbf{P}_{k+3}$. -/
@[expose]
def maxPIDAlgRec :
    ℕ → Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A), DecidableEq A
  | 0 => ⟨ThreeC, inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    let _ : SubtractiveBCKAlgebra (maxPIDAlgRec k).1 := (maxPIDAlgRec k).2.1
    let _ : Fintype (maxPIDAlgRec k).1 := (maxPIDAlgRec k).2.2.1
    let _ : DecidableEq (maxPIDAlgRec k).1 := (maxPIDAlgRec k).2.2.2
    ⟨BCKUnion (maxPIDAlgRec k).1 BCKTwo, inferInstance, inferInstance, inferInstance⟩

/-- The recursive family $\mathbf{P}_{k+3}$ of commutative non-positive-implicative BCK-algebras
of order $k + 3$ realizing the maximum positive implicative degree $((k+3)^2 - 1)/(k+3)^2$,
defined by $\mathbf{P}_3 = \mathbf{3}^{\mathrm{c}}$ and
$\mathbf{P}_{n+1} = \mathbf{P}_n \sqcup \mathbf{2}$. -/
@[expose]
def MaxPIDAlg (k : ℕ) : Type :=
  (maxPIDAlgRec k).1

instance instSubtractiveBCKAlgebraMaxPIDAlg (k : ℕ) : SubtractiveBCKAlgebra (MaxPIDAlg k) :=
  (maxPIDAlgRec k).2.1

instance instFintypeMaxPIDAlg (k : ℕ) : Fintype (MaxPIDAlg k) :=
  (maxPIDAlgRec k).2.2.1

instance instDecidableEqMaxPIDAlg (k : ℕ) : DecidableEq (MaxPIDAlg k) :=
  (maxPIDAlgRec k).2.2.2

/-- The algebra $\mathbf{P}_{k+3}$ has cardinality $k + 3$. -/
@[simp]
theorem card_maxPIDAlg (k : ℕ) : Fintype.card (MaxPIDAlg k) = k + 3 := by
  induction k with
  | zero => exact BCKChain.card_bckChain 3
  | succ k ih =>
    change Fintype.card (BCKUnion (MaxPIDAlg k) BCKTwo) = k + 1 + 3
    rw [BCKUnion.card_bckUnion, ih, BCKChain.card_bckChain]
    omega

/-- Every algebra $\mathbf{P}_{k+3}$ is commutative. -/
theorem maxPIDAlg_isCommutative (k : ℕ) : IsCommutative (MaxPIDAlg k) := by
  induction k with
  | zero => exact threeC_isCommutative
  | succ k ih =>
    change IsCommutative (BCKUnion (MaxPIDAlg k) BCKTwo)
    exact BCKUnion.isCommutative_of_isCommutative ih bckTwo_isCommutative

/-- The algebra $\mathbf{P}_{k+3}$ has positive implicative degree
$((k+3)^2 - 1) / (k+3)^2$. -/
theorem pid_maxPIDAlg (k : ℕ) :
    pid (MaxPIDAlg k) = (((k + 3 : ℕ) : ℚ) ^ 2 - 1) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
  induction k with
  | zero => change pid ThreeC = _; rw [pid_threeC]; norm_num
  | succ k ih =>
    have hsq : 1 ≤ (k + 3) ^ 2 := by rw [sq]; nlinarith
    have ih' : pid (MaxPIDAlg k) = (((k + 3) ^ 2 - 1 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
      rw [ih, Nat.cast_sub hsq]; push_cast; rfl
    change pid (BCKUnion (MaxPIDAlg k) BCKTwo) = _
    rw [pid_bckUnion_bckTwo (card_maxPIDAlg k) ih', Nat.cast_sub hsq]
    push_cast; ring

/-- Every algebra $\mathbf{P}_{k+3}$ is not positive implicative. -/
theorem maxPIDAlg_not_isPositiveImplicative (k : ℕ) : ¬ IsPositiveImplicative (MaxPIDAlg k) := by
  rw [← pid_eq_one_iff_isPositiveImplicative, pid_maxPIDAlg]
  rw [div_eq_one_iff_eq (by positivity)]
  norm_num

/-- For every $n \ge 3$, there exists a non-positive-implicative finite BCK-algebra of order $n$
realizing the maximum positive implicative degree $(n^2 - 1) / n^2$. -/
theorem exists_pid_eq_max (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬ IsPositiveImplicative A ∧
        pid A = ((n : ℚ) ^ 2 - 1) / (n : ℚ) ^ 2 := by
  refine ⟨MaxPIDAlg (n - 3), inferInstance, inferInstance, inferInstance,
    by rw [card_maxPIDAlg]; omega, maxPIDAlg_not_isPositiveImplicative (n - 3), ?_⟩
  rw [pid_maxPIDAlg, show n - 3 + 3 = n by omega]

/-- Among all finite (not necessarily bounded) commutative BCK-algebras, the positive implicative
equation $(\mathrm{E}_1)$ has no finite satisfiability gap: for every $\varepsilon > 0$, there
exists a finite commutative BCK-algebra $A$ with $\mathrm{pid}(A) < 1$ and
$1 - \varepsilon < \mathrm{pid}(A)$. -/
theorem pid_unbounded_comm_hasNoFiniteSatGap (ε : ℚ) (hε : 0 < ε) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      IsCommutative A ∧ pid A < 1 ∧ 1 - ε < pid A := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨MaxPIDAlg m, inferInstance, inferInstance, inferInstance,
    maxPIDAlg_isCommutative m, ?_, ?_⟩
  · rw [pid_maxPIDAlg, div_lt_one (by positivity)]; linarith
  · rw [pid_maxPIDAlg]
    have hpos : (0 : ℚ) < ((m + 3 : ℕ) : ℚ) := by positivity
    have hge1 : (1 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by
      have : 1 ≤ m + 3 := by omega
      exact_mod_cast this
    have hmk : (m : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := by
      have : m ≤ m + 3 := by omega
      exact_mod_cast this
    have h1ε : 1 / ε < ((m + 3 : ℕ) : ℚ) ^ 2 := by
      calc 1 / ε < (m : ℚ) := hm
        _ ≤ ((m + 3 : ℕ) : ℚ) := hmk
        _ = ((m + 3 : ℕ) : ℚ) * 1 := (mul_one _).symm
        _ ≤ ((m + 3 : ℕ) : ℚ) * ((m + 3 : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hge1 hpos.le
        _ = ((m + 3 : ℕ) : ℚ) ^ 2 := (sq _).symm
    have h1lt : 1 < ε * ((m + 3 : ℕ) : ℚ) ^ 2 := (div_lt_iff₀ hε).mp h1ε |> fun h ↦ by linarith
    rw [lt_div_iff₀ (by positivity)]; linarith

/-- For every $\varepsilon > 0$, there exists a finite BCK-algebra $A$ with
$\mathrm{pid}(A) \neq 1$ and $1 - \varepsilon < \mathrm{pid}(A)$. -/
theorem pid_hasNoFiniteSatGap (ε : ℚ) (hε : 0 < ε) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      pid A ≠ 1 ∧ 1 - ε < pid A := by
  obtain ⟨A, hA, hF, hD, _, hlt, hgt⟩ := pid_unbounded_comm_hasNoFiniteSatGap ε hε
  exact ⟨A, hA, hF, hD, ne_of_lt hlt, hgt⟩

/-- In the language of BCK-algebras, the positive implicative equation
$(x \cdot y) \cdot y = x \cdot y$ has no finite satisfiability gap. -/
theorem hasNoFiniteSatGap_pid :
    HasNoFiniteSatGap
      (ι := Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A), DecidableEq A)
      (fun x ↦ @pid x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [hasNoFiniteSatGap_iff]
  intro ε hgap
  rw [hasFiniteSatGap_iff] at hgap
  obtain ⟨A, hA, hF, hD, hne, hgt⟩ := pid_hasNoFiniteSatGap ε hgap.1
  rcases hgap.2 ⟨A, hA, hF, hD⟩ with heq | hle
  · exact hne heq
  · linarith

/-! ### Proposition 5.10 and Linear Maximal Family `MaxPIDLinearAlg` ($\mathbf{P}'_n$) -/

/-- The number of positive implicative pairs in Iséki's extension $A \oplus \top$ equals
$|P(A)| + 2|A| + 1$. -/
theorem card_pidSet_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (pidSet (IsekiExt A)).card = (pidSet A).card + 2 * Fintype.card A + 1 := by
  let fOf : A × A → IsekiExt A × IsekiExt A := fun p ↦ (IsekiExt.of p.1, IsekiExt.of p.2)
  let fL : A → IsekiExt A × IsekiExt A := fun a ↦ (IsekiExt.of a, IsekiExt.top)
  let fR : A → IsekiExt A × IsekiExt A := fun a ↦ (IsekiExt.top, IsekiExt.of a)
  let S_of := (pidSet A).image fOf
  let S_L := Finset.univ.image fL
  let S_R := Finset.univ.image fR
  let S_top : Finset (IsekiExt A × IsekiExt A) := {(IsekiExt.top, IsekiExt.top)}
  have hfOf_inj : Function.Injective fOf := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    injection h1 with ha1; injection h2 with ha2; exact Prod.ext ha1 ha2
  have hfL_inj : Function.Injective fL := fun _ _ h ↦ by have h1 := (Prod.mk.inj h).1; injection h1
  have hfR_inj : Function.Injective fR := fun _ _ h ↦ by have h2 := (Prod.mk.inj h).2; injection h2
  have heq : pidSet (IsekiExt A) = S_of ∪ S_L ∪ S_R ∪ S_top := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, mem_pidSet, S_of, S_L, S_R, S_top, fOf, fL, fR]
    cases x with
    | of a =>
      cases y with
      | of b =>
        simp only [IsekiExt.bckSub_of_of, IsekiExt.of.injEq, Prod.mk.injEq, reduceCtorEq,
          and_false, false_and, exists_false, or_false]
        exact ⟨fun h ↦ ⟨(a, b), h, rfl, rfl⟩, fun ⟨⟨_, _⟩, huv, rfl, rfl⟩ ↦ huv⟩
      | top =>
        simp only [IsekiExt.bckSub_of_top, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
    | top =>
      cases y with
      | of b =>
        simp only [IsekiExt.bckSub_top_of, true_iff]
        exact Or.inl (Or.inr ⟨b, rfl⟩)
      | top =>
        simp only [IsekiExt.bckSub_top_top, zero_bckSub, true_iff]
        exact Or.inr trivial
  have hdisj1 : Disjoint S_of S_L := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_of, S_L, fOf, fL] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, h⟩; cases (Prod.mk.inj h).2
  have hdisj2 : Disjoint (S_of ∪ S_L) S_R := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S_of, S_L, S_R,
      fOf, fL, fR] at hp1 hp2
    rcases hp2 with ⟨_, rfl⟩
    rcases hp1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases (Prod.mk.inj h).1
  have hdisj3 : Disjoint (S_of ∪ S_L ∪ S_R) S_top := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, S_of, S_L, S_R, S_top, fOf, fL, fR] at hp1 hp2
    subst hp2
    rcases hp1 with (⟨_, _, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).2
  rw [heq, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, Finset.card_image_of_injective _ hfOf_inj,
    Finset.card_image_of_injective _ hfL_inj, Finset.card_image_of_injective _ hfR_inj,
    Finset.card_univ, Finset.card_singleton]
  omega

/-- Positive implicative degree of Iséki's extension $A \oplus \top$: if $|A| = n$ and
$\mathrm{pid}(A) = k / n^2$, then
$\mathrm{pid}(A \oplus \top) = (k + 2n + 1) / (n + 1)^2$. -/
theorem pid_isekiExt {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n k : ℕ} (hn : Fintype.card A = n) (hA : pid A = (k : ℚ) / (n : ℚ) ^ 2) :
    pid (IsekiExt A) = ((k : ℚ) + 2 * n + 1) / ((n : ℚ) + 1) ^ 2 := by
  have hn1 : 1 ≤ n := hn ▸ card_pos_of_bck A
  have hn0 : ((n : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn1
    positivity
  have hk : (pidSet A).card = k := by
    rw [pid_def, hn] at hA; exact_mod_cast (div_left_inj₀ hn0).mp hA
  rw [pid_def, card_pidSet_isekiExt, IsekiExt.card_isekiExt, hn, hk]
  push_cast; rfl

/-- The recursive family $\mathbf{P}'_{k+3}$ of linear bounded non-positive-implicative
BCK-algebras of order $k + 3$ realizing the maximum positive implicative degree
$((k+3)^2 - 1)/(k+3)^2$, defined by $\mathbf{P}'_3 = \mathbf{3}^{\mathrm{c}}$ and
$\mathbf{P}'_{n+1} = \mathbf{P}'_n \oplus \top$. -/
@[expose]
def MaxPIDLinearAlg : ℕ → Type
  | 0 => ThreeC
  | k + 1 => IsekiExt (MaxPIDLinearAlg k)

instance instBoundedSubtractiveBCKAlgebraMaxPIDLinearAlg :
    (k : ℕ) → BoundedSubtractiveBCKAlgebra (MaxPIDLinearAlg k)
  | 0 => inferInstanceAs (BoundedSubtractiveBCKAlgebra ThreeC)
  | k + 1 =>
    let _ := (instBoundedSubtractiveBCKAlgebraMaxPIDLinearAlg k).toSubtractiveBCKAlgebra
    inferInstanceAs (BoundedSubtractiveBCKAlgebra (IsekiExt (MaxPIDLinearAlg k)))

instance instFintypeMaxPIDLinearAlg : (k : ℕ) → Fintype (MaxPIDLinearAlg k)
  | 0 => inferInstanceAs (Fintype ThreeC)
  | k + 1 =>
    let _ := instFintypeMaxPIDLinearAlg k
    inferInstanceAs (Fintype (IsekiExt (MaxPIDLinearAlg k)))

instance instDecidableEqMaxPIDLinearAlg : (k : ℕ) → DecidableEq (MaxPIDLinearAlg k)
  | 0 => inferInstanceAs (DecidableEq ThreeC)
  | k + 1 =>
    let _ := instDecidableEqMaxPIDLinearAlg k
    inferInstanceAs (DecidableEq (IsekiExt (MaxPIDLinearAlg k)))

/-- The algebra $\mathbf{P}'_{k+3}$ has cardinality $k + 3$. -/
@[simp]
theorem card_maxPIDLinearAlg (k : ℕ) : Fintype.card (MaxPIDLinearAlg k) = k + 3 := by
  induction k with
  | zero => exact BCKChain.card_bckChain 3
  | succ k ih =>
    change Fintype.card (IsekiExt (MaxPIDLinearAlg k)) = k + 1 + 3
    rw [IsekiExt.card_isekiExt, ih]

/-- Every algebra $\mathbf{P}'_{k+3}$ is a linear BCK-algebra. -/
theorem maxPIDLinearAlg_isLinearBCK (k : ℕ) : IsLinearBCK (MaxPIDLinearAlg k) := by
  induction k with
  | zero => exact threeC_isLinearBCK
  | succ k ih => exact IsekiExt.isLinearBCK_of_isLinearBCK ih

/-- The algebra $\mathbf{P}'_{k+3}$ has positive implicative degree
$((k+3)^2 - 1) / (k+3)^2$. -/
theorem pid_maxPIDLinearAlg (k : ℕ) :
    pid (MaxPIDLinearAlg k) = (((k + 3 : ℕ) : ℚ) ^ 2 - 1) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
  induction k with
  | zero => change pid ThreeC = _; rw [pid_threeC]; norm_num
  | succ k ih =>
    have hsq : 1 ≤ (k + 3) ^ 2 := by rw [sq]; nlinarith
    have ih' :
        pid (MaxPIDLinearAlg k) = (((k + 3) ^ 2 - 1 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
      rw [ih, Nat.cast_sub hsq]; push_cast; rfl
    change pid (IsekiExt (MaxPIDLinearAlg k)) = _
    rw [pid_isekiExt (card_maxPIDLinearAlg k) ih', Nat.cast_sub hsq]
    push_cast; ring

/-- Every algebra $\mathbf{P}'_{k+3}$ is not positive implicative. -/
theorem maxPIDLinearAlg_not_isPositiveImplicative (k : ℕ) :
    ¬ IsPositiveImplicative (MaxPIDLinearAlg k) := by
  rw [← pid_eq_one_iff_isPositiveImplicative, pid_maxPIDLinearAlg]
  rw [div_eq_one_iff_eq (by positivity)]
  norm_num

/-- For every $n \ge 3$, there exists a linear non-positive-implicative finite BCK-algebra of
order $n$ realizing the upper bound $(n^2 - 1) / n^2$. -/
theorem exists_linear_pid_eq_max (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ IsLinearBCK A ∧ ¬ IsPositiveImplicative A ∧
        pid A = ((n : ℚ) ^ 2 - 1) / (n : ℚ) ^ 2 := by
  refine ⟨MaxPIDLinearAlg (n - 3), inferInstance, inferInstance, inferInstance,
    by rw [card_maxPIDLinearAlg]; omega, maxPIDLinearAlg_isLinearBCK (n - 3),
    maxPIDLinearAlg_not_isPositiveImplicative (n - 3), ?_⟩
  rw [pid_maxPIDLinearAlg, show n - 3 + 3 = n by omega]

/-! ### Family `EvansQ` ($\mathbf{Q}_n$, Figure 2) and Theorem 5.11 -/

/-- The commutative BCK-algebra $\mathbf{Q}_{m+2}$ from Figure 2, with bottom element `zero`,
unique atom `atom`, and $m$ maximal elements `top i` above `atom`. -/
inductive EvansQ (m : ℕ) : Type
  /-- Bottom element $0$. -/
  | zero : EvansQ m
  /-- Unique atom $a$. -/
  | atom : EvansQ m
  /-- Maximal elements $b_1, \dots, b_m$ above $a$. -/
  | top (i : Fin m) : EvansQ m
  deriving DecidableEq

namespace EvansQ

/-- Equivalence between `EvansQ m` and `Option (Option (Fin m))`. -/
def equivOptionOption (m : ℕ) : EvansQ m ≃ Option (Option (Fin m)) where
  toFun
    | .zero => none
    | .atom => some none
    | .top i => some (some i)
  invFun
    | none => .zero
    | some none => .atom
    | some (some i) => .top i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintype (m : ℕ) : Fintype (EvansQ m) :=
  Fintype.ofEquiv _ (equivOptionOption m).symm

/-- The algebra $\mathbf{Q}_{m+2}$ has cardinality $m + 2$. -/
@[simp]
theorem card_evansQ (m : ℕ) : Fintype.card (EvansQ m) = m + 2 := by
  rw [Fintype.card_congr (equivOptionOption m), Fintype.card_option, Fintype.card_option,
    Fintype.card_fin]

/-- BCK subtraction on $\mathbf{Q}_{m+2}$. -/
def sub {m : ℕ} : EvansQ m → EvansQ m → EvansQ m
  | .zero, _ => .zero
  | x, .zero => x
  | .atom, .atom => .zero
  | .atom, .top _ => .zero
  | .top _, .atom => .atom
  | .top i, .top j => if i = j then .zero else .atom

instance instSubtractiveBCKAlgebra (m : ℕ) : SubtractiveBCKAlgebra (EvansQ m) where
  zero := .zero
  le x y := sub x y = .zero
  bckSub := sub
  bckSub_trans x y z := by
    cases x <;> cases y <;> cases z <;> change sub _ _ = .zero <;>
      simp only [sub] <;> first | rfl | (split_ifs <;> simp_all)
  bckSub_bckSub_self x y := by
    cases x <;> cases y <;> change sub _ _ = .zero <;>
      simp only [sub] <;> first | rfl | (split_ifs <;> simp_all)
  bckSub_self x := by cases x <;> change sub _ _ = .zero <;> simp [sub]
  zero_bckSub x := by cases x <;> rfl
  bckSub_antisymm {x y} hxy hyx := by
    cases x <;> cases y <;> change sub _ _ = .zero at hxy hyx <;> simp only [sub] at hxy hyx
    · rfl
    · cases hyx
    · cases hyx
    · cases hxy
    · rfl
    · cases hyx
    · cases hxy
    · cases hxy
    · split_ifs at hxy with h
      · rw [h]
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

theorem zero_def (m : ℕ) : (0 : EvansQ m) = .zero := by
  rfl

/-- Subtraction of the unique atom from itself in `EvansQ m` is $0$. -/
theorem bckSub_atom_atom (m : ℕ) : bckSub (.atom : EvansQ m) .atom = 0 := by
  rfl

@[simp]
theorem bckSub_atom_top {m : ℕ} (i : Fin m) : bckSub (.atom : EvansQ m) (.top i) = 0 := by
  rfl

@[simp]
theorem bckSub_top_atom {m : ℕ} (i : Fin m) : bckSub (.top i : EvansQ m) .atom = .atom := by
  rfl

@[simp]
theorem bckSub_top_top {m : ℕ} (i j : Fin m) :
    bckSub (.top i : EvansQ m) (.top j) = if i = j then 0 else .atom := by
  rfl

end EvansQ

/-- Every algebra $\mathbf{Q}_{m+2}$ is commutative. -/
theorem evansQ_isCommutative (m : ℕ) : IsCommutative (EvansQ m) := by
  intro x y
  rw [bckMeet_def, bckMeet_def]
  cases x with
  | zero => simp [← EvansQ.zero_def]
  | atom =>
    cases y <;> simp [← EvansQ.zero_def]
  | top i =>
    cases y with
    | zero => simp [← EvansQ.zero_def]
    | atom => simp
    | top j =>
      simp only [EvansQ.bckSub_top_top]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]

/-- The 3-element algebra $\mathbf{Q}_3$ is isomorphic to $\mathbf{3}^{\mathrm{c}}$. -/
def evansQ_one_equiv_threeC : BCKEquiv (EvansQ 1) ThreeC where
  toFun
    | .zero => ⟨⟨0, by decide⟩⟩
    | .atom => ⟨⟨1, by decide⟩⟩
    | .top _ => ⟨⟨2, by decide⟩⟩
  invFun
    | ⟨⟨0, _⟩⟩ => .zero
    | ⟨⟨1, _⟩⟩ => .atom
    | ⟨⟨2, _⟩⟩ => .top ⟨0, by decide⟩
  left_inv x := by
    cases x with
    | zero => rfl
    | atom => rfl
    | top i =>
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi; rfl
  right_inv x := by
    rcases x with ⟨⟨_ | _ | _ | n, h⟩⟩ <;> try rfl
    omega
  map_zero' := rfl
  map_bckSub' x y := by
    cases x with
    | zero => cases y <;> rfl
    | atom => cases y <;> rfl
    | top i =>
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      cases y with
      | zero => rfl
      | atom => rfl
      | top j =>
        have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hj; rfl

/-- The algebra $\mathbf{Q}_{m+2}$ has exactly $4(m + 2) - 4$ positive implicative pairs. -/
theorem card_pidSet_evansQ (m : ℕ) : (pidSet (EvansQ m)).card = 4 * (m + 2) - 4 := by
  let S_z : Finset (EvansQ m × EvansQ m) := Finset.univ.image (fun y : EvansQ m ↦ (.zero, y))
  let S_a : Finset (EvansQ m × EvansQ m) := Finset.univ.image (fun y : EvansQ m ↦ (.atom, y))
  let S_tz : Finset (EvansQ m × EvansQ m) := Finset.univ.image (fun i : Fin m ↦ (.top i, .zero))
  let S_td : Finset (EvansQ m × EvansQ m) := Finset.univ.image (fun i : Fin m ↦ (.top i, .top i))
  have heq : pidSet (EvansQ m) = S_z ∪ S_a ∪ S_tz ∪ S_td := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, mem_pidSet,
      S_z, S_a, S_tz, S_td]
    cases x with
    | zero =>
      simp only [← EvansQ.zero_def, zero_bckSub, true_iff]
      exact Or.inl (Or.inl (Or.inl ⟨y, rfl⟩))
    | atom =>
      cases y with
      | zero =>
        simp only [← EvansQ.zero_def, bckSub_zero, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨.zero, rfl⟩))
      | atom =>
        simp only [EvansQ.bckSub_atom_atom, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨.atom, rfl⟩))
      | top j =>
        simp only [EvansQ.bckSub_atom_top, zero_bckSub, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨.top j, rfl⟩))
    | top i =>
      cases y with
      | zero =>
        simp only [← EvansQ.zero_def, bckSub_zero, true_iff]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      | atom =>
        simp only [EvansQ.bckSub_top_atom, EvansQ.bckSub_atom_atom, EvansQ.zero_def,
          reduceCtorEq, Prod.mk.injEq, false_and, and_false, exists_false, or_self]
      | top j =>
        simp only [EvansQ.bckSub_top_top, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
          exists_false, false_or, EvansQ.top.injEq]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, zero_bckSub, true_iff]
          exact ⟨i, rfl, rfl⟩
        · simp only [hij, ↓reduceIte, EvansQ.bckSub_atom_top, EvansQ.zero_def, reduceCtorEq,
            false_iff, not_exists, not_and]
          exact fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hdisj1 : Disjoint S_z S_a := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_z, S_a] at hp1 hp2
    rcases hp1 with ⟨_, rfl⟩; rcases hp2 with ⟨_, h⟩; cases (Prod.mk.inj h).1
  have hdisj2 : Disjoint (S_z ∪ S_a) S_tz := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      S_z, S_a, S_tz] at hp1 hp2
    rcases hp2 with ⟨_, rfl⟩
    rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases (Prod.mk.inj h).1
  have hdisj3 : Disjoint (S_z ∪ S_a ∪ S_tz) S_td := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      S_z, S_a, S_tz, S_td] at hp1 hp2
    rcases hp2 with ⟨_, rfl⟩
    rcases hp1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).2
  have hcard_z : S_z.card = m + 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ,
      EvansQ.card_evansQ]
  have hcard_a : S_a.card = m + 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ,
      EvansQ.card_evansQ]
  have hcard_tz : S_tz.card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have h1 := (Prod.mk.inj h).1; injection h1), Finset.card_univ, Fintype.card_fin]
  have hcard_td : S_td.card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have h1 := (Prod.mk.inj h).1; injection h1), Finset.card_univ, Fintype.card_fin]
  rw [heq, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, hcard_z, hcard_a, hcard_tz, hcard_td]
  omega

/-- The algebra $\mathbf{Q}_{m+2}$ has positive implicative degree
$(4(m + 2) - 4) / (m + 2)^2$. -/
theorem pid_evansQ (m : ℕ) :
    pid (EvansQ m) = (4 * ((m + 2 : ℕ) : ℚ) - 4) / ((m + 2 : ℕ) : ℚ) ^ 2 := by
  rw [pid_def, card_pidSet_evansQ, EvansQ.card_evansQ, Nat.cast_sub (by omega)]
  push_cast; rfl

/-- For every $n \ge 3$, there exists a finite BCK-algebra of order $n$ realizing the general
lower bound $\mathrm{pid}(A) = (4n - 4) / n^2$. -/
theorem exists_pid_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ pid A = (4 * (n : ℚ) - 4) / (n : ℚ) ^ 2 := by
  refine ⟨EvansQ (n - 2), inferInstance, inferInstance, inferInstance,
    by rw [EvansQ.card_evansQ]; omega, ?_⟩
  rw [pid_evansQ, show n - 2 + 2 = n by omega]

/-! ### Theorem 5.12, Corollary 5.13, and Repaired Corollary 5.14 -/

/-- The finite BCK-chain $\mathbf{C}_n$ ($n \ge 1$) has positive implicative degree
$(n^2 + 3n - 2) / (2n^2)$. -/
theorem pid_bckChain (n : ℕ) [NeZero n] :
    pid (BCKChain n) = ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 2) / (2 * (n : ℚ) ^ 2) := by
  rw [← satDeg_pidEq_eq_pid, satDeg_pidEq_bckChain n]
  by_cases hn1 : n = 1
  · subst hn1; norm_num
  · have hn2 : 2 ≤ n := by have hpos : 0 < n := Nat.pos_of_neZero n; omega
    have hsub1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
    have hsub2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub hn2
    push_cast; rw [hsub1, hsub2]; ring

/-- For every $n \ge 3$, there exists a finite linear BCK-algebra of order $n$ realizing the
linear lower bound $\mathrm{pid}(A) = (n^2 + 3n - 2) / (2n^2)$. -/
theorem exists_linear_pid_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ IsLinearBCK A ∧
        pid A = ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 2) / (2 * (n : ℚ) ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨BCKChain n, inferInstance, inferInstance, inferInstance,
    BCKChain.card_bckChain n, BCKChain.isLinearBCK n, pid_bckChain n⟩

/-- Every finite linear BCK-algebra $A$ satisfies $1 / 2 < \mathrm{pid}(A) \le 1$. -/
theorem pid_linear_bounds (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hlin : IsLinearBCK A) : 1 / 2 < pid A ∧ pid A ≤ 1 := by
  constructor
  · have hge := pid_ge_linear_bound A hlin
    have hn1 : (1 : ℚ) ≤ Fintype.card A := by exact_mod_cast card_pos_of_bck A
    have hden : (0 : ℚ) < 2 * (Fintype.card A : ℚ) ^ 2 := by positivity
    have hlt : (1 : ℚ) / 2 <
        ((Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2) /
          (2 * (Fintype.card A : ℚ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) hden]; nlinarith
    exact lt_of_lt_of_le hlt hge
  · rw [← satDeg_pidEq_eq_pid]
    have : Nonempty A := ⟨0⟩
    exact satDeg_le_one A _

/-- **Repaired Corollary 5.14**: every finite *bounded* commutative BCK-algebra $A$ satisfies either
$\mathrm{pid}(A) = 1$ or $\mathrm{pid}(A) \le 8/9$. -/
theorem pid_eq_one_or_le_eight_ninths_of_bounded_comm (A : Type*)
    [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    pid A = 1 ∨ pid A ≤ 8 / 9 := by
  rw [← satDeg_pidEq_eq_pid]
  have h := sufficient_condition_bounded_comm_bckEq pidEq (m₀ := 3)
    (fun m _ hm hlt ↦ by
      rw [satDeg_pidEq_bckChain_three]
      exact satDeg_pidEq_bckChain_le m hm hlt)
    A hcomm
  rwa [satDeg_pidEq_bckChain_three] at h

/-- **Repaired Corollary 5.14 (`HasFiniteSatGap` form)**: over any indexed family of finite
*bounded* commutative BCK-algebras, the positive implicative equation $(\mathrm{E}_1)$ has finite
satisfiability gap $1 / 9$. -/
theorem hasFiniteSatGap_pid_bounded_comm {ι : Type*}
    (F : ι → Type*) [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] (hcomm : ∀ i, IsCommutative (F i)) :
    HasFiniteSatGap (fun i ↦ pid (F i)) (1 / 9) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  rcases pid_eq_one_or_le_eight_ninths_of_bounded_comm (F i) (hcomm i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- **Counterexample to unbounded literal Corollary 5.14**: $\mathbf{P}_4 = \mathbf{3}^{\mathrm{c}}
\sqcup \mathbf{2}$ is a finite commutative BCK-algebra of order $4$ with
$\mathrm{pid}(\mathbf{P}_4) = 15 / 16 \in (8 / 9, 1)$. -/
theorem pid_unbounded_comm_counterexample :
    Fintype.card (MaxPIDAlg 1) = 4 ∧ IsCommutative (MaxPIDAlg 1) ∧
      pid (MaxPIDAlg 1) = 15 / 16 ∧ (8 : ℚ) / 9 < pid (MaxPIDAlg 1) ∧
      pid (MaxPIDAlg 1) < 1 := by
  have hpid : pid (MaxPIDAlg 1) = 15 / 16 := by rw [pid_maxPIDAlg 1]; norm_num
  exact ⟨card_maxPIDAlg 1, maxPIDAlg_isCommutative 1, hpid,
    by rw [hpid]; norm_num, by rw [hpid]; norm_num⟩

/-- `HasNoFiniteSatGap` formulation for unbounded finite commutative BCK-algebras. -/
theorem hasNoFiniteSatGap_pid_unbounded_comm :
    HasNoFiniteSatGap
      (ι := Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        PLift (IsCommutative A))
      (fun x ↦ @pid x.1 x.2.1 x.2.2.1 x.2.2.2.1) := by
  rw [hasNoFiniteSatGap_iff]
  intro ε hgap
  rw [hasFiniteSatGap_iff] at hgap
  obtain ⟨A, hA, hF, hD, hcomm, hlt, hgt⟩ := pid_unbounded_comm_hasNoFiniteSatGap ε hgap.1
  rcases hgap.2 ⟨A, hA, hF, hD, ⟨hcomm⟩⟩ with heq | hle <;> linarith

end Papers.arxiv_2209_13704
