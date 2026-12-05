module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704v1, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.Constructions
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-!
# Commuting Degree of Finite BCK-Algebras

This module formalizes Section 5.1 (and the first summary bullet of Section 1) of C. Matthew
Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704v1`), using standard Lean axioms
only:

- General bounds, parity, and the pairwise-incomparable nonzero elements property for the
  commuting degree $\mathrm{cd}(A) = |C(A)| / |A|^2$.
- Exact formulas for the commuting degree of binary BCK-unions $A \sqcup B$ (Proposition 5.1) and
  $A \sqcup \mathbf{2}$ (Corollary 5.2).
- Sharpness of the upper bound $(n^2 - 2)/n^2$ for non-commutative BCK-algebras of every order
  $n \ge 3$ via the family $\mathbf{B}_n$ (Theorem 5.3), and the absence of a finite
  satisfiability gap for commutativity (Corollary 5.4).
- Exact formula for the commuting degree of Iséki's extension $A \oplus \top$ (Proposition 5.5)
  and sharpness of the lower bound $(3n - 2)/n^2$ for every order $n \ge 3$ via the linear family
  $\mathbf{M}_n$ (Theorem 5.6).
- Formal statement of Conjecture 5.7 on the commuting degree spectrum.

## Main declarations

- `Papers.arxiv_2209_13704.cd_eq_one_iff_isCommutative`,
  `Papers.arxiv_2209_13704.card_cdSet_ge`, `Papers.arxiv_2209_13704.cd_ge_min_bound`,
  `Papers.arxiv_2209_13704.card_cdSet_le_of_not_isCommutative`,
  `Papers.arxiv_2209_13704.cd_le_max_bound_of_not_isCommutative`,
  `Papers.arxiv_2209_13704.even_card_compl_cdSet`,
  `Papers.arxiv_2209_13704.exists_card_cdSet_eq`: general bounds and parity of $|C(A)|$.
- `Papers.arxiv_2209_13704.bckSub_of_pairwise_incomparable`,
  `Papers.arxiv_2209_13704.isImplicative_of_pairwise_incomparable`: uniqueness and implicativity
  when all nonzero elements are pairwise incomparable.
- `Papers.arxiv_2209_13704.card_cdSet_bckUnion`, `Papers.arxiv_2209_13704.cd_bckUnion`,
  `Papers.arxiv_2209_13704.cd_bckTwo`, `Papers.arxiv_2209_13704.cd_bckUnion_bckTwo`:
  commuting degree of BCK-unions (Proposition 5.1, Corollary 5.2).
- `Papers.arxiv_2209_13704.MaxCDAlg`, `Papers.arxiv_2209_13704.exists_nonComm_cd_eq_max`,
  `Papers.arxiv_2209_13704.cd_hasNoFiniteSatGap`,
  `Papers.arxiv_2209_13704.hasNoFiniteSatGap_cd`: maximal non-commutative commuting degree
  (Theorem 5.3) and absence of finite satisfiability gap (Corollary 5.4).
- `Papers.arxiv_2209_13704.card_cdSet_isekiExt`, `Papers.arxiv_2209_13704.cd_isekiExt`,
  `Papers.arxiv_2209_13704.MinCDAlg`, `Papers.arxiv_2209_13704.exists_cd_eq_min`:
  commuting degree of Iséki extensions (Proposition 5.5) and minimal commuting degree
  (Theorem 5.6).
- `Papers.arxiv_2209_13704.CommutingDegreeSpectrumConjecture`: spectrum conjecture
  (Conjecture 5.7).

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:126, 390-394, 506`: `cd_eq_one_iff_isCommutative`, `card_cdSet_ge`,
  `cd_ge_min_bound`, `card_cdSet_le_of_not_isCommutative`, `cd_le_max_bound_of_not_isCommutative`,
  `even_card_compl_cdSet`, `exists_card_cdSet_eq`, `exists_cd_eq_spectrum_form`.
- `Sat_deg_for_BCK_algs.tex:400, 519, 706`: `bckSub_of_pairwise_incomparable`,
  `isImplicative_of_pairwise_incomparable`, `cd_eq_one_of_pairwise_incomparable`,
  `pid_eq_one_of_pairwise_incomparable`, `idDeg_eq_one_of_pairwise_incomparable`.
- `Sat_deg_for_BCK_algs.tex:402-413` (Proposition 5.1):
  `card_cdSet_bckUnion`, `cd_bckUnion`.
- `Sat_deg_for_BCK_algs.tex:415-422` (Corollary 5.2): `cd_bckTwo`,
  `cd_bckUnion_bckTwo`.
- `Sat_deg_for_BCK_algs.tex:424-438` (Theorem 5.3): `card_cdSet_threeP`,
  `cd_threeP`, `MaxCDAlg`, `card_maxCDAlg`, `maxCDAlg_not_isCommutative`, `cd_maxCDAlg`,
  `exists_nonComm_cd_eq_max`.
- `Sat_deg_for_BCK_algs.tex:467-469` (Corollary 5.4): `cd_hasNoFiniteSatGap`,
  `hasNoFiniteSatGap_cd`.
- `Sat_deg_for_BCK_algs.tex:473-484` (Proposition 5.5):
  `card_cdSet_isekiExt`, `cd_isekiExt`.
- `Sat_deg_for_BCK_algs.tex:486-500` (Theorem 5.6): `MinCDAlg`, `card_minCDAlg`,
  `minCDAlg_isLinearBCK`, `minCDAlg_not_isCommutative`, `cd_minCDAlg`, `exists_cd_eq_min`.
- `Sat_deg_for_BCK_algs.tex:506-510` (Conjecture 5.7): `CommutingDegreeSpectrumConjecture`,
  `commutingDegreeSpectrumConjecture_iff`.
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### General Bounds, Parity, and Pairwise-Incomparable Elements -/

private theorem card_pos_of_bck (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] :
    0 < Fintype.card A :=
  Fintype.card_pos_iff.mpr ⟨0⟩

private theorem card_sq_ne_zero_rat (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] :
    ((Fintype.card A : ℚ) ^ 2) ≠ 0 := by
  have hpos : (0 : ℚ) < Fintype.card A := by exact_mod_cast card_pos_of_bck A
  positivity

private theorem pair_set_deg_eq_one_iff {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    (S : Finset (A × A)) (P : A → A → Prop) (hS : ∀ p : A × A, p ∈ S ↔ P p.1 p.2) :
    (S.card : ℚ) / ((Fintype.card A : ℚ) ^ 2) = 1 ↔ ∀ x y : A, P x y := by
  have hne : ((Fintype.card A : ℚ) ^ 2) ≠ 0 := card_sq_ne_zero_rat A
  rw [div_eq_one_iff_eq hne]
  have hcard : (Fintype.card (A × A) : ℚ) = (Fintype.card A : ℚ) ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    ring
  rw [← hcard, Nat.cast_inj]
  have huniv : S.card = Fintype.card (A × A) ↔ S = Finset.univ :=
    ⟨Finset.eq_univ_of_card S, fun h ↦ by rw [h, Finset.card_univ]⟩
  rw [huniv, Finset.eq_univ_iff_forall]
  simp only [hS, Prod.forall]

/-- The commuting degree of a finite BCK-algebra equals $1$ if and only if the algebra is
commutative. -/
theorem cd_eq_one_iff_isCommutative (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : cd A = 1 ↔ IsCommutative A := by
  rw [cd_def, isCommutative_iff]
  exact pair_set_deg_eq_one_iff (cdSet A) (fun x y ↦ bckMeet x y = bckMeet y x) mem_cdSet

/-- In any finite BCK-algebra $A$, every pair of the form $(0, x)$, $(x, 0)$, or $(x, x)$
commutes, so $|C(A)| \ge 3|A| - 2$. -/
theorem card_cdSet_ge (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    3 * Fintype.card A - 2 ≤ (cdSet A).card := by
  let S₁ : Finset (A × A) := Finset.univ.image (fun x : A ↦ ((0 : A), x))
  let nz : Finset A := Finset.univ.erase (0 : A)
  let S₂ : Finset (A × A) := nz.image (fun x : A ↦ (x, (0 : A)))
  let S₃ : Finset (A × A) := nz.image (fun x : A ↦ (x, x))
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ cdSet A := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, S₁, S₂, S₃, nz] at hp
    rw [mem_cdSet]
    rcases hp with (⟨x, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩ <;> simp
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_univ, true_and, and_true, Finset.mem_erase, S₁, S₂,
      nz] at hp1 hp2
    rcases hp1 with ⟨x, rfl⟩
    rcases hp2 with ⟨y, hy0, hy⟩
    exact hy0 (Prod.mk.inj hy).1
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, S₁, S₂, S₃, nz] at hp12 hp3
    rcases hp3 with ⟨z, hz0, rfl⟩
    rcases hp12 with ⟨x, hx⟩ | ⟨y, _, hy⟩
    · exact hz0 (Prod.mk.inj hx).1.symm
    · exact hz0 (Prod.mk.inj hy).2.symm
  have hcard1 : S₁.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2), Finset.card_univ]
  have hnz : nz.card = Fintype.card A - 1 := by
    simp [nz]
  have hcard2 : S₂.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), hnz]
  have hcard3 : S₃.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), hnz]
  have hle : (S₁ ∪ S₂ ∪ S₃).card ≤ (cdSet A).card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
    hcard1, hcard2, hcard3] at hle
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  omega

/-- Every finite BCK-algebra $A$ of order $n$ satisfies $\mathrm{cd}(A) \ge (3n - 2) / n^2$. -/
theorem cd_ge_min_bound (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (3 * (Fintype.card A : ℚ) - 2) / (Fintype.card A : ℚ) ^ 2 ≤ cd A := by
  rw [cd_def]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  have hcard : (3 * Fintype.card A - 2 : ℕ) ≤ (cdSet A).card := card_cdSet_ge A
  have hcast : ((3 * Fintype.card A - 2 : ℕ) : ℚ) = 3 * (Fintype.card A : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- If a finite BCK-algebra $A$ is non-commutative, then $|C(A)| \le |A|^2 - 2$. -/
theorem card_cdSet_le_of_not_isCommutative (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hnc : ¬ IsCommutative A) :
    (cdSet A).card ≤ Fintype.card A ^ 2 - 2 := by
  rw [isCommutative_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨x, y, hxy⟩
  have hne : x ≠ y := by
    rintro rfl
    exact hxy rfl
  have hpne : (x, y) ≠ (y, x) := fun h ↦ hne (Prod.mk.inj h).1
  have hsub : cdSet A ⊆ (Finset.univ.erase (x, y)).erase (y, x) := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_univ p⟩
    · rintro rfl
      rw [mem_cdSet] at hp
      exact hxy hp.symm
    · rintro rfl
      rw [mem_cdSet] at hp
      exact hxy hp
  have hle : (cdSet A).card ≤ ((Finset.univ.erase (x, y)).erase (y, x)).card :=
    Finset.card_le_card hsub
  have hmem : (y, x) ∈ (Finset.univ : Finset (A × A)).erase (x, y) :=
    Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod, ← sq] at hle
  omega

/-- Every non-commutative finite BCK-algebra $A$ of order $n$ satisfies
$\mathrm{cd}(A) \le (n^2 - 2) / n^2$. -/
theorem cd_le_max_bound_of_not_isCommutative (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hnc : ¬ IsCommutative A) :
    cd A ≤ ((Fintype.card A : ℚ) ^ 2 - 2) / (Fintype.card A : ℚ) ^ 2 := by
  rw [cd_def]
  have hcard : (cdSet A).card ≤ Fintype.card A ^ 2 - 2 :=
    card_cdSet_le_of_not_isCommutative A hnc
  have hge2 : 2 ≤ Fintype.card A := by
    rw [isCommutative_iff] at hnc
    push Not at hnc
    rcases hnc with ⟨x, y, hxy⟩
    have hne : x ≠ y := by
      rintro rfl
      exact hxy rfl
    have hnt : Nontrivial A := ⟨⟨x, y, hne⟩⟩
    exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
  have hsq : 2 ≤ Fintype.card A ^ 2 := by
    rw [sq]
    nlinarith
  have hcast : ((Fintype.card A ^ 2 - 2 : ℕ) : ℚ) = (Fintype.card A : ℚ) ^ 2 - 2 := by
    rw [Nat.cast_sub hsq]
    push_cast
    ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem even_card_of_fixedPointFree_involution {α : Type*} :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∀ f : α → α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) →
        (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard f hmem hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let s' : Finset α := (s.erase a).erase (f a)
      have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a ha, hmem a ha⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card = (s.erase a).card - 1 := Finset.card_erase_of_mem hfa_mem
        have h2 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
        have hge2 : 2 ≤ s.card := by
          have hsub : ({a, f a} : Finset α) ⊆ s := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha
            · exact hmem a ha
          have h2card : ({a, f a} : Finset α).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp [(hne a ha).symm]
          calc 2 = ({a, f a} : Finset α).card := h2card.symm
            _ ≤ s.card := Finset.card_le_card hsub
        omega
      have hlt : s'.card < n := by omega
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        simp only [Finset.mem_erase, s'] at hx ⊢
        rcases hx with ⟨hxfa, hxa, hxs⟩
        refine ⟨?_, ?_, hmem x hxs⟩
        · intro hfx
          apply hxa
          have := congrArg f hfx
          rw [hinv x hxs, hinv a ha] at this
          exact this
        · intro hfx
          apply hxfa
          have := congrArg f hfx
          rw [hinv x hxs] at this
          exact this
      have hinv' : ∀ x ∈ s', f (f x) = x := by
        intro x hx
        exact hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hne' : ∀ x ∈ s', f x ≠ x := by
        intro x hx
        exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have heven' : Even s'.card := ih s'.card hlt s' rfl f hmem' hinv' hne'
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- The number of non-commuting pairs $|A|^2 - |C(A)|$ in any finite BCK-algebra $A$ is even,
because $(x, y) \mapsto (y, x)$ is a fixed-point-free involution on the complement of $C(A)$. -/
theorem even_card_compl_cdSet (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Even (Fintype.card A ^ 2 - (cdSet A).card) := by
  let T : Finset (A × A) := Finset.univ \ cdSet A
  have hTcard : T.card = Fintype.card A ^ 2 - (cdSet A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, ← sq]
  rw [← hTcard]
  refine even_card_of_fixedPointFree_involution T.card T rfl Prod.swap ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_cdSet, T] at hp ⊢
    exact Ne.symm hp
  · intro p _
    exact Prod.swap_swap p
  · intro p hp hswap
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_cdSet, T] at hp
    have h12 : p.1 = p.2 := (Prod.mk.inj hswap).2
    exact hp (by rw [h12])

/-- For any finite BCK-algebra $A$ of order $n$, there exists $j \in \mathbb{N}$ such that
$|C(A)| = 3n - 2 + 2j$, so the commuting degree lies in
$\{(3n - 2)/n^2, 3n/n^2, \dots, (n^2 - 2)/n^2, 1\}$. -/
theorem exists_card_cdSet_eq (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    ∃ j : ℕ, (cdSet A).card = 3 * Fintype.card A - 2 + 2 * j := by
  have hge : 3 * Fintype.card A - 2 ≤ (cdSet A).card := card_cdSet_ge A
  have hle : (cdSet A).card ≤ Fintype.card A ^ 2 := by
    have h : (cdSet A).card ≤ (Finset.univ : Finset (A × A)).card := Finset.card_le_univ _
    rwa [Finset.card_univ, Fintype.card_prod, ← sq] at h
  rcases even_card_compl_cdSet A with ⟨m, hm⟩
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck A
  rcases Nat.even_or_odd (Fintype.card A) with ⟨q, hq⟩ | ⟨q, hq⟩
  · let r : ℕ := q * q
    have hsq : Fintype.card A ^ 2 = 4 * r := by
      rw [hq]
      dsimp [r]
      ring
    have hqr : 3 * q ≤ 2 * r + 1 := by
      dsimp [r]
      rcases q with _ | _ | q' <;> nlinarith
    refine ⟨2 * r + 1 - 3 * q - m, ?_⟩
    omega
  · let r : ℕ := q * q
    have hsq : Fintype.card A ^ 2 = 4 * r + 4 * q + 1 := by
      rw [hq]
      dsimp [r]
      ring
    have hqr : q ≤ 2 * r := by
      dsimp [r]
      nlinarith
    refine ⟨2 * r - q - m, ?_⟩
    omega

/-- The commuting degree of any finite BCK-algebra $A$ of order $n$ takes the form
$(3n - 2 + 2j) / n^2$ for some $j \in \mathbb{N}$ with $3n - 2 + 2j \le n^2$. -/
theorem exists_cd_eq_spectrum_form (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    ∃ j : ℕ, 3 * Fintype.card A - 2 + 2 * j ≤ Fintype.card A ^ 2 ∧
      cd A = ((3 * Fintype.card A - 2 + 2 * j : ℕ) : ℚ) / (Fintype.card A : ℚ) ^ 2 := by
  obtain ⟨j, hj⟩ := exists_card_cdSet_eq A
  refine ⟨j, ?_, ?_⟩
  · have hle : (cdSet A).card ≤ Fintype.card A ^ 2 := by
      have h : (cdSet A).card ≤ (Finset.univ : Finset (A × A)).card := Finset.card_le_univ _
      rwa [Finset.card_univ, Fintype.card_prod, ← sq] at h
    omega
  · rw [cd_def, hj]

/-- If all distinct nonzero elements of a BCK-algebra $A$ are pairwise incomparable, then for
every $x \in A$ and $y \neq 0$, the BCK-subtraction is uniquely determined by
$x \cdot y = 0$ if $x = y$ and $x \cdot y = x$ otherwise. -/
theorem bckSub_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A] [DecidableEq A]
    (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) {x y : A} (hy : y ≠ 0) :
    bckSub x y = if x = y then 0 else x := by
  split_ifs with hxy
  · rw [hxy, bckSub_self]
  · by_cases hx : x = 0
    · rw [hx, zero_bckSub]
    · have hsub_ne : bckSub x y ≠ 0 := by
        intro h0
        exact hxy (hinc x y hx hy ((le_iff_bckSub_eq_zero x y).mpr h0))
      exact hinc (bckSub x y) x hsub_ne hx (bckSub_le_self x y)

/-- If all distinct nonzero elements of a BCK-algebra $A$ are pairwise incomparable, then $A$ is
implicative (and hence both commutative and positive implicative). -/
theorem isImplicative_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A]
    (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : IsImplicative A := by
  classical
  rw [isImplicative_iff]
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_bckSub]
  · by_cases hyx : y = x
    · rw [hyx, bckSub_self, bckSub_zero]
    · rw [bckSub_of_pairwise_incomparable hinc hx,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hyx h))]
      by_cases hy : y = 0
      · rw [hy, bckSub_zero]
      · rw [bckSub_of_pairwise_incomparable hinc hy,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hyx h.symm))]

/-- If all distinct nonzero elements of a BCK-algebra $A$ are pairwise incomparable, then $A$ is
commutative. -/
theorem isCommutative_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A]
    (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : IsCommutative A :=
  ((isImplicative_iff_isCommutative_and_isPositiveImplicative A).mp
    (isImplicative_of_pairwise_incomparable hinc)).1

/-- If all distinct nonzero elements of a BCK-algebra $A$ are pairwise incomparable, then $A$ is
positive implicative. -/
theorem isPositiveImplicative_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A]
    (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : IsPositiveImplicative A :=
  ((isImplicative_iff_isCommutative_and_isPositiveImplicative A).mp
    (isImplicative_of_pairwise_incomparable hinc)).2

/-- If all distinct nonzero elements of a finite BCK-algebra $A$ are pairwise incomparable, then
$\mathrm{cd}(A) = 1$. -/
theorem cd_eq_one_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : cd A = 1 :=
  (cd_eq_one_iff_isCommutative A).mpr (isCommutative_of_pairwise_incomparable hinc)

/-- If all distinct nonzero elements of a finite BCK-algebra $A$ are pairwise incomparable, then
$\mathrm{pid}(A) = 1$. -/
theorem pid_eq_one_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : pid A = 1 := by
  rw [pid_def]
  exact (pair_set_deg_eq_one_iff (pidSet A)
    (fun x y ↦ bckSub (bckSub x y) y = bckSub x y) mem_pidSet).mpr
    ((isPositiveImplicative_iff A).mp (isPositiveImplicative_of_pairwise_incomparable hinc))

/-- If all distinct nonzero elements of a finite BCK-algebra $A$ are pairwise incomparable, then
$\mathrm{id}(A) = 1$. -/
theorem idDeg_eq_one_of_pairwise_incomparable {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hinc : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : idDeg A = 1 := by
  rw [idDeg_def]
  exact (pair_set_deg_eq_one_iff (idSet A)
    (fun x y ↦ bckSub x (bckSub y x) = x) mem_idSet).mpr
    ((isImplicative_iff A).mp (isImplicative_of_pairwise_incomparable hinc))

/-! ### Commuting Degree of Binary BCK-Unions -/

private theorem card_ne_zero_subtype (A : Type*) [Zero A] [Fintype A] [DecidableEq A] :
    Fintype.card {x : A // x ≠ 0} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl]
  have h0 : Fintype.card {x : A // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  rw [h0]

/-- The number of commuting pairs in the binary BCK-union $A \sqcup B$ equals
$|C(A)| + |C(B)| + 2(|A| - 1)(|B| - 1) - 1$. -/
theorem card_cdSet_bckUnion (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (cdSet (BCKUnion A B)).card =
      (cdSet A).card + (cdSet B).card + 2 * (Fintype.card A - 1) * (Fintype.card B - 1) - 1 := by
  let fL : A × A → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedLeft p.1, BCKUnion.embedLeft p.2)
  let fR : B × B → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedRight p.1, BCKUnion.embedRight p.2)
  let fLR : {x : A // x ≠ 0} × {y : B // y ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inl p.1, BCKUnion.inr p.2)
  let fRL : {y : B // y ≠ 0} × {x : A // x ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inr p.1, BCKUnion.inl p.2)
  let S_A : Finset (BCKUnion A B × BCKUnion A B) := (cdSet A).image fL
  let S_B : Finset (BCKUnion A B × BCKUnion A B) := ((cdSet B).erase (0, 0)).image fR
  let S_LR : Finset (BCKUnion A B × BCKUnion A B) := Finset.univ.image fLR
  let S_RL : Finset (BCKUnion A B × BCKUnion A B) := Finset.univ.image fRL
  have hfL_inj : Function.Injective fL := fun p q h ↦
    Prod.ext (BCKUnion.embedLeft_injective (Prod.mk.inj h).1)
      (BCKUnion.embedLeft_injective (Prod.mk.inj h).2)
  have hfR_inj : Function.Injective fR := fun p q h ↦
    Prod.ext (BCKUnion.embedRight_injective (Prod.mk.inj h).1)
      (BCKUnion.embedRight_injective (Prod.mk.inj h).2)
  have hfLR_inj : Function.Injective fLR := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    injection h1 with ha
    injection h2 with hb
    exact Prod.ext ha hb
  have hfRL_inj : Function.Injective fRL := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    injection h1 with hb
    injection h2 with ha
    exact Prod.ext hb ha
  have hembedLeft_ne_inr : ∀ (x : A) (b : {y : B // y ≠ 0}),
      BCKUnion.embedLeft (B := B) x ≠ BCKUnion.inr b := by
    intro x b
    by_cases hx : x = 0 <;> simp [hx, ← BCKUnion.zero_def]
  have hembedRight_ne_inl : ∀ (y : B) (a : {x : A // x ≠ 0}),
      BCKUnion.embedRight (A := A) y ≠ BCKUnion.inl a := by
    intro y a
    by_cases hy : y = 0 <;> simp [hy, ← BCKUnion.zero_def]
  have heq : cdSet (BCKUnion A B) = S_A ∪ S_B ∪ S_LR ∪ S_RL := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and,
      mem_cdSet, S_A, S_B, S_LR, S_RL, fL, fR, fLR, fRL]
    cases x with
    | zero =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, bckMeet_zero, true_iff]
        left; left; left
        exact ⟨(0, 0), by simp, by simp⟩
      | inl a =>
        simp only [BCKUnion.zero_def, zero_bckMeet, bckMeet_zero, true_iff]
        left; left; left
        exact ⟨(0, a.1), by simp, by simp [a.2]⟩
      | inr b =>
        simp only [BCKUnion.zero_def, zero_bckMeet, bckMeet_zero, true_iff]
        left; left; right
        refine ⟨(0, b.1), ⟨?_, by simp⟩, by simp [b.2]⟩
        intro h
        exact b.2 (Prod.mk.inj h).2
    | inl a =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, zero_bckMeet, bckMeet_zero, true_iff]
        left; left; left
        exact ⟨(a.1, 0), by simp, by simp [a.2]⟩
      | inl a' =>
        rw [BCKUnion.bckMeet_inl_inl, BCKUnion.bckMeet_inl_inl,
          BCKUnion.embedLeft_injective.eq_iff]
        constructor
        · intro h
          left; left; left
          exact ⟨(a.1, a'.1), h, by simp [a.2, a'.2]⟩
        · rintro (((⟨⟨u, v⟩, huv, hEq⟩ | ⟨⟨u, v⟩, _, hEq⟩) | ⟨⟨u, v⟩, hEq⟩) | ⟨⟨u, v⟩, hEq⟩)
          · have h1 := (Prod.mk.inj hEq).1
            have h2 := (Prod.mk.inj hEq).2
            rw [← BCKUnion.embedLeft_ne_zero a.2] at h1
            rw [← BCKUnion.embedLeft_ne_zero a'.2] at h2
            rw [← BCKUnion.embedLeft_injective h1, ← BCKUnion.embedLeft_injective h2]
            exact huv
          · exact False.elim (hembedRight_ne_inl u a (Prod.mk.inj hEq).1)
          · cases (Prod.mk.inj hEq).2
          · cases (Prod.mk.inj hEq).1
      | inr b =>
        simp only [BCKUnion.bckMeet_inl_inr, BCKUnion.bckMeet_inr_inl, true_iff]
        left; right
        exact ⟨(a, b), rfl⟩
    | inr b =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, zero_bckMeet, bckMeet_zero, true_iff]
        left; left; right
        refine ⟨(b.1, 0), ⟨?_, by simp⟩, by simp [b.2]⟩
        intro h
        exact b.2 (Prod.mk.inj h).1
      | inl a =>
        simp only [BCKUnion.bckMeet_inr_inl, BCKUnion.bckMeet_inl_inr, true_iff]
        right
        exact ⟨(b, a), rfl⟩
      | inr b' =>
        rw [BCKUnion.bckMeet_inr_inr, BCKUnion.bckMeet_inr_inr,
          BCKUnion.embedRight_injective.eq_iff]
        constructor
        · intro h
          left; left; right
          refine ⟨(b.1, b'.1), ⟨?_, h⟩, by simp [b.2, b'.2]⟩
          intro h0
          exact b.2 (Prod.mk.inj h0).1
        · rintro (((⟨⟨u, v⟩, _, hEq⟩ | ⟨⟨u, v⟩, ⟨_, huv⟩, hEq⟩) | ⟨⟨u, v⟩, hEq⟩) | ⟨⟨u, v⟩, hEq⟩)
          · exact False.elim (hembedLeft_ne_inr u b (Prod.mk.inj hEq).1)
          · have h1 := (Prod.mk.inj hEq).1
            have h2 := (Prod.mk.inj hEq).2
            rw [← BCKUnion.embedRight_ne_zero b.2] at h1
            rw [← BCKUnion.embedRight_ne_zero b'.2] at h2
            rw [← BCKUnion.embedRight_injective h1, ← BCKUnion.embedRight_injective h2]
            exact huv
          · cases (Prod.mk.inj hEq).1
          · cases (Prod.mk.inj hEq).2
  have hdisj_AB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [Finset.mem_image, Finset.mem_erase, S_A, S_B, fL, fR] at hpA hpB
    rcases hpA with ⟨⟨a1, a2⟩, _, rfl⟩
    rcases hpB with ⟨⟨b1, b2⟩, ⟨hbne, _⟩, hEq⟩
    have h1 := (Prod.mk.inj hEq).1
    have h2 := (Prod.mk.inj hEq).2
    by_cases hb1 : b1 = 0
    · by_cases hb2 : b2 = 0
      · exact hbne (Prod.ext hb1 hb2)
      · rw [BCKUnion.embedRight_ne_zero hb2] at h2
        exact hembedLeft_ne_inr a2 ⟨b2, hb2⟩ h2.symm
    · rw [BCKUnion.embedRight_ne_zero hb1] at h1
      exact hembedLeft_ne_inr a1 ⟨b1, hb1⟩ h1.symm
  have hdisj_AB_LR : Disjoint (S_A ∪ S_B) S_LR := by
    rw [Finset.disjoint_left]
    intro p hpAB hpLR
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S_A, S_B, S_LR,
      fL, fR, fLR] at hpAB hpLR
    rcases hpLR with ⟨⟨a, b⟩, rfl⟩
    rcases hpAB with ⟨⟨a1, a2⟩, _, hEq⟩ | ⟨⟨b1, b2⟩, _, hEq⟩
    · exact hembedLeft_ne_inr a2 b (Prod.mk.inj hEq).2
    · exact hembedRight_ne_inl b1 a (Prod.mk.inj hEq).1
  have hdisj_ABLR_RL : Disjoint (S_A ∪ S_B ∪ S_LR) S_RL := by
    rw [Finset.disjoint_left]
    intro p hp hpRL
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S_A, S_B, S_LR,
      S_RL, fL, fR, fLR, fRL] at hp hpRL
    rcases hpRL with ⟨⟨b, a⟩, rfl⟩
    rcases hp with (⟨⟨a1, a2⟩, _, hEq⟩ | ⟨⟨b1, b2⟩, _, hEq⟩) | ⟨⟨a', b'⟩, hEq⟩
    · exact hembedLeft_ne_inr a1 b (Prod.mk.inj hEq).1
    · exact hembedRight_ne_inl b2 a (Prod.mk.inj hEq).2
    · cases (Prod.mk.inj hEq).1
  have h00B : ((0 : B), (0 : B)) ∈ cdSet B := by simp
  have hcardA : S_A.card = (cdSet A).card := Finset.card_image_of_injective _ hfL_inj
  have hcardB : S_B.card = (cdSet B).card - 1 := by
    rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_erase_of_mem h00B]
  have hcardLR : S_LR.card = (Fintype.card A - 1) * (Fintype.card B - 1) := by
    rw [Finset.card_image_of_injective _ hfLR_inj, Finset.card_univ, Fintype.card_prod,
      card_ne_zero_subtype A, card_ne_zero_subtype B]
  have hcardRL : S_RL.card = (Fintype.card B - 1) * (Fintype.card A - 1) := by
    rw [Finset.card_image_of_injective _ hfRL_inj, Finset.card_univ, Fintype.card_prod,
      card_ne_zero_subtype B, card_ne_zero_subtype A]
  have hBpos : 1 ≤ (cdSet B).card := Finset.card_pos.mpr ⟨(0, 0), h00B⟩
  rw [heq, Finset.card_union_of_disjoint hdisj_ABLR_RL,
    Finset.card_union_of_disjoint hdisj_AB_LR, Finset.card_union_of_disjoint hdisj_AB,
    hcardA, hcardB, hcardLR, hcardRL, mul_comm (Fintype.card B - 1), mul_assoc 2]
  omega

/-- Commuting degree of a binary BCK-union $A \sqcup B$: if $|A| = n$, $|B| = m$,
$\mathrm{cd}(A) = k / n^2$, and $\mathrm{cd}(B) = \ell / m^2$, then
$\mathrm{cd}(A \sqcup B) = (k + \ell + 2(n - 1)(m - 1) - 1) / (n + m - 1)^2$. -/
theorem cd_bckUnion {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {n m k l : ℕ}
    (hn : Fintype.card A = n) (hm : Fintype.card B = m)
    (hA : cd A = (k : ℚ) / (n : ℚ) ^ 2) (hB : cd B = (l : ℚ) / (m : ℚ) ^ 2) :
    cd (BCKUnion A B) =
      ((k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1) / ((n : ℚ) + m - 1) ^ 2 := by
  have hn1 : 1 ≤ n := hn ▸ card_pos_of_bck A
  have hm1 : 1 ≤ m := hm ▸ card_pos_of_bck B
  have hn0 : ((n : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn1
    positivity
  have hm0 : ((m : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < m := by exact_mod_cast hm1
    positivity
  have hk : (cdSet A).card = k := by
    rw [cd_def, hn] at hA
    have hq : ((cdSet A).card : ℚ) = (k : ℚ) := (div_left_inj₀ hn0).mp hA
    exact_mod_cast hq
  have hl : (cdSet B).card = l := by
    rw [cd_def, hm] at hB
    have hq : ((cdSet B).card : ℚ) = (l : ℚ) := (div_left_inj₀ hm0).mp hB
    exact_mod_cast hq
  have hl1 : 1 ≤ l := by
    rw [← hl]
    exact Finset.card_pos.mpr ⟨(0, 0), by simp⟩
  rw [cd_def, card_cdSet_bckUnion, BCKUnion.card_bckUnion, hn, hm, hk, hl]
  have hnum : ((k + l + 2 * (n - 1) * (m - 1) - 1 : ℕ) : ℚ) =
      (k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast [Nat.cast_sub hn1, Nat.cast_sub hm1]
    ring
  have hden : ((n + m - 1 : ℕ) : ℚ) = (n : ℚ) + m - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hnum, hden]

/-- The 2-element BCK-algebra $\mathbf{2}$ has commuting degree $1$. -/
theorem cd_bckTwo : cd BCKTwo = 1 :=
  (cd_eq_one_iff_isCommutative BCKTwo).mpr bckTwo_isCommutative

/-- The 2-element BCK-algebra $\mathbf{2}$ has $4$ commuting pairs. -/
theorem card_cdSet_bckTwo : (cdSet BCKTwo).card = 4 := by
  have h := cd_bckTwo
  rw [cd_def, BCKChain.card_bckChain] at h
  have hq : ((cdSet BCKTwo).card : ℚ) = 4 := by linarith
  exact_mod_cast hq

/-- Commuting degree of $A \sqcup \mathbf{2}$: if $|A| = n$ and $\mathrm{cd}(A) = k / n^2$, then
$\mathrm{cd}(A \sqcup \mathbf{2}) = (k + 2n + 1) / (n + 1)^2$. -/
theorem cd_bckUnion_bckTwo {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n k : ℕ} (hn : Fintype.card A = n) (hA : cd A = (k : ℚ) / (n : ℚ) ^ 2) :
    cd (BCKUnion A BCKTwo) = ((k : ℚ) + 2 * n + 1) / ((n : ℚ) + 1) ^ 2 := by
  have h2 : cd BCKTwo = ((4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) ^ 2 := by
    rw [cd_bckTwo]
    norm_num
  rw [cd_bckUnion hn (BCKChain.card_bckChain 2) hA h2]
  push_cast
  ring

/-! ### Maximal Non-Commutative Commuting Degree and Absence of Finite Satisfiability Gap -/

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ has $7$ commuting pairs. -/
theorem card_cdSet_threeP : (cdSet ThreeP).card = 7 := by
  have hge := card_cdSet_ge ThreeP
  have hle := card_cdSet_le_of_not_isCommutative ThreeP ThreeP.not_isCommutative
  rw [ThreeP.card_threeP] at hge hle
  omega

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ has commuting degree $7 / 9$. -/
theorem cd_threeP : cd ThreeP = 7 / 9 := by
  rw [cd_def, card_cdSet_threeP, ThreeP.card_threeP]
  norm_num

/-- Recursive carrier and finite BCK-algebra structure for the family $\mathbf{B}_{k+3}$. -/
@[expose]
def maxCDAlgRec :
    ℕ → Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A), DecidableEq A
  | 0 => ⟨ThreeP, inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    let _ : SubtractiveBCKAlgebra (maxCDAlgRec k).1 := (maxCDAlgRec k).2.1
    let _ : Fintype (maxCDAlgRec k).1 := (maxCDAlgRec k).2.2.1
    let _ : DecidableEq (maxCDAlgRec k).1 := (maxCDAlgRec k).2.2.2
    ⟨BCKUnion (maxCDAlgRec k).1 BCKTwo, inferInstance, inferInstance, inferInstance⟩

/-- The recursive family $\mathbf{B}_{k+3}$ of non-commutative BCK-algebras of order $k + 3$
realizing the maximum non-commutative commuting degree $((k+3)^2 - 2)/(k+3)^2$, defined by
$\mathbf{B}_3 = \mathbf{3}^{\mathrm{p}}$ and
$\mathbf{B}_{n+1} = \mathbf{B}_n \sqcup \mathbf{2}$. -/
@[expose]
def MaxCDAlg (k : ℕ) : Type :=
  (maxCDAlgRec k).1

instance instSubtractiveBCKAlgebraMaxCDAlg (k : ℕ) : SubtractiveBCKAlgebra (MaxCDAlg k) :=
  (maxCDAlgRec k).2.1

instance instFintypeMaxCDAlg (k : ℕ) : Fintype (MaxCDAlg k) :=
  (maxCDAlgRec k).2.2.1

instance instDecidableEqMaxCDAlg (k : ℕ) : DecidableEq (MaxCDAlg k) :=
  (maxCDAlgRec k).2.2.2

/-- The algebra $\mathbf{B}_{k+3}$ has cardinality $k + 3$. -/
@[simp]
theorem card_maxCDAlg (k : ℕ) : Fintype.card (MaxCDAlg k) = k + 3 := by
  induction k with
  | zero => exact ThreeP.card_threeP
  | succ k ih =>
    change Fintype.card (BCKUnion (MaxCDAlg k) BCKTwo) = k + 1 + 3
    rw [BCKUnion.card_bckUnion, ih, BCKChain.card_bckChain]
    omega

/-- The algebra $\mathbf{B}_{k+3}$ has commuting degree $((k+3)^2 - 2) / (k+3)^2$. -/
theorem cd_maxCDAlg (k : ℕ) :
    cd (MaxCDAlg k) = (((k + 3 : ℕ) : ℚ) ^ 2 - 2) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
  induction k with
  | zero =>
    change cd ThreeP = _
    rw [cd_threeP]
    norm_num
  | succ k ih =>
    have hsq : 2 ≤ (k + 3) ^ 2 := by
      rw [sq]
      nlinarith
    have ih' : cd (MaxCDAlg k) = (((k + 3) ^ 2 - 2 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
      rw [ih, Nat.cast_sub hsq]
      push_cast
      rfl
    change cd (BCKUnion (MaxCDAlg k) BCKTwo) = _
    rw [cd_bckUnion_bckTwo (card_maxCDAlg k) ih', Nat.cast_sub hsq]
    push_cast
    ring

/-- Every algebra $\mathbf{B}_{k+3}$ is non-commutative. -/
theorem maxCDAlg_not_isCommutative (k : ℕ) : ¬ IsCommutative (MaxCDAlg k) := by
  rw [← cd_eq_one_iff_isCommutative, cd_maxCDAlg]
  have hne : (((k + 3 : ℕ) : ℚ) ^ 2) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hne]
  norm_num

/-- For every $n \ge 3$, there exists a non-commutative finite BCK-algebra of order $n$ realizing
the maximum non-commutative commuting degree $(n^2 - 2) / n^2$. -/
theorem exists_nonComm_cd_eq_max (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬ IsCommutative A ∧ cd A = ((n : ℚ) ^ 2 - 2) / (n : ℚ) ^ 2 := by
  refine ⟨MaxCDAlg (n - 3), inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [card_maxCDAlg]
    omega
  · exact maxCDAlg_not_isCommutative (n - 3)
  · rw [cd_maxCDAlg]
    have h : n - 3 + 3 = n := by omega
    rw [h]

/-- For every $\varepsilon > 0$, there exists a finite BCK-algebra $A$ with
$\mathrm{cd}(A) \neq 1$ and $1 - \varepsilon < \mathrm{cd}(A)$. -/
theorem cd_hasNoFiniteSatGap (ε : ℚ) (hε : 0 < ε) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      cd A ≠ 1 ∧ 1 - ε < cd A := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  let n : ℕ := max m 3
  have hn3 : 3 ≤ n := le_max_right m 3
  obtain ⟨A, hA, hF, hD, _, hnc, hcd⟩ := exists_nonComm_cd_eq_max n hn3
  refine ⟨A, hA, hF, hD, ?_, ?_⟩
  · exact mt (cd_eq_one_iff_isCommutative A).mp hnc
  · rw [hcd]
    have hn_pos : (0 : ℚ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hn_ge1 : (1 : ℚ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hmn : (m : ℚ) ≤ n := by exact_mod_cast le_max_left m 3
    have h2ε : 2 / ε < (n : ℚ) ^ 2 := by
      calc 2 / ε < (m : ℚ) := hm
        _ ≤ n := hmn
        _ = (n : ℚ) * 1 := (mul_one _).symm
        _ ≤ (n : ℚ) * n := mul_le_mul_of_nonneg_left hn_ge1 hn_pos.le
        _ = (n : ℚ) ^ 2 := (sq _).symm
    have h2lt : 2 < ε * (n : ℚ) ^ 2 := (div_lt_iff₀ hε).mp h2ε |> fun h ↦ by linarith
    have hsq_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    rw [lt_div_iff₀ hsq_pos]
    linarith

/-- In the language of BCK-algebras, the commutativity equation $x \wedge y = y \wedge x$ has no
finite satisfiability gap. -/
theorem hasNoFiniteSatGap_cd :
    HasNoFiniteSatGap
      (ι := Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A), DecidableEq A)
      (fun x ↦ @cd x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [hasNoFiniteSatGap_iff]
  intro ε hgap
  rw [hasFiniteSatGap_iff] at hgap
  rcases hgap with ⟨hε, hbound⟩
  obtain ⟨A, hA, hF, hD, hne, hgt⟩ := cd_hasNoFiniteSatGap ε hε
  rcases hbound ⟨A, hA, hF, hD⟩ with heq | hle
  · exact hne heq
  · linarith

/-! ### Commuting Degree of Iséki Extensions and Minimal Commuting Degree -/

/-- The number of commuting pairs in Iséki's extension $A \oplus \top$ equals $|C(A)| + 3$. -/
theorem card_cdSet_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (cdSet (IsekiExt A)).card = (cdSet A).card + 3 := by
  let f : A × A → IsekiExt A × IsekiExt A := fun p ↦ (IsekiExt.of p.1, IsekiExt.of p.2)
  let S_of : Finset (IsekiExt A × IsekiExt A) := (cdSet A).image f
  let S_top : Finset (IsekiExt A × IsekiExt A) :=
    {((0 : IsekiExt A), IsekiExt.top), (IsekiExt.top, (0 : IsekiExt A)),
      (IsekiExt.top, IsekiExt.top)}
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    injection h1 with ha1
    injection h2 with ha2
    exact Prod.ext ha1 ha2
  have heq : cdSet (IsekiExt A) = S_of ∪ S_top := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      mem_cdSet, S_of, S_top, f]
    cases x with
    | of a =>
      cases y with
      | of b =>
        simp only [IsekiExt.bckMeet_of_of, IsekiExt.of.injEq, IsekiExt.zero_def, Prod.mk.injEq,
          reduceCtorEq, and_false, false_and, or_false]
        constructor
        · intro h
          exact ⟨(a, b), h, rfl, rfl⟩
        · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩
          exact huv
      | top =>
        simp only [IsekiExt.bckMeet_of_top, IsekiExt.bckMeet_top_of, IsekiExt.zero_def,
          IsekiExt.of.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
          false_or, or_false, and_true]
        exact eq_comm
    | top =>
      cases y with
      | of b =>
        simp only [IsekiExt.bckMeet_top_of, IsekiExt.bckMeet_of_top, IsekiExt.zero_def,
          IsekiExt.of.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, exists_false,
          false_or, or_false, true_and]
      | top =>
        simp
  have hdisj : Disjoint S_of S_top := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, IsekiExt.zero_def,
      S_of, S_top, f] at hp1 hp2
    rcases hp1 with ⟨⟨a, b⟩, _, rfl⟩
    rcases hp2 with h | h | h
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
  have hcard_top : S_top.card = 3 := by
    have h1 : ((0 : IsekiExt A), IsekiExt.top) ∉
        ({(IsekiExt.top, (0 : IsekiExt A)), (IsekiExt.top, IsekiExt.top)} :
          Finset (IsekiExt A × IsekiExt A)) := by
      simp [IsekiExt.zero_def]
    have h2 : (IsekiExt.top, (0 : IsekiExt A)) ∉
        ({(IsekiExt.top, IsekiExt.top)} : Finset (IsekiExt A × IsekiExt A)) := by
      simp [IsekiExt.zero_def]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
    hcard_top]

/-- Commuting degree of Iséki's extension $A \oplus \top$: if $|A| = n$ and
$\mathrm{cd}(A) = k / n^2$, then $\mathrm{cd}(A \oplus \top) = (k + 3) / (n + 1)^2$. -/
theorem cd_isekiExt {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n k : ℕ} (hn : Fintype.card A = n) (hA : cd A = (k : ℚ) / (n : ℚ) ^ 2) :
    cd (IsekiExt A) = ((k : ℚ) + 3) / ((n : ℚ) + 1) ^ 2 := by
  have hn1 : 1 ≤ n := hn ▸ card_pos_of_bck A
  have hn0 : ((n : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn1
    positivity
  have hk : (cdSet A).card = k := by
    rw [cd_def, hn] at hA
    have hq : ((cdSet A).card : ℚ) = (k : ℚ) := (div_left_inj₀ hn0).mp hA
    exact_mod_cast hq
  rw [cd_def, card_cdSet_isekiExt, IsekiExt.card_isekiExt, hn, hk]
  push_cast
  rfl

/-- The recursive family $\mathbf{M}_{k+3}$ of linear bounded non-commutative BCK-algebras of
order $k + 3$ realizing the minimum commuting degree $(3(k+3) - 2)/(k+3)^2$, defined by
$\mathbf{M}_3 = \mathbf{3}^{\mathrm{p}}$ and $\mathbf{M}_{n+1} = \mathbf{M}_n \oplus \top$. -/
@[expose]
def MinCDAlg : ℕ → Type
  | 0 => ThreeP
  | k + 1 => IsekiExt (MinCDAlg k)

instance instBoundedSubtractiveBCKAlgebraMinCDAlg :
    (k : ℕ) → BoundedSubtractiveBCKAlgebra (MinCDAlg k)
  | 0 => inferInstanceAs (BoundedSubtractiveBCKAlgebra ThreeP)
  | k + 1 =>
    let _ := (instBoundedSubtractiveBCKAlgebraMinCDAlg k).toSubtractiveBCKAlgebra
    inferInstanceAs (BoundedSubtractiveBCKAlgebra (IsekiExt (MinCDAlg k)))

instance instFintypeMinCDAlg : (k : ℕ) → Fintype (MinCDAlg k)
  | 0 => inferInstanceAs (Fintype ThreeP)
  | k + 1 =>
    let _ := instFintypeMinCDAlg k
    inferInstanceAs (Fintype (IsekiExt (MinCDAlg k)))

instance instDecidableEqMinCDAlg : (k : ℕ) → DecidableEq (MinCDAlg k)
  | 0 => inferInstanceAs (DecidableEq ThreeP)
  | k + 1 =>
    let _ := instDecidableEqMinCDAlg k
    inferInstanceAs (DecidableEq (IsekiExt (MinCDAlg k)))

/-- The algebra $\mathbf{M}_{k+3}$ has cardinality $k + 3$. -/
@[simp]
theorem card_minCDAlg (k : ℕ) : Fintype.card (MinCDAlg k) = k + 3 := by
  induction k with
  | zero => exact ThreeP.card_threeP
  | succ k ih =>
    change Fintype.card (IsekiExt (MinCDAlg k)) = k + 1 + 3
    rw [IsekiExt.card_isekiExt, ih]

/-- Every algebra $\mathbf{M}_{k+3}$ is a linear BCK-algebra. -/
theorem minCDAlg_isLinearBCK (k : ℕ) : IsLinearBCK (MinCDAlg k) := by
  induction k with
  | zero => exact ThreeP.isLinearBCK
  | succ k ih => exact IsekiExt.isLinearBCK_of_isLinearBCK ih

/-- The algebra $\mathbf{M}_{k+3}$ has commuting degree $(3(k+3) - 2) / (k+3)^2$. -/
theorem cd_minCDAlg (k : ℕ) :
    cd (MinCDAlg k) = (3 * ((k + 3 : ℕ) : ℚ) - 2) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
  induction k with
  | zero =>
    change cd ThreeP = _
    rw [cd_threeP]
    norm_num
  | succ k ih =>
    have hge : 2 ≤ 3 * (k + 3) := by omega
    have ih' : cd (MinCDAlg k) = ((3 * (k + 3) - 2 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
      rw [ih, Nat.cast_sub hge]
      push_cast
      rfl
    change cd (IsekiExt (MinCDAlg k)) = _
    rw [cd_isekiExt (card_minCDAlg k) ih', Nat.cast_sub hge]
    push_cast
    ring

/-- Every algebra $\mathbf{M}_{k+3}$ is non-commutative. -/
theorem minCDAlg_not_isCommutative (k : ℕ) : ¬ IsCommutative (MinCDAlg k) := by
  rw [← cd_eq_one_iff_isCommutative, cd_minCDAlg]
  have hne : (((k + 3 : ℕ) : ℚ) ^ 2) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hne]
  have hk : (0 : ℚ) ≤ k := by positivity
  push_cast
  nlinarith

/-- For every $n \ge 3$, there exists a linear non-commutative finite BCK-algebra of order $n$
realizing the minimum commuting degree $(3n - 2) / n^2$. -/
theorem exists_cd_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ IsLinearBCK A ∧ ¬ IsCommutative A ∧
        cd A = (3 * (n : ℚ) - 2) / (n : ℚ) ^ 2 := by
  refine ⟨MinCDAlg (n - 3), inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [card_minCDAlg]
    omega
  · exact minCDAlg_isLinearBCK (n - 3)
  · exact minCDAlg_not_isCommutative (n - 3)
  · rw [cd_minCDAlg]
    have h : n - 3 + 3 = n := by omega
    rw [h]

/-! ### Commuting Degree Spectrum Conjecture -/

/-- The commuting degree spectrum conjecture: for every $n \ge 3$ and every $j \in \mathbb{N}$
with $3n - 2 + 2j \le n^2$, there exists a finite BCK-algebra of order $n$ whose commuting degree
equals $(3n - 2 + 2j) / n^2$. -/
def CommutingDegreeSpectrumConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ, 3 * n - 2 + 2 * j ≤ n ^ 2 →
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ cd A = ((3 * n - 2 + 2 * j : ℕ) : ℚ) / (n : ℚ) ^ 2

/-- Unfolding lemma for `CommutingDegreeSpectrumConjecture`. -/
theorem commutingDegreeSpectrumConjecture_def :
    CommutingDegreeSpectrumConjecture =
      ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ, 3 * n - 2 + 2 * j ≤ n ^ 2 →
        ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
          Fintype.card A = n ∧ cd A = ((3 * n - 2 + 2 * j : ℕ) : ℚ) / (n : ℚ) ^ 2 := by
  rfl

@[simp]
theorem commutingDegreeSpectrumConjecture_iff :
    CommutingDegreeSpectrumConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ, 3 * n - 2 + 2 * j ≤ n ^ 2 →
        ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
          Fintype.card A = n ∧ cd A = ((3 * n - 2 + 2 * j : ℕ) : ℚ) / (n : ℚ) ^ 2 := by
  rfl

end Papers.arxiv_2209_13704
