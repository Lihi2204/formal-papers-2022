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

public import Papers.arxiv_2209_13704.PositiveImplicativeDegree
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-!
# Implicative Degree of Finite BCK-Algebras

This module formalizes Section 5.3 (and the corresponding summary bullets of Section 1) of
C. Matthew Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`), using standard
Lean axioms only:

- Equation $(\mathrm{I})$ (`idEq`) and its equivalence with `idDeg`, basic memberships, the
  upper bound $(n^2 - 1)/n^2$ for non-implicative algebras, the general lower bound $(4n - 4)/n^2$,
  the strict lower bound $(4n - 3)/n^2$ in the presence of at least two atoms, and the linear
  lower bound $(n^2 + 3n - 2)/(2n^2)$.
- Exact transpose identity $\mathrm{id}(A) = \mathrm{pid}(A)$ for every finite commutative
  BCK-algebra $A$.
- Exact formulas for the implicative degree of binary BCK-unions $A \sqcup B$ and
  $A \sqcup \mathbf{2}$ (Proposition 5.15).
- Sharpness of the upper bound $(n^2 - 1)/n^2$ for every $n \ge 3$ via the commutative family
  $\mathbf{P}_n$ (`MaxPIDAlg`) and absence of a finite satisfiability gap in the class of all
  BCK-algebras (Theorem 5.16).
- Sharpness of the general lower bound $(4n - 4)/n^2$ for every $n \ge 3$ via the commutative
  family $\mathbf{Q}_n$ (`EvansQ`) (Theorem 5.17).
- Sharpness of the linear lower bound $(n^2 + 3n - 2)/(2n^2)$ via $\mathbf{C}_n$ (Theorem 5.18),
  the linear range $1/2 < \mathrm{id}(A) \le 1$ (Corollary 5.19), and the repaired finite
  satisfiability gap $1/9$ among finite *bounded* commutative BCK-algebras together with the
  unbounded commutative counterexample and non-gap theorem (Corollary 5.20).

## Main declarations

- `Papers.arxiv_2209_13704.idEq`, `Papers.arxiv_2209_13704.satDeg_idEq_eq_idDeg`,
  `Papers.arxiv_2209_13704.idDeg_eq_one_iff_isImplicative`,
  `Papers.arxiv_2209_13704.idDeg_le_max_bound_of_not_isImplicative`,
  `Papers.arxiv_2209_13704.card_idSet_ge_of_two_atoms`,
  `Papers.arxiv_2209_13704.card_idSet_ge`, `Papers.arxiv_2209_13704.idDeg_ge_min_bound`,
  `Papers.arxiv_2209_13704.idDeg_gt_min_bound_of_two_atoms`,
  `Papers.arxiv_2209_13704.two_mul_card_idSet_ge_of_isLinearBCK`,
  `Papers.arxiv_2209_13704.idDeg_ge_linear_bound`: equation $(\mathrm{I})$ and general bounds.
- `Papers.arxiv_2209_13704.card_idSet_bckUnion`, `Papers.arxiv_2209_13704.idDeg_bckUnion`,
  `Papers.arxiv_2209_13704.idDeg_bckTwo`, `Papers.arxiv_2209_13704.idDeg_bckUnion_bckTwo`:
  Proposition 5.15.
- `Papers.arxiv_2209_13704.idDeg_threeC`, `Papers.arxiv_2209_13704.idDeg_maxPIDAlg`,
  `Papers.arxiv_2209_13704.maxPIDAlg_not_isImplicative`,
  `Papers.arxiv_2209_13704.exists_idDeg_eq_max`,
  `Papers.arxiv_2209_13704.idDeg_hasNoFiniteSatGap`,
  `Papers.arxiv_2209_13704.hasNoFiniteSatGap_idDeg`: Theorem 5.16.
- `Papers.arxiv_2209_13704.card_idSet_evansQ`, `Papers.arxiv_2209_13704.idDeg_evansQ`,
  `Papers.arxiv_2209_13704.exists_idDeg_eq_min`: Theorem 5.17.
- `Papers.arxiv_2209_13704.card_idSet_bckChain`, `Papers.arxiv_2209_13704.idDeg_bckChain`,
  `Papers.arxiv_2209_13704.exists_linear_idDeg_eq_min`,
  `Papers.arxiv_2209_13704.idDeg_linear_bounds`,
  `Papers.arxiv_2209_13704.idDeg_eq_one_or_le_eight_ninths_of_bounded_comm`,
  `Papers.arxiv_2209_13704.hasFiniteSatGap_idDeg_bounded_comm`,
  `Papers.arxiv_2209_13704.idDeg_unbounded_comm_counterexample`,
  `Papers.arxiv_2209_13704.idDeg_unbounded_comm_hasNoFiniteSatGap`,
  `Papers.arxiv_2209_13704.hasNoFiniteSatGap_idDeg_unbounded_comm`: Theorem 5.18,
  Corollary 5.19, and repaired Corollary 5.20.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:129, 131, 703-709`: `idEq`, `satDeg_idEq_eq_idDeg`,
  `idDeg_eq_one_iff_isImplicative`, `mem_idSet_of_ge`, `zero_left_mem_idSet`,
  `zero_right_mem_idSet`, `self_mem_idSet`, `isImplicative_of_incomparable`,
  `idDeg_eq_one_of_incomparable`, `card_idSet_le_of_not_isImplicative`,
  `idDeg_le_max_bound_of_not_isImplicative`.
- `Sat_deg_for_BCK_algs.tex:710-723` (Proposition 5.15):
  `card_idSet_bckUnion`, `idDeg_bckUnion`, `idDeg_bckTwo`, `idDeg_bckUnion_bckTwo`.
- `Sat_deg_for_BCK_algs.tex:725-730` (Theorem 5.16): `idDeg_threeC`,
  `idDeg_maxPIDAlg`, `maxPIDAlg_not_isImplicative`, `exists_idDeg_eq_max`,
  `idDeg_hasNoFiniteSatGap`, `hasNoFiniteSatGap_idDeg`.
- `Sat_deg_for_BCK_algs.tex:732`: `card_idSet_ge_of_two_atoms`, `card_idSet_ge`,
  `idDeg_ge_min_bound`, `idDeg_gt_min_bound_of_two_atoms`.
- `Sat_deg_for_BCK_algs.tex:734-743` (Theorem 5.17): `card_idSet_evansQ`,
  `idDeg_evansQ`, `exists_idDeg_eq_min`.
- `Sat_deg_for_BCK_algs.tex:745-762` (Theorem 5.18, and Corollary 5.19):
  `two_mul_card_idSet_ge_of_isLinearBCK`, `idDeg_ge_linear_bound`, `card_idSet_bckChain`,
  `idDeg_bckChain`, `exists_linear_idDeg_eq_min`, `idDeg_linear_bounds`.
- `Sat_deg_for_BCK_algs.tex:764-766` (Corollary 5.20):
  `idDeg_eq_one_or_le_eight_ninths_of_bounded_comm`, `hasFiniteSatGap_idDeg_bounded_comm`,
  `idDeg_unbounded_comm_counterexample`, `idDeg_unbounded_comm_hasNoFiniteSatGap`,
  `hasNoFiniteSatGap_idDeg_unbounded_comm`.

## Formalization Notes

- `Sat_deg_for_BCK_algs.tex:764-766` (Corollary 5.20) omits the boundedness hypothesis inherited
  from Theorems 2.2 and 3.2: among unbounded finite commutative BCK-algebras, the commutative
  family $\mathbf{P}_n$ (`MaxPIDAlg`) achieves $\mathrm{id}(\mathbf{P}_n) = (n^2 - 1)/n^2$, so
  $\mathbf{P}_4 = \mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ has $\mathrm{id} = 15/16 > 8/9$
  (`idDeg_unbounded_comm_counterexample`) and equation $(\mathrm{I})$ has no finite satisfiability
  gap (`idDeg_unbounded_comm_hasNoFiniteSatGap`). With boundedness restored, the gap $1/9$ holds
  (`idDeg_eq_one_or_le_eight_ninths_of_bounded_comm`, `hasFiniteSatGap_idDeg_bounded_comm`).
- `Sat_deg_for_BCK_algs.tex:747-758` (Theorem 5.18) contains typographical slips writing
  $\mathrm{pid}$ and $P(\mathbf{C}_{n+1})$ in place of $\mathrm{id}$ and $I(\mathbf{C}_{n+1})$;
  the formalization proves the intended implicative-degree statement (`exists_linear_idDeg_eq_min`).
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### General Properties, Equation (I), and Bounds -/

private theorem card_pos_of_bck' (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] :
    0 < Fintype.card A :=
  Fintype.card_pos_iff.mpr ⟨0⟩

private theorem card_ne_zero_subtype' (A : Type*) [Zero A] [Fintype A] [DecidableEq A] :
    Fintype.card {x : A // x ≠ 0} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl]
  have h0 : Fintype.card {x : A // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [h0]

/-- The implicative equation $(\mathrm{I})$: $x_0 \cdot (x_1 \cdot x_0) = x_0$. -/
def idEq : BCKEq 2 :=
  ⟨.sub (.var 0) (.sub (.var 1) (.var 0)), .var 0⟩

/-- Unfolding lemma for `idEq`. -/
theorem idEq_def :
    idEq = ⟨.sub (.var 0) (.sub (.var 1) (.var 0)), .var 0⟩ := by
  rfl

/-- Characterization of when `idEq` holds at a valuation `v : Fin 2 → A`. -/
theorem idEq_holds_iff {A : Type*} [SubtractiveBCKAlgebra A] (v : Fin 2 → A) :
    idEq.holds v ↔ bckSub (v 0) (bckSub (v 1) (v 0)) = v 0 := by
  simp [idEq_def]

/-- Satisfaction of `idEq` coincides with the implicative degree `idDeg`. -/
theorem satDeg_idEq_eq_idDeg (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    satDeg A (fun v ↦ idEq.holds v) = idDeg A := by
  rw [satDeg_def, idDeg_def]
  congr 1; norm_cast
  refine Finset.card_bij (fun v _ ↦ (v 0, v 1)) ?_ ?_ ?_
  · intro v hv
    rw [mem_idSet]
    rw [mem_satSet, idEq_holds_iff] at hv
    exact hv
  · intro v₁ _ v₂ _ h
    rw [Prod.mk.injEq] at h
    funext i
    match i with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2
  · rintro ⟨a, b⟩ h
    rw [mem_idSet] at h
    refine ⟨fun i ↦ if i.1 = 0 then a else b, ?_, rfl⟩
    rw [mem_satSet, idEq_holds_iff]
    simpa using h

/-- The implicative degree of a finite BCK-algebra equals $1$ if and only if the algebra is
implicative. -/
theorem idDeg_eq_one_iff_isImplicative (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : idDeg A = 1 ↔ IsImplicative A := by
  rw [idDeg_def, isImplicative_iff]
  have hpos : (0 : ℚ) < Fintype.card A := by exact_mod_cast card_pos_of_bck' A
  rw [div_eq_one_iff_eq (by positivity)]
  have hcard : (Fintype.card (A × A) : ℚ) = (Fintype.card A : ℚ) ^ 2 := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [← hcard, Nat.cast_inj]
  have huniv : (idSet A).card = Fintype.card (A × A) ↔ idSet A = Finset.univ :=
    ⟨Finset.eq_univ_of_card _, fun h ↦ by rw [h, Finset.card_univ]⟩
  rw [huniv, Finset.eq_univ_iff_forall]
  simp only [mem_idSet, Prod.forall]

/-- If $y \le x$ in a finite BCK-algebra $A$, then $(x, y) \in I(A)$. -/
theorem mem_idSet_of_ge {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {x y : A} (hyx : y ≤ x) : (x, y) ∈ idSet A := by
  rw [mem_idSet, (le_iff_bckSub_eq_zero y x).mp hyx, bckSub_zero]

/-- For every $x \in A$, $(0, x) \in I(A)$. -/
theorem zero_left_mem_idSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : ((0 : A), x) ∈ idSet A := by
  simp [mem_idSet]

/-- For every $x \in A$, $(x, 0) \in I(A)$. -/
theorem zero_right_mem_idSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : (x, (0 : A)) ∈ idSet A :=
  mem_idSet_of_ge (SubtractiveBCKAlgebra.zero_le x)

/-- For every $x \in A$, $(x, x) \in I(A)$. -/
theorem self_mem_idSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : (x, x) ∈ idSet A :=
  mem_idSet_of_ge (SubtractiveBCKAlgebra.le_refl x)

/-- If all nonzero elements of a BCK-algebra $A$ are pairwise incomparable, then $A$ is
implicative. -/
theorem isImplicative_of_incomparable {A : Type*} [SubtractiveBCKAlgebra A]
    (hincomp : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : IsImplicative A := by
  rw [isImplicative_iff]
  intro x y
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · by_cases hxy : x = y
      · subst hxy; simp
      · have hatx : IsBCKAtom x := (isBCKAtom_iff x).mpr ⟨hx, fun z hzx ↦ by
          by_cases hz : z = 0
          · exact Or.inl hz
          · exact Or.inr (hincomp z x hz hx hzx)⟩
        have haty : IsBCKAtom y := (isBCKAtom_iff y).mpr ⟨hy, fun z hzy ↦ by
          by_cases hz : z = 0
          · exact Or.inl hz
          · exact Or.inr (hincomp z y hz hy hzy)⟩
        rw [bckSub_eq_self_of_isBCKAtom_ne haty hatx (Ne.symm hxy),
          bckSub_eq_self_of_isBCKAtom_ne hatx haty hxy]

/-- If all nonzero elements of a finite BCK-algebra $A$ are pairwise incomparable, then
$\mathrm{id}(A) = 1$. -/
theorem idDeg_eq_one_of_incomparable (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hincomp : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≤ y → x = y) : idDeg A = 1 :=
  (idDeg_eq_one_iff_isImplicative A).mpr (isImplicative_of_incomparable hincomp)

/-- If a finite BCK-algebra $A$ is not implicative, then $|I(A)| \le |A|^2 - 1$. -/
theorem card_idSet_le_of_not_isImplicative (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hnimp : ¬ IsImplicative A) :
    (idSet A).card ≤ Fintype.card A ^ 2 - 1 := by
  rw [isImplicative_iff] at hnimp
  push Not at hnimp
  rcases hnimp with ⟨x, y, hxy⟩
  have hsub : idSet A ⊆ Finset.univ.erase (x, y) := fun p hp ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hxy (by rwa [h, mem_idSet] at hp), Finset.mem_univ p⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, ← sq]
    at hle

/-- Every finite BCK-algebra $A$ of order $n$ that is not implicative satisfies
$\mathrm{id}(A) \le (n^2 - 1) / n^2$. -/
theorem idDeg_le_max_bound_of_not_isImplicative (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hnimp : ¬ IsImplicative A) :
    idDeg A ≤ ((Fintype.card A : ℚ) ^ 2 - 1) / (Fintype.card A : ℚ) ^ 2 := by
  rw [idDeg_def]
  have hcard := card_idSet_le_of_not_isImplicative A hnimp
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  have hsq : 1 ≤ Fintype.card A ^ 2 := by rw [sq]; nlinarith
  have hcast : ((Fintype.card A ^ 2 - 1 : ℕ) : ℚ) = (Fintype.card A : ℚ) ^ 2 - 1 := by
    rw [Nat.cast_sub hsq]; push_cast; ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### Transpose Duality Between `idSet` and `pidSet` in Commutative BCK-Algebras -/

/-- In a commutative BCK-algebra, $(x, y) \in I(A)$ if and only if $(y, x) \in P(A)$. -/
theorem mem_idSet_iff_swap_mem_pidSet_of_isCommutative {A : Type*} [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) (p : A × A) :
    p ∈ idSet A ↔ p.swap ∈ pidSet A := by
  rcases p with ⟨x, y⟩
  simp only [mem_idSet, mem_pidSet, Prod.swap_prod_mk]
  constructor
  · intro h
    apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
    rw [le_iff_bckSub_eq_zero]
    change bckMeet x (bckSub y x) = 0
    rw [hcomm x (bckSub y x), bckMeet_def, h, bckSub_self]
  · intro h
    apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
    rw [le_iff_bckSub_eq_zero]
    change bckMeet (bckSub y x) x = 0
    rw [hcomm (bckSub y x) x, bckMeet_def, h, bckSub_self]

/-- In any finite commutative BCK-algebra $A$, $|I(A)| = |P(A)|$. -/
theorem card_idSet_eq_card_pidSet_of_isCommutative {A : Type*} [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    (idSet A).card = (pidSet A).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ (mem_idSet_iff_swap_mem_pidSet_of_isCommutative hcomm p).mp hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
  rw [mem_idSet_iff_swap_mem_pidSet_of_isCommutative hcomm, Prod.swap_swap]
  exact hq

/-- In any finite commutative BCK-algebra $A$, $\mathrm{id}(A) = \mathrm{pid}(A)$. -/
theorem idDeg_eq_pid_of_isCommutative {A : Type*} [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    idDeg A = pid A := by
  rw [idDeg_def, pid_def, card_idSet_eq_card_pidSet_of_isCommutative hcomm]

/-! ### General and Linear Lower Bounds on Implicative Degree -/

private def baseIdPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Finset (A × A) :=
  let nz := (Finset.univ : Finset A).erase 0
  Finset.univ.image (fun x : A ↦ ((0 : A), x)) ∪
    nz.image (fun x : A ↦ (x, (0 : A))) ∪
    nz.image (fun x : A ↦ (x, x))

private theorem baseIdPairs_subset (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : baseIdPairs A ⊆ idSet A := by
  intro p hp
  simp only [baseIdPairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase] at hp
  rcases hp with (⟨x, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
  · exact zero_left_mem_idSet x
  · exact zero_right_mem_idSet x
  · exact self_mem_idSet x

private theorem card_baseIdPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] : (baseIdPairs A).card = 3 * Fintype.card A - 2 := by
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
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  omega

private theorem mem_baseIdPairs_iff {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (p : A × A) :
    p ∈ baseIdPairs A ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
  simp only [baseIdPairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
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

/-- If a finite BCK-algebra $A$ has at least two distinct atoms, then $|I(A)| \ge 4|A| - 3$. -/
theorem card_idSet_ge_of_two_atoms (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (htwo : ∃ a₁ a₂ : A, IsBCKAtom a₁ ∧ IsBCKAtom a₂ ∧ a₁ ≠ a₂) :
    4 * Fintype.card A - 3 ≤ (idSet A).card := by
  classical
  rcases htwo with ⟨a₁, a₂, ha₁, ha₂, hne⟩
  have ha₁0 : a₁ ≠ 0 := ((isBCKAtom_iff a₁).mp ha₁).1
  have ha₂0 : a₂ ≠ 0 := ((isBCKAtom_iff a₂).mp ha₂).1
  let S_atom : Finset (A × A) := {(a₁, a₂), (a₂, a₁)}
  let R : Finset A := ((Finset.univ.erase (0 : A)).erase a₁).erase a₂
  have hex : ∀ b ∈ R, ∃ c : A, c ≠ 0 ∧ c ≠ b ∧ (b, c) ∈ idSet A := by
    intro b hb
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    rcases hb with ⟨_, hb_a₁, hb0⟩
    obtain ⟨a, ha, hab⟩ := exists_bckAtom_le hb0
    by_cases hba : a = b
    · subst hba
      refine ⟨a₁, ha₁0, Ne.symm hb_a₁, ?_⟩
      rw [mem_idSet, bckSub_eq_self_of_isBCKAtom_ne ha₁ ha (Ne.symm hb_a₁),
        bckSub_eq_self_of_isBCKAtom_ne ha ha₁ hb_a₁]
    · exact ⟨a, ((isBCKAtom_iff a).mp ha).1, hba, mem_idSet_of_ge hab⟩
  let g : A → A × A := fun b ↦ (b, if h : b ∈ R then Classical.choose (hex b h) else 0)
  let S_rest : Finset (A × A) := R.image g
  have hS_atom_sub : S_atom ⊆ idSet A := by
    intro p hp
    simp only [S_atom, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [mem_idSet, bckSub_eq_self_of_isBCKAtom_ne ha₂ ha₁ hne.symm,
        bckSub_eq_self_of_isBCKAtom_ne ha₁ ha₂ hne]
    · rw [mem_idSet, bckSub_eq_self_of_isBCKAtom_ne ha₁ ha₂ hne,
        bckSub_eq_self_of_isBCKAtom_ne ha₂ ha₁ hne.symm]
  have hS_rest_sub : S_rest ⊆ idSet A := by
    intro p hp
    simp only [S_rest, Finset.mem_image] at hp
    rcases hp with ⟨b, hb, rfl⟩
    simp only [g, hb, ↓reduceDIte]
    exact (Classical.choose_spec (hex b hb)).2.2
  have hdisj1 : Disjoint (baseIdPairs A) S_atom := Finset.disjoint_left.mpr fun p hp0 hpA ↦ by
    rw [mem_baseIdPairs_iff] at hp0
    simp only [S_atom, Finset.mem_insert, Finset.mem_singleton] at hpA
    rcases hpA with rfl | rfl <;> rcases hp0 with h | h | h
    · exact ha₁0 h
    · exact ha₂0 h
    · exact hne h
    · exact ha₂0 h
    · exact ha₁0 h
    · exact hne h.symm
  have hdisj2 : Disjoint (baseIdPairs A ∪ S_atom) S_rest :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [S_rest, Finset.mem_image] at hp2
      rcases hp2 with ⟨b, hb, rfl⟩
      have hspec := Classical.choose_spec (hex b hb)
      have hb_mem := hb
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hb_mem
      simp only [Finset.mem_union, mem_baseIdPairs_iff, S_atom, Finset.mem_insert,
        Finset.mem_singleton, g, hb, ↓reduceDIte, Prod.mk.injEq] at hp1
      rcases hp1 with (h1 | h2 | h12) | (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hb_mem.2.2 h1
      · exact hspec.1 h2
      · exact hspec.2.1 h12.symm
      · exact hb_mem.2.1 h1
      · exact hb_mem.1 h1
  have hcard_atom : S_atom.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hcard_rest : S_rest.card = Fintype.card A - 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have h1 : a₁ ∈ (Finset.univ : Finset A).erase 0 :=
      Finset.mem_erase.mpr ⟨ha₁0, Finset.mem_univ _⟩
    have h2 : a₂ ∈ ((Finset.univ : Finset A).erase 0).erase a₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨ha₂0, Finset.mem_univ _⟩⟩
    simp only [R, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]
    omega
  have hge3 : 3 ≤ Fintype.card A := by
    have h3 : ({0, a₁, a₂} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₁0.symm, ha₂0.symm]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact h3 ▸ Finset.card_le_univ _
  have hle := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (baseIdPairs_subset A) hS_atom_sub) hS_rest_sub)
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_baseIdPairs A, hcard_atom, hcard_rest] at hle
  omega

/-- Every finite BCK-algebra $A$ of order $n$ satisfies $|I(A)| \ge 4n - 4$. -/
theorem card_idSet_ge (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    4 * Fintype.card A - 4 ≤ (idSet A).card := by
  by_cases hle2 : Fintype.card A ≤ 2
  · have hbase := Finset.card_le_card (baseIdPairs_subset A)
    rw [card_baseIdPairs A] at hbase
    have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
    omega
  · have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : A)
    obtain ⟨a, ha, _⟩ := exists_bckAtom_le hx₀
    have ha0 : a ≠ 0 := ((isBCKAtom_iff a).mp ha).1
    by_cases htwo : ∃ a₂ : A, IsBCKAtom a₂ ∧ a ≠ a₂
    · rcases htwo with ⟨a₂, ha₂, hne⟩
      have h := card_idSet_ge_of_two_atoms A ⟨a, a₂, ha, ha₂, hne⟩
      omega
    · push Not at htwo
      let R : Finset A := (Finset.univ.erase (0 : A)).erase a
      let S_a : Finset (A × A) := R.image (fun b ↦ (b, a))
      have hS_a_sub : S_a ⊆ idSet A := fun p hp ↦ by
        simp only [S_a, R, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hp
        rcases hp with ⟨b, ⟨_, hb0⟩, rfl⟩
        obtain ⟨a', ha', ha'b⟩ := exists_bckAtom_le hb0
        exact mem_idSet_of_ge ((htwo a' ha').symm ▸ ha'b)
      have hdisj : Disjoint (baseIdPairs A) S_a := Finset.disjoint_left.mpr fun p hp0 hpA ↦ by
        rw [mem_baseIdPairs_iff] at hp0
        simp only [S_a, R, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hpA
        rcases hpA with ⟨b, ⟨hba, hb0⟩, rfl⟩
        rcases hp0 with h | h | h
        · exact hb0 h
        · exact ha0 h
        · exact hba h
      have hcard_a : S_a.card = Fintype.card A - 2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
        have ha_mem : a ∈ (Finset.univ : Finset A).erase 0 :=
          Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩
        simp only [R, Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]
        omega
      have hle := Finset.card_le_card (Finset.union_subset (baseIdPairs_subset A) hS_a_sub)
      rw [Finset.card_union_of_disjoint hdisj, card_baseIdPairs A, hcard_a] at hle
      omega

/-- Every finite BCK-algebra $A$ of order $n$ satisfies $\mathrm{id}(A) \ge (4n - 4) / n^2$. -/
theorem idDeg_ge_min_bound (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (4 * (Fintype.card A : ℚ) - 4) / (Fintype.card A : ℚ) ^ 2 ≤ idDeg A := by
  rw [idDeg_def]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  have hcast : ((4 * Fintype.card A - 4 : ℕ) : ℚ) = 4 * (Fintype.card A : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hcast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_idSet_ge A) (by positivity)

/-- Every finite BCK-algebra $A$ of order $n$ with at least two distinct atoms satisfies
$\mathrm{id}(A) > (4n - 4) / n^2$; hence the minimum value $(4n - 4)/n^2$ can only be achieved
by an algebra with a unique atom. -/
theorem idDeg_gt_min_bound_of_two_atoms (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (htwo : ∃ a₁ a₂ : A, IsBCKAtom a₁ ∧ IsBCKAtom a₂ ∧ a₁ ≠ a₂) :
    (4 * (Fintype.card A : ℚ) - 4) / (Fintype.card A : ℚ) ^ 2 < idDeg A := by
  rw [idDeg_def]
  have hcard := card_idSet_ge_of_two_atoms A htwo
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  have hlt_nat : 4 * Fintype.card A - 4 < (idSet A).card := by omega
  have hcast : ((4 * Fintype.card A - 4 : ℕ) : ℚ) = 4 * (Fintype.card A : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hden : (0 : ℚ) < (Fintype.card A : ℚ) ^ 2 := by
    have : (0 : ℚ) < Fintype.card A := by exact_mod_cast hpos
    positivity
  rw [← hcast]
  exact div_lt_div_of_pos_right (by exact_mod_cast hlt_nat) hden

/-- Every finite linear BCK-algebra $A$ of order $n$ satisfies $2 |I(A)| \ge n^2 + 3n - 2$. -/
theorem two_mul_card_idSet_ge_of_isLinearBCK (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hlin : IsLinearBCK A) :
    Fintype.card A ^ 2 + 3 * Fintype.card A - 2 ≤ 2 * (idSet A).card := by
  classical
  let L : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.2 ≤ p.1
  let U : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.1 ≤ p.2
  let Z : Finset (A × A) := (Finset.univ.erase (0 : A)).image (fun y : A ↦ ((0 : A), y))
  have hLU : L ∪ U = Finset.univ := by
    ext ⟨x, y⟩
    simp only [L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ((isLinearBCK_iff A).mp hlin x y).symm
  have hInter : L ∩ U = Finset.univ.image (fun x : A ↦ (x, x)) := by
    ext ⟨x, y⟩
    simp only [L, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x, rfl, SubtractiveBCKAlgebra.le_antisymm h2 h1⟩,
      fun ⟨z, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ SubtractiveBCKAlgebra.le_refl z,
        h1 ▸ h2 ▸ SubtractiveBCKAlgebra.le_refl z⟩⟩
  have hcardU : U.card = L.card := Finset.card_bij (fun p _ ↦ Prod.swap p)
    (fun _ hp ↦ by simpa [L, U] using hp) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨Prod.swap p, by simpa [L, U] using hp, Prod.swap_swap p⟩)
  have hcardInter : (L ∩ U).card = Fintype.card A := by
    rw [hInter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have h2L : 2 * L.card = Fintype.card A ^ 2 + Fintype.card A := by
    have h := Finset.card_union_add_card_inter L U
    rw [hLU, Finset.card_univ, Fintype.card_prod, ← sq, hcardInter, hcardU] at h
    omega
  have hdisj : Disjoint L Z := Finset.disjoint_left.mpr fun p hpL hpZ ↦ by
    simp only [L, Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase] at hpL hpZ
    rcases hpZ with ⟨y, ⟨hy0, _⟩, rfl⟩
    exact hy0 (eq_zero_of_le_zero hpL)
  have hsub : L ∪ Z ⊆ idSet A := fun p hp ↦ by
    simp only [Finset.mem_union, L, Z, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase] at hp
    rcases hp with hge | ⟨y, _, rfl⟩
    · exact mem_idSet_of_ge hge
    · exact zero_left_mem_idSet y
  have hcardZ : Z.card = Fintype.card A - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hle : L.card + Z.card ≤ (idSet A).card :=
    Finset.card_union_of_disjoint hdisj ▸ Finset.card_le_card hsub
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  omega

/-- Every finite linear BCK-algebra $A$ of order $n$ satisfies
$\mathrm{id}(A) \ge (n^2 + 3n - 2) / (2n^2)$. -/
theorem idDeg_ge_linear_bound (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hlin : IsLinearBCK A) :
    ((Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2) / (2 * (Fintype.card A : ℚ) ^ 2) ≤
      idDeg A := by
  rw [idDeg_def]
  have hpos : 1 ≤ Fintype.card A := card_pos_of_bck' A
  have hnat := two_mul_card_idSet_ge_of_isLinearBCK A hlin
  have hge2 : 2 ≤ Fintype.card A ^ 2 + 3 * Fintype.card A := by rw [sq]; nlinarith
  have hrat : (Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2 ≤
      2 * ((idSet A).card : ℚ) := by
    have hq : ((Fintype.card A ^ 2 + 3 * Fintype.card A - 2 : ℕ) : ℚ) ≤
        ((2 * (idSet A).card : ℕ) : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hge2] at hq; push_cast at hq; linarith
  have hden : (0 : ℚ) < (Fintype.card A : ℚ) ^ 2 := by
    have : (0 : ℚ) < Fintype.card A := by exact_mod_cast hpos
    positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith

/-! ### Proposition 5.15: Implicative Degree of Binary BCK-Unions -/

/-- The number of implicative pairs in the binary BCK-union $A \sqcup B$ equals
$|I(A)| + |I(B)| + 2(|A| - 1)(|B| - 1) - 1$. -/
theorem card_idSet_bckUnion (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (idSet (BCKUnion A B)).card =
      (idSet A).card + (idSet B).card +
        2 * (Fintype.card A - 1) * (Fintype.card B - 1) - 1 := by
  let fL : A × A → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedLeft p.1, BCKUnion.embedLeft p.2)
  let fR : B × B → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.embedRight p.1, BCKUnion.embedRight p.2)
  let fLR : {x : A // x ≠ 0} × {y : B // y ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inl p.1, BCKUnion.inr p.2)
  let fRL : {y : B // y ≠ 0} × {x : A // x ≠ 0} → BCKUnion A B × BCKUnion A B :=
    fun p ↦ (BCKUnion.inr p.1, BCKUnion.inl p.2)
  let S_A := (idSet A).image fL
  let S_B := ((idSet B).erase (0, 0)).image fR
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
  have heq : idSet (BCKUnion A B) = S_A ∪ S_B ∪ S_LR ∪ S_RL := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and,
      mem_idSet, S_A, S_B, S_LR, S_RL, fL, fR, fLR, fRL]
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
        simp only [BCKUnion.zero_def, zero_bckSub, bckSub_zero, true_iff]
        exact Or.inl (Or.inl (Or.inl ⟨(a.1, 0), by simp, by simp [a.2]⟩))
      | inl a' =>
        have hiff : bckSub (BCKUnion.inl a : BCKUnion A B)
            (bckSub (BCKUnion.inl a') (BCKUnion.inl a)) = BCKUnion.inl a ↔
            bckSub a.1 (bckSub a'.1 a.1) = a.1 := by
          rw [BCKUnion.bckSub_inl_inl, ← BCKUnion.embedLeft_ne_zero a.2,
            BCKUnion.embedLeft_bckSub, BCKUnion.embedLeft_injective.eq_iff]
        rw [hiff]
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
        simp only [BCKUnion.bckSub_inr_inl, BCKUnion.bckSub_inl_inr, true_iff]
        exact Or.inl (Or.inr ⟨(a, b), rfl⟩)
    | inr b =>
      cases y with
      | zero =>
        simp only [BCKUnion.zero_def, zero_bckSub, bckSub_zero, true_iff]
        exact Or.inl (Or.inl (Or.inr ⟨(b.1, 0), ⟨fun h ↦ b.2 (Prod.mk.inj h).1, by simp⟩,
          by simp [b.2]⟩))
      | inl a =>
        simp only [BCKUnion.bckSub_inl_inr, BCKUnion.bckSub_inr_inl, true_iff]
        exact Or.inr ⟨(b, a), rfl⟩
      | inr b' =>
        have hiff : bckSub (BCKUnion.inr b : BCKUnion A B)
            (bckSub (BCKUnion.inr b') (BCKUnion.inr b)) = BCKUnion.inr b ↔
            bckSub b.1 (bckSub b'.1 b.1) = b.1 := by
          rw [BCKUnion.bckSub_inr_inr, ← BCKUnion.embedRight_ne_zero b.2,
            BCKUnion.embedRight_bckSub, BCKUnion.embedRight_injective.eq_iff]
        rw [hiff]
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
  have h00B : ((0 : B), (0 : B)) ∈ idSet B := zero_left_mem_idSet 0
  have hBpos : 1 ≤ (idSet B).card := Finset.card_pos.mpr ⟨(0, 0), h00B⟩
  rw [heq, Finset.card_union_of_disjoint hdisj_ABLR_RL, Finset.card_union_of_disjoint hdisj_AB_LR,
    Finset.card_union_of_disjoint hdisj_AB, Finset.card_image_of_injective _ hfL_inj,
    Finset.card_image_of_injective _ hfR_inj, Finset.card_erase_of_mem h00B,
    Finset.card_image_of_injective _ hfLR_inj, Finset.card_image_of_injective _ hfRL_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    card_ne_zero_subtype' A, card_ne_zero_subtype' B, mul_comm (Fintype.card B - 1), mul_assoc 2]
  omega

/-- Implicative degree of a binary BCK-union $A \sqcup B$: if $|A| = n$, $|B| = m$,
$\mathrm{id}(A) = k / n^2$, and $\mathrm{id}(B) = \ell / m^2$, then
$\mathrm{id}(A \sqcup B) = (k + \ell + 2(n - 1)(m - 1) - 1) / (n + m - 1)^2$. -/
theorem idDeg_bckUnion {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {n m k l : ℕ}
    (hn : Fintype.card A = n) (hm : Fintype.card B = m)
    (hA : idDeg A = (k : ℚ) / (n : ℚ) ^ 2) (hB : idDeg B = (l : ℚ) / (m : ℚ) ^ 2) :
    idDeg (BCKUnion A B) =
      ((k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1) / ((n : ℚ) + m - 1) ^ 2 := by
  have hn1 : 1 ≤ n := hn ▸ card_pos_of_bck' A
  have hm1 : 1 ≤ m := hm ▸ card_pos_of_bck' B
  have hn0 : ((n : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn1
    positivity
  have hm0 : ((m : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < m := by exact_mod_cast hm1
    positivity
  have hk : (idSet A).card = k := by
    rw [idDeg_def, hn] at hA; exact_mod_cast (div_left_inj₀ hn0).mp hA
  have hl : (idSet B).card = l := by
    rw [idDeg_def, hm] at hB; exact_mod_cast (div_left_inj₀ hm0).mp hB
  have hl1 : 1 ≤ l := hl ▸ Finset.card_pos.mpr ⟨(0, 0), zero_left_mem_idSet 0⟩
  rw [idDeg_def, card_idSet_bckUnion, BCKUnion.card_bckUnion, hn, hm, hk, hl]
  have hnum : ((k + l + 2 * (n - 1) * (m - 1) - 1 : ℕ) : ℚ) =
      (k : ℚ) + l + 2 * (n - 1) * (m - 1) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub hn1, Nat.cast_sub hm1]; ring
  have hden : ((n + m - 1 : ℕ) : ℚ) = (n : ℚ) + m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hnum, hden]

/-- The 2-element BCK-algebra $\mathbf{2}$ has implicative degree $1$. -/
theorem idDeg_bckTwo : idDeg BCKTwo = 1 :=
  (idDeg_eq_one_iff_isImplicative BCKTwo).mpr bckTwo_isImplicative

/-- Implicative degree of $A \sqcup \mathbf{2}$: if $|A| = n$ and $\mathrm{id}(A) = k / n^2$,
then $\mathrm{id}(A \sqcup \mathbf{2}) = (k + 2n + 1) / (n + 1)^2$. -/
theorem idDeg_bckUnion_bckTwo {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n k : ℕ} (hn : Fintype.card A = n) (hA : idDeg A = (k : ℚ) / (n : ℚ) ^ 2) :
    idDeg (BCKUnion A BCKTwo) = ((k : ℚ) + 2 * n + 1) / ((n : ℚ) + 1) ^ 2 := by
  have h2 : idDeg BCKTwo = ((4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) ^ 2 := by rw [idDeg_bckTwo]; norm_num
  rw [idDeg_bckUnion hn (BCKChain.card_bckChain 2) hA h2]; push_cast; ring

/-! ### Theorem 5.16: Maximum Implicative Degree and Non-Existence of Finite Gap -/

/-- The 3-element algebra $\mathbf{3}^{\mathrm{c}}$ has implicative degree $8/9$. -/
theorem idDeg_threeC : idDeg ThreeC = 8 / 9 := by
  rw [idDeg_eq_pid_of_isCommutative threeC_isCommutative, pid_threeC]

/-- The algebra $\mathbf{P}_{k+3}$ has implicative degree $((k+3)^2 - 1) / (k+3)^2$. -/
theorem idDeg_maxPIDAlg (k : ℕ) :
    idDeg (MaxPIDAlg k) = (((k + 3 : ℕ) : ℚ) ^ 2 - 1) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
  induction k with
  | zero => change idDeg ThreeC = _; rw [idDeg_threeC]; norm_num
  | succ k ih =>
    have hsq : 1 ≤ (k + 3) ^ 2 := by rw [sq]; nlinarith
    have ih' : idDeg (MaxPIDAlg k) = (((k + 3) ^ 2 - 1 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) ^ 2 := by
      rw [ih, Nat.cast_sub hsq]; push_cast; rfl
    change idDeg (BCKUnion (MaxPIDAlg k) BCKTwo) = _
    rw [idDeg_bckUnion_bckTwo (card_maxPIDAlg k) ih', Nat.cast_sub hsq]
    push_cast; ring

/-- Every algebra $\mathbf{P}_{k+3}$ is not implicative. -/
theorem maxPIDAlg_not_isImplicative (k : ℕ) : ¬ IsImplicative (MaxPIDAlg k) := by
  rw [← idDeg_eq_one_iff_isImplicative, idDeg_maxPIDAlg]
  rw [div_eq_one_iff_eq (by positivity)]
  norm_num

/-- For every $n \ge 3$, there exists a non-implicative finite BCK-algebra of order $n$
realizing the maximum implicative degree $(n^2 - 1) / n^2$. -/
theorem exists_idDeg_eq_max (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬ IsImplicative A ∧
        idDeg A = ((n : ℚ) ^ 2 - 1) / (n : ℚ) ^ 2 := by
  refine ⟨MaxPIDAlg (n - 3), inferInstance, inferInstance, inferInstance,
    by rw [card_maxPIDAlg]; omega, maxPIDAlg_not_isImplicative (n - 3), ?_⟩
  rw [idDeg_maxPIDAlg, show n - 3 + 3 = n by omega]

/-- Among all finite (not necessarily bounded) commutative BCK-algebras, the implicative equation
$(\mathrm{I})$ has no finite satisfiability gap: for every $\varepsilon > 0$, there exists a
finite commutative BCK-algebra $A$ with $\mathrm{id}(A) < 1$ and
$1 - \varepsilon < \mathrm{id}(A)$. -/
theorem idDeg_unbounded_comm_hasNoFiniteSatGap (ε : ℚ) (hε : 0 < ε) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      IsCommutative A ∧ idDeg A < 1 ∧ 1 - ε < idDeg A := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨MaxPIDAlg m, inferInstance, inferInstance, inferInstance,
    maxPIDAlg_isCommutative m, ?_, ?_⟩
  · rw [idDeg_maxPIDAlg, div_lt_one (by positivity)]; linarith
  · rw [idDeg_maxPIDAlg]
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
$\mathrm{id}(A) \neq 1$ and $1 - \varepsilon < \mathrm{id}(A)$. -/
theorem idDeg_hasNoFiniteSatGap (ε : ℚ) (hε : 0 < ε) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      idDeg A ≠ 1 ∧ 1 - ε < idDeg A := by
  obtain ⟨A, hA, hF, hD, _, hlt, hgt⟩ := idDeg_unbounded_comm_hasNoFiniteSatGap ε hε
  exact ⟨A, hA, hF, hD, ne_of_lt hlt, hgt⟩

/-- In the language of BCK-algebras, the implicative equation $x \cdot (y \cdot x) = x$ has no
finite satisfiability gap. -/
theorem hasNoFiniteSatGap_idDeg :
    HasNoFiniteSatGap
      (ι := Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A), DecidableEq A)
      (fun x ↦ @idDeg x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [hasNoFiniteSatGap_iff]
  intro ε hgap
  rw [hasFiniteSatGap_iff] at hgap
  obtain ⟨A, hA, hF, hD, hne, hgt⟩ := idDeg_hasNoFiniteSatGap ε hgap.1
  rcases hgap.2 ⟨A, hA, hF, hD⟩ with heq | hle
  · exact hne heq
  · linarith

/-! ### Theorem 5.17: Minimum Implicative Degree via `EvansQ` ($\mathbf{Q}_n$) -/

/-- The algebra $\mathbf{Q}_{m+2}$ has exactly $4(m + 2) - 4$ implicative pairs. -/
theorem card_idSet_evansQ (m : ℕ) : (idSet (EvansQ m)).card = 4 * (m + 2) - 4 := by
  rw [card_idSet_eq_card_pidSet_of_isCommutative (evansQ_isCommutative m), card_pidSet_evansQ]

/-- The algebra $\mathbf{Q}_{m+2}$ has implicative degree
$(4(m + 2) - 4) / (m + 2)^2$. -/
theorem idDeg_evansQ (m : ℕ) :
    idDeg (EvansQ m) = (4 * ((m + 2 : ℕ) : ℚ) - 4) / ((m + 2 : ℕ) : ℚ) ^ 2 := by
  rw [idDeg_eq_pid_of_isCommutative (evansQ_isCommutative m), pid_evansQ]

/-- For every $n \ge 3$, there exists a finite BCK-algebra of order $n$ realizing the general
lower bound $\mathrm{id}(A) = (4n - 4) / n^2$. -/
theorem exists_idDeg_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ idDeg A = (4 * (n : ℚ) - 4) / (n : ℚ) ^ 2 := by
  refine ⟨EvansQ (n - 2), inferInstance, inferInstance, inferInstance,
    by rw [EvansQ.card_evansQ]; omega, ?_⟩
  rw [idDeg_evansQ, show n - 2 + 2 = n by omega]

/-! ### Theorem 5.18, Corollary 5.19, and Repaired Corollary 5.20 -/

/-- The finite BCK-chain $\mathbf{C}_n$ ($n \ge 1$) has implicative degree
$(n^2 + 3n - 2) / (2n^2)$. -/
theorem idDeg_bckChain (n : ℕ) [NeZero n] :
    idDeg (BCKChain n) = ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 2) / (2 * (n : ℚ) ^ 2) := by
  rw [idDeg_eq_pid_of_isCommutative (BCKChain.isCommutative n), pid_bckChain n]

/-- The finite BCK-chain $\mathbf{C}_n$ ($n \ge 1$) has $(n^2 + 3n - 2) / 2$ implicative pairs
(with $2 |I(\mathbf{C}_n)| = n^2 + 3n - 2$). -/
theorem card_idSet_bckChain (n : ℕ) [NeZero n] :
    (idSet (BCKChain n)).card = (n ^ 2 + 3 * n - 2) / 2 := by
  have hdeg := idDeg_bckChain n
  rw [idDeg_def, BCKChain.card_bckChain] at hdeg
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2q : 2 * ((idSet (BCKChain n)).card : ℚ) = (n : ℚ) ^ 2 + 3 * (n : ℚ) - 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hn0) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0))] at hdeg
    have hsq : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hn0
    have hmul : (2 * ((idSet (BCKChain n)).card : ℚ)) * (n : ℚ) ^ 2 =
        ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 2) * (n : ℚ) ^ 2 := by linarith
    exact mul_right_cancel₀ hsq hmul
  have hge2 : 2 ≤ n ^ 2 + 3 * n := by rw [sq]; nlinarith
  have h2nat : 2 * (idSet (BCKChain n)).card = n ^ 2 + 3 * n - 2 := by
    have hq : ((2 * (idSet (BCKChain n)).card : ℕ) : ℚ) = ((n ^ 2 + 3 * n - 2 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hge2]; push_cast; linarith
    exact_mod_cast hq
  omega

/-- For every $n \ge 3$, there exists a finite linear BCK-algebra of order $n$ realizing the
linear lower bound $\mathrm{id}(A) = (n^2 + 3n - 2) / (2n^2)$. -/
theorem exists_linear_idDeg_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ IsLinearBCK A ∧
        idDeg A = ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 2) / (2 * (n : ℚ) ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨BCKChain n, inferInstance, inferInstance, inferInstance,
    BCKChain.card_bckChain n, BCKChain.isLinearBCK n, idDeg_bckChain n⟩

/-- Every finite linear BCK-algebra $A$ satisfies $1 / 2 < \mathrm{id}(A) \le 1$. -/
theorem idDeg_linear_bounds (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hlin : IsLinearBCK A) : 1 / 2 < idDeg A ∧ idDeg A ≤ 1 := by
  constructor
  · have hge := idDeg_ge_linear_bound A hlin
    have hn1 : (1 : ℚ) ≤ Fintype.card A := by exact_mod_cast card_pos_of_bck' A
    have hden : (0 : ℚ) < 2 * (Fintype.card A : ℚ) ^ 2 := by positivity
    have hlt : (1 : ℚ) / 2 <
        ((Fintype.card A : ℚ) ^ 2 + 3 * (Fintype.card A : ℚ) - 2) /
          (2 * (Fintype.card A : ℚ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) hden]; nlinarith
    exact lt_of_lt_of_le hlt hge
  · rw [← satDeg_idEq_eq_idDeg]
    have : Nonempty A := ⟨0⟩
    exact satDeg_le_one A _

/-- Every finite *bounded* commutative BCK-algebra $A$ satisfies either $\mathrm{id}(A) = 1$ or
$\mathrm{id}(A) \le 8/9$. -/
theorem idDeg_eq_one_or_le_eight_ninths_of_bounded_comm (A : Type*)
    [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    idDeg A = 1 ∨ idDeg A ≤ 8 / 9 := by
  rw [← satDeg_idEq_eq_idDeg]
  have hchain : ∀ (m : ℕ) [NeZero m],
      satDeg (BCKChain m) (fun v ↦ idEq.holds v) =
        satDeg (BCKChain m) (fun v ↦ pidEq.holds v) := fun m _ ↦ by
    rw [satDeg_idEq_eq_idDeg, satDeg_pidEq_eq_pid,
      idDeg_eq_pid_of_isCommutative (BCKChain.isCommutative m)]
  have h := sufficient_condition_bounded_comm_bckEq idEq (m₀ := 3)
    (fun m _ hm hlt ↦ by
      rw [hchain m, hchain 3, satDeg_pidEq_bckChain_three]
      rw [hchain m] at hlt
      exact satDeg_pidEq_bckChain_le m hm hlt)
    A hcomm
  rwa [hchain 3, satDeg_pidEq_bckChain_three] at h

/-- Over any indexed family of finite *bounded* commutative BCK-algebras, the implicative equation
$(\mathrm{I})$ has finite satisfiability gap $1 / 9$. -/
theorem hasFiniteSatGap_idDeg_bounded_comm {ι : Type*}
    (F : ι → Type*) [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] (hcomm : ∀ i, IsCommutative (F i)) :
    HasFiniteSatGap (fun i ↦ idDeg (F i)) (1 / 9) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  rcases idDeg_eq_one_or_le_eight_ninths_of_bounded_comm (F i) (hcomm i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Counterexample without boundedness: $\mathbf{P}_4 = \mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$
is a finite commutative BCK-algebra of order $4$ with
$\mathrm{id}(\mathbf{P}_4) = 15 / 16 \in (8 / 9, 1)$. -/
theorem idDeg_unbounded_comm_counterexample :
    Fintype.card (MaxPIDAlg 1) = 4 ∧ IsCommutative (MaxPIDAlg 1) ∧
      idDeg (MaxPIDAlg 1) = 15 / 16 ∧ (8 : ℚ) / 9 < idDeg (MaxPIDAlg 1) ∧
      idDeg (MaxPIDAlg 1) < 1 := by
  have hid : idDeg (MaxPIDAlg 1) = 15 / 16 := by rw [idDeg_maxPIDAlg 1]; norm_num
  exact ⟨card_maxPIDAlg 1, maxPIDAlg_isCommutative 1, hid,
    by rw [hid]; norm_num, by rw [hid]; norm_num⟩

/-- `HasNoFiniteSatGap` formulation for equation $(\mathrm{I})$ over all finite (possibly
unbounded) commutative BCK-algebras. -/
theorem hasNoFiniteSatGap_idDeg_unbounded_comm :
    HasNoFiniteSatGap
      (ι := Σ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        PLift (IsCommutative A))
      (fun x ↦ @idDeg x.1 x.2.1 x.2.2.1 x.2.2.2.1) := by
  rw [hasNoFiniteSatGap_iff]
  intro ε hgap
  rw [hasFiniteSatGap_iff] at hgap
  obtain ⟨A, hA, hF, hD, hcomm, hlt, hgt⟩ := idDeg_unbounded_comm_hasNoFiniteSatGap ε hgap.1
  rcases hgap.2 ⟨A, hA, hF, hD, ⟨hcomm⟩⟩ with heq | hle <;> linarith

end Papers.arxiv_2209_13704
