module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v2),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_10293.Defs
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Max

/-!
# Metric Geometry, Index Stabilizers, and Arrow Relations

This module formalizes the foundational metric geometry, stabilizer sets, arrow relations, and
partial order-preserving maps from Section 1 of N. L. Polyakov, *"A note on the Canonical Ramsey
Theorem and Ramsey ultrafilters"* (`arXiv:2203.10293v2`), under standard Lean axioms:

1. **Index stabilizers & metric geometry**: `I_pq`, `IQ`, `minElem`, `minusMin`, `plusMin`,
   `setPlusMin`, `maxLtPlusMin`, `setDist` ($\rho$), `sparsity` and `setSparsity` ($d$, in
   `WithTop ℕ`, for both finite and arbitrary sets), and `gapRadius` ($r$, including its
   $\max$-$\min$ characterization `gapRadius_eq_sup_inf'`).
2. **Arrow & equivalence relations**: `RelArrowPQ` ($\to_{\mathbf{p}\mathbf{q}}$), `RelEquivQ`
   ($\leftrightarrow_Q$), `relEquivQ_iff_partEquiv`, `mem_I_pq_iff_finsetNth_eq`, `domPhi`, `phiPQ`.

## Main declarations

- `I_pq`, `IQ`, `minElem`, `minusMin`, `plusMin`, `setPlusMin`, `maxLtPlusMin`.
- `setDist`, `setDist_add_of_le`, `setDist_triangle`, `setDist_setNth`.
- `sparsity`, `sparsity_empty`, `sparsity_anti`, `setSparsity`, `setSparsity_empty`,
  `sparsity_eq_setSparsity`, `setSparsity_anti`.
- `gapRadius`, `gapRadius_eq_zero_of_subset`, `gapRadius_eq_sup_inf'`, `gapRadius_mono`,
  `gapRadius_triangle`.
- `RelArrowPQ`, `RelEquivQ`, `relEquivQ_iff_partEquiv`, `mem_I_pq_iff_finsetNth_eq`, `domPhi`,
  `phiPQ`, `strictMonoOn_phiPQ`, `finsetNth_eq_iff_phiPQ`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2203.10293v2`,
lines 153–285):
- Stabilizers $I_{\mathbf{p}\mathbf{q}}, I(Q)$, metric $\rho$, sparsity $d$, and gap radius $r$
  (lines 153–162 and 230–242): `I_pq`, `IQ`, `minElem`, `minusMin`, `plusMin`, `setPlusMin`,
  `setDist`, `sparsity`, `setSparsity`, `gapRadius`, `gapRadius_eq_sup_inf'`.
- Facts , , , , and
  : `relEquivQ_iff_partEquiv`, `mem_I_pq_iff_finsetNth_eq`, `setSparsity_anti`,
  `sparsity_anti`, `gapRadius_mono`, `gapRadius_triangle`, `finsetNth_eq_iff_phiPQ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

/-! ### 1. Index Stabilizers, Set Distance, Sparsity, and Gap Radius -/

section MetricAndStabilizers

/-- Index stabilizer `I_pq n p q`: coordinates `i : Fin n` with `p_{[i]} = q_{[i]}`. -/
def I_pq (n : ℕ) (p q : Finset ℕ) : Set (Fin n) := {i : Fin n | finsetNth p i.1 = finsetNth q i.1}
/-- Definitional equality for `I_pq`. -/
lemma I_pq_def (n : ℕ) (p q : Finset ℕ) :
    I_pq n p q = {i : Fin n | finsetNth p i.1 = finsetNth q i.1} := by rfl
/-- Membership characterization for `I_pq`. -/
@[simp, grind =] lemma mem_I_pq {n : ℕ} {p q : Finset ℕ} {i : Fin n} :
    i ∈ I_pq n p q ↔ finsetNth p i.1 = finsetNth q i.1 := by rfl
/-- Symmetry of `I_pq` in `p` and `q`. -/
theorem I_pq_comm (n : ℕ) (p q : Finset ℕ) : I_pq n p q = I_pq n q p := by ext i; simp [eq_comm]
/-- Canonical stabilizer `IQ n P Q`: intersection of `I_pq n p q` over `p, q ∈ [2n]^n` with
`Q ⊆ QSet n P p q`. -/
def IQ (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ)) : Set (Fin n) :=
  ⋂ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
  ⋂ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ⋂ (_ : Q ⊆ QSet n P p q), I_pq n p q
/-- Definitional equality for `IQ`. -/
lemma IQ_def (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ)) : IQ n P Q =
    ⋂ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
    ⋂ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ⋂ (_ : Q ⊆ QSet n P p q), I_pq n p q := by rfl
/-- Membership characterization for `IQ`. -/
lemma mem_IQ {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} {i : Fin n} :
    i ∈ IQ n P Q ↔ ∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, Q ⊆ QSet n P p q → i ∈ I_pq n p q := by
  simp only [IQ, Set.mem_iInter]
/-- Whenever `Q ⊆ QSet n P p q` for `p, q ∈ [2n]^n`, `IQ n P Q ⊆ I_pq n p q`. -/
theorem IQ_subset_I_pq {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} {p q : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hQ : Q ⊆ QSet n P p q) : IQ n P Q ⊆ I_pq n p q := fun _ hi ↦ mem_IQ.mp hi p hp q hq hQ
/-- Minimum element `e = setNth X 0` of `X : Set ℕ`. -/
noncomputable def minElem (X : Set ℕ) : ℕ := setNth X 0
/-- Definitional equality for `minElem`. -/
lemma minElem_def (X : Set ℕ) : minElem X = setNth X 0 := by rfl
/-- For an infinite set `X : Set ℕ`, `minElem X ∈ X`. -/
theorem minElem_mem {X : Set ℕ} (hX : X.Infinite) : minElem X ∈ X := setNth_mem hX 0
/-- For an infinite set `X : Set ℕ`, `minElem X ≤ x` for every `x ∈ X`. -/
theorem minElem_le {X : Set ℕ} (hX : X.Infinite) {x : ℕ} (hx : x ∈ X) : minElem X ≤ x :=
  let ⟨k, hk⟩ := setNth_surj_of_infinite hX hx; hk ▸ (setNth_le_iff_le hX).mpr (Nat.zero_le k)
/-- The set `X^- = X \ {minElem X}`. -/
noncomputable def minusMin (X : Set ℕ) : Set ℕ := X \ {minElem X}
/-- Definitional equality for `minusMin`. -/
lemma minusMin_def (X : Set ℕ) : minusMin X = X \ {minElem X} := by rfl
/-- Membership characterization for `minusMin`. -/
@[simp, grind =] lemma mem_minusMin {X : Set ℕ} {x : ℕ} :
    x ∈ minusMin X ↔ x ∈ X ∧ x ≠ minElem X := by rfl
/-- `minusMin X` is a subset of `X`. -/
theorem minusMin_subset (X : Set ℕ) : minusMin X ⊆ X := Set.sdiff_subset
/-- If `X : Set ℕ` is infinite, then `minusMin X` is infinite. -/
theorem minusMin_infinite {X : Set ℕ} (hX : X.Infinite) : (minusMin X).Infinite :=
  hX.sdiff (Set.finite_singleton (minElem X))
/-- Every element of `minusMin X` is strictly greater than `minElem X` when `X` is infinite. -/
theorem minElem_lt_of_mem_minusMin {X : Set ℕ} (hX : X.Infinite) {x : ℕ}
    (hx : x ∈ minusMin X) : minElem X < x :=
  lt_of_le_of_ne (minElem_le hX hx.1) (Ne.symm (mem_minusMin.mp hx).2)
/-- For an infinite set `X : Set ℕ`, `minusMin X` equals `{setNth X k | 1 ≤ k}`. -/
theorem minusMin_eq_setOf_setNth {X : Set ℕ} (hX : X.Infinite) :
    minusMin X = {x : ℕ | ∃ k : ℕ, 1 ≤ k ∧ setNth X k = x} := by
  ext x; simp only [mem_minusMin, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun ⟨k, hk, h⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := setNth_surj_of_infinite hX hx
    exact ⟨k, Nat.pos_of_ne_zero (fun h ↦ hne (h ▸ rfl)), rfl⟩
  · subst h; exact ⟨setNth_mem hX k, fun heq ↦ by have := (setNth_inj hX) heq; omega⟩
/-- Adding `minElem X` to `x : Finset ℕ`: `x^+ = insert (minElem X) x`. -/
noncomputable def plusMin (X : Set ℕ) (x : Finset ℕ) : Finset ℕ := insert (minElem X) x
/-- Definitional equality for `plusMin`. -/
lemma plusMin_def (X : Set ℕ) (x : Finset ℕ) : plusMin X x = insert (minElem X) x := by rfl
/-- Membership characterization for `plusMin`. -/
@[simp, grind =] lemma mem_plusMin {X : Set ℕ} {x : Finset ℕ} {a : ℕ} :
    a ∈ plusMin X x ↔ a = minElem X ∨ a ∈ x := Finset.mem_insert
/-- `minElem X` always belongs to `plusMin X x`. -/
theorem minElem_mem_plusMin (X : Set ℕ) (x : Finset ℕ) : minElem X ∈ plusMin X x :=
  Finset.mem_insert_self _ _
/-- `x` is a subset of `plusMin X x`. -/
theorem subset_plusMin (X : Set ℕ) (x : Finset ℕ) : x ⊆ plusMin X x := Finset.subset_insert _ _
/-- Monotonicity of `plusMin X` under inclusion. -/
theorem plusMin_mono {X : Set ℕ} {x y : Finset ℕ} (hxy : x ⊆ y) :
    plusMin X x ⊆ plusMin X y := Finset.insert_subset_insert (minElem X) hxy
/-- `plusMin X` distributes over union. -/
theorem plusMin_union (X : Set ℕ) (x y : Finset ℕ) :
    plusMin X (x ∪ y) = plusMin X x ∪ plusMin X y := by ext a; simp [mem_plusMin]; tauto
/-- If `(x : Set ℕ) ⊆ X` and `X.Infinite`, then `(plusMin X x : Set ℕ) ⊆ X`. -/
theorem plusMin_subset_of_subset {X : Set ℕ} (hX : X.Infinite) {x : Finset ℕ}
    (hx : (x : Set ℕ) ⊆ X) : (plusMin X x : Set ℕ) ⊆ X := fun _ ha ↦
  (Finset.mem_insert.mp (Finset.mem_coe.mp ha)).elim (fun h ↦ h ▸ minElem_mem hX) (fun h ↦ hx h)
/-- Adding `minElem X` to an arbitrary set `S : Set ℕ`: `S^+ = insert (minElem X) S`. -/
noncomputable def setPlusMin (X S : Set ℕ) : Set ℕ := insert (minElem X) S
/-- Definitional equality for `setPlusMin`. -/
lemma setPlusMin_def (X S : Set ℕ) : setPlusMin X S = insert (minElem X) S := by rfl
/-- Membership characterization for `setPlusMin`. -/
@[simp, grind =] lemma mem_setPlusMin {X S : Set ℕ} {a : ℕ} :
    a ∈ setPlusMin X S ↔ a = minElem X ∨ a ∈ S := Set.mem_insert_iff
/-- `minElem X` always belongs to `setPlusMin X S`. -/
theorem minElem_mem_setPlusMin (X S : Set ℕ) : minElem X ∈ setPlusMin X S := Set.mem_insert _ _
/-- `S` is a subset of `setPlusMin X S`. -/
theorem subset_setPlusMin (X S : Set ℕ) : S ⊆ setPlusMin X S := Set.subset_insert _ _
/-- Monotonicity of `setPlusMin X` under set inclusion. -/
theorem setPlusMin_mono {X A B : Set ℕ} (hAB : A ⊆ B) : setPlusMin X A ⊆ setPlusMin X B :=
  Set.insert_subset_insert hAB
/-- Coercion compatibility between `plusMin` and `setPlusMin`. -/
@[simp] theorem coe_plusMin (X : Set ℕ) (x : Finset ℕ) :
    ((plusMin X x : Finset ℕ) : Set ℕ) = setPlusMin X (x : Set ℕ) := by
  simp [plusMin, setPlusMin]
/-- Largest element of `plusMin X x` strictly less than `b`, defaulting to `minElem X`. -/
noncomputable def maxLtPlusMin (X : Set ℕ) (x : Finset ℕ) (b : ℕ) : ℕ :=
  if h : ((plusMin X x).filter (· < b)).Nonempty then ((plusMin X x).filter (· < b)).max' h
  else minElem X
/-- Definitional equality for `maxLtPlusMin`. -/
lemma maxLtPlusMin_def (X : Set ℕ) (x : Finset ℕ) (b : ℕ) : maxLtPlusMin X x b =
    if h : ((plusMin X x).filter (· < b)).Nonempty then ((plusMin X x).filter (· < b)).max' h
    else minElem X := by rfl
/-- When `minElem X < b`, `(plusMin X x).filter (· < b)` is nonempty. -/
theorem filter_lt_plusMin_nonempty {X : Set ℕ} {x : Finset ℕ} {b : ℕ} (hb : minElem X < b) :
    ((plusMin X x).filter (· < b)).Nonempty :=
  ⟨minElem X, Finset.mem_filter.mpr ⟨minElem_mem_plusMin X x, hb⟩⟩
/-- When `minElem X ≤ b`, `(plusMin X x).filter (· ≤ b)` is nonempty. -/
theorem filter_le_plusMin_nonempty {X : Set ℕ} {x : Finset ℕ} {b : ℕ} (hb : minElem X ≤ b) :
    ((plusMin X x).filter (· ≤ b)).Nonempty :=
  ⟨minElem X, Finset.mem_filter.mpr ⟨minElem_mem_plusMin X x, hb⟩⟩
/-- `maxLtPlusMin X x b` always belongs to `plusMin X x`. -/
theorem maxLtPlusMin_mem (X : Set ℕ) (x : Finset ℕ) (b : ℕ) :
    maxLtPlusMin X x b ∈ plusMin X x := by
  unfold maxLtPlusMin; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact minElem_mem_plusMin X x
/-- When `minElem X < b`, `maxLtPlusMin X x b < b`. -/
theorem maxLtPlusMin_lt {X : Set ℕ} {x : Finset ℕ} {b : ℕ} (hb : minElem X < b) :
    maxLtPlusMin X x b < b := by
  have hne := filter_lt_plusMin_nonempty (x := x) hb
  rw [maxLtPlusMin_def, dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
/-- Every element of `plusMin X x` strictly below `b` is at most `maxLtPlusMin X x b`. -/
theorem le_maxLtPlusMin {X : Set ℕ} {x : Finset ℕ} {a b : ℕ} (ha : a ∈ plusMin X x)
    (hab : a < b) : a ≤ maxLtPlusMin X x b := by
  have hne : ((plusMin X x).filter (· < b)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
  rw [maxLtPlusMin_def, dite_eq_left hne]
  exact Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha, hab⟩)
/-- Characterization of `maxLtPlusMin X x b = a` when `minElem X < b`. -/
theorem maxLtPlusMin_eq_iff {X : Set ℕ} {x : Finset ℕ} {a b : ℕ} (hb : minElem X < b) :
    maxLtPlusMin X x b = a ↔ a ∈ plusMin X x ∧ a < b ∧ ∀ u ∈ plusMin X x, u < b → u ≤ a :=
  ⟨fun h ↦ h ▸ ⟨maxLtPlusMin_mem X x b, maxLtPlusMin_lt hb, fun _ hu hub ↦ le_maxLtPlusMin hu hub⟩,
   fun ⟨ha, hab, hmax⟩ ↦ le_antisymm (hmax _ (maxLtPlusMin_mem X x b) (maxLtPlusMin_lt hb))
     (le_maxLtPlusMin ha hab)⟩
/-- Set distance `setDist X u v = |(Set.Iio u ∆ Set.Iio v) ∩ X|`. -/
noncomputable def setDist (X : Set ℕ) (u v : ℕ) : ℕ :=
  ((symmDiff (Set.Iio u) (Set.Iio v)) ∩ X).ncard
/-- Definitional equality for `setDist`. -/
lemma setDist_def (X : Set ℕ) (u v : ℕ) :
    setDist X u v = ((symmDiff (Set.Iio u) (Set.Iio v)) ∩ X).ncard := by rfl
/-- `setDist X u u = 0`. -/
@[simp] theorem setDist_self (X : Set ℕ) (u : ℕ) : setDist X u u = 0 := by simp [setDist]
/-- Symmetry of `setDist`. -/
theorem setDist_comm (X : Set ℕ) (u v : ℕ) : setDist X u v = setDist X v u := by
  simp only [setDist, symmDiff_comm]
private lemma finite_Ico_inter (X : Set ℕ) (u v : ℕ) : (Set.Ico u v ∩ X).Finite :=
  (Set.finite_Iio v).subset (fun _ h ↦ h.1.2)
/-- Formula for `setDist X u v` when `u ≤ v`. -/
theorem setDist_of_le {X : Set ℕ} {u v : ℕ} (huv : u ≤ v) :
    setDist X u v = (Set.Ico u v ∩ X).ncard := by
  rw [setDist_def, show symmDiff (Set.Iio u) (Set.Iio v) = Set.Ico u v by
    ext; simp only [Set.mem_symmDiff, Set.mem_Iio, Set.mem_Ico]; omega]
/-- Additivity of `setDist` along an ordered triple `u ≤ v ≤ w`. -/
theorem setDist_add_of_le {X : Set ℕ} {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    setDist X u w = setDist X u v + setDist X v w := by
  rw [setDist_of_le (huv.trans hvw), setDist_of_le huv, setDist_of_le hvw]
  have hun : Set.Ico u w ∩ X = (Set.Ico u v ∩ X) ∪ (Set.Ico v w ∩ X) := by
    ext a; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]; constructor
    · rintro ⟨⟨h1, h2⟩, hX⟩; exact (lt_or_ge a v).elim (fun h ↦ Or.inl ⟨⟨h1, h⟩, hX⟩)
        (fun h ↦ Or.inr ⟨⟨h, h2⟩, hX⟩)
    · rintro (⟨⟨_, _⟩, hX⟩ | ⟨⟨_, _⟩, hX⟩) <;> exact ⟨⟨by omega, by omega⟩, hX⟩
  have hdj : Disjoint (Set.Ico u v ∩ X) (Set.Ico v w ∩ X) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_inter_iff, Set.mem_Ico] at h1 h2; omega
  rw [hun, Set.ncard_union_eq hdj (finite_Ico_inter X u v) (finite_Ico_inter X v w)]
/-- Monotonicity of `setDist` under interval inclusion `[u₂, v₂] ⊆ [u₁, v₁]`. -/
theorem setDist_le_of_le_of_le {X : Set ℕ} {u₁ u₂ v₂ v₁ : ℕ} (hu : u₁ ≤ u₂) (huv : u₂ ≤ v₂)
    (hv : v₂ ≤ v₁) : setDist X u₂ v₂ ≤ setDist X u₁ v₁ := by
  rw [setDist_of_le huv, setDist_of_le (hu.trans (huv.trans hv))]
  exact Set.ncard_le_ncard (fun _ ⟨⟨h1, h2⟩, hX⟩ ↦ ⟨⟨hu.trans h1, h2.trans_le hv⟩, hX⟩)
    (finite_Ico_inter X u₁ v₁)
/-- Triangle inequality for `setDist` for arbitrary `u v w : ℕ`. -/
theorem setDist_triangle (X : Set ℕ) (u v w : ℕ) :
    setDist X u w ≤ setDist X u v + setDist X v w := by
  rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv
  · exact (setDist_add_of_le huv hvw).le
  · rcases le_total u w with huw | hwu
    · exact (setDist_le_of_le_of_le le_rfl huw hwv).trans (Nat.le_add_right _ _)
    · rw [setDist_comm X u w, setDist_comm X v w]
      exact (setDist_le_of_le_of_le le_rfl hwu huv).trans (Nat.le_add_left _ _)
  · rcases le_total u w with huw | hwu
    · exact (setDist_le_of_le_of_le hvu huw le_rfl).trans (Nat.le_add_left _ _)
    · rw [setDist_comm X u w, setDist_comm X u v]
      exact (setDist_le_of_le_of_le hvw hwu le_rfl).trans (Nat.le_add_right _ _)
  · rw [setDist_comm X u w, setDist_comm X u v, setDist_comm X v w, Nat.add_comm]
    exact (setDist_add_of_le hwv hvu).le
/-- Exact formula for `setDist` on `setNth X` when `X` is infinite. -/
theorem setDist_setNth {X : Set ℕ} (hX : X.Infinite) (a b : ℕ) :
    setDist X (setNth X a) (setNth X b) = Int.natAbs ((a : ℤ) - b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [setDist_comm, this b a (le_of_not_ge hab), show (a : ℤ) - b = -((b : ℤ) - a) by omega,
      Int.natAbs_neg]
  have h0 : ∀ x, setDist X 0 x = (X ∩ Set.Iio x).ncard := fun x ↦ by
    rw [setDist_of_le (Nat.zero_le x)]; congr 1; ext; simp [and_comm]
  have hadd := setDist_add_of_le (X := X) (Nat.zero_le (setNth X a)) ((setNth_le_iff_le hX).mpr hab)
  rw [h0, h0, ncard_inter_Iio_setNth hX b, ncard_inter_Iio_setNth hX a] at hadd; omega
/-- If `u ∈ X` and `u < v`, then `0 < setDist X u v`. -/
theorem setDist_pos_of_lt {X : Set ℕ} {u v : ℕ} (hu : u ∈ X) (huv : u < v) : 0 < setDist X u v :=
  (setDist_of_le huv.le) ▸ (Set.ncard_pos (finite_Ico_inter X u v)).mpr ⟨u, ⟨le_rfl, huv⟩, hu⟩
/-- On `X`, `setDist X u v = 0 ↔ u = v`. -/
theorem setDist_eq_zero_iff {X : Set ℕ} {u v : ℕ} (hu : u ∈ X) (hv : v ∈ X) :
    setDist X u v = 0 ↔ u = v := ⟨fun h0 ↦ by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact absurd h0 (setDist_pos_of_lt hu huv).ne'
  · rfl
  · rw [setDist_comm] at h0; exact absurd h0 (setDist_pos_of_lt hv hvu).ne',
  fun h ↦ h ▸ setDist_self X u⟩
/-- Sparsity `sparsity X x` of `x : Finset ℕ` in `WithTop ℕ`, equal to `⊤` when `x = ∅`. -/
noncomputable def sparsity (X : Set ℕ) (x : Finset ℕ) : WithTop ℕ :=
  (plusMin X x).offDiag.inf (fun p ↦ (setDist X p.1 p.2 : WithTop ℕ))
/-- Definitional equality for `sparsity`. -/
lemma sparsity_def (X : Set ℕ) (x : Finset ℕ) :
    sparsity X x = (plusMin X x).offDiag.inf (fun p ↦ (setDist X p.1 p.2 : WithTop ℕ)) := by rfl
/-- Sparsity of the empty set is `⊤`. -/
@[simp] theorem sparsity_empty (X : Set ℕ) : sparsity X ∅ = ⊤ := by simp [sparsity, plusMin]
/-- Lower-bound characterization for `sparsity`. -/
theorem sparsity_ge_coe_iff {X : Set ℕ} {x : Finset ℕ} {m : ℕ} : (m : WithTop ℕ) ≤ sparsity X x ↔
    ∀ u ∈ plusMin X x, ∀ v ∈ plusMin X x, u ≠ v → m ≤ setDist X u v := by
  rw [sparsity_def, Finset.le_inf_iff]; simp only [Finset.mem_offDiag, Prod.forall]
  exact ⟨fun h u hu v hv hne ↦ WithTop.coe_le_coe.mp (h u v ⟨hu, hv, hne⟩),
    fun h u v ⟨hu, hv, hne⟩ ↦ WithTop.coe_le_coe.mpr (h u hu v hv hne)⟩
/-- Ordered version of `sparsity_ge_coe_iff`. -/
theorem sparsity_ge_coe_iff_of_lt {X : Set ℕ} {x : Finset ℕ} {m : ℕ} :
    (m : WithTop ℕ) ≤ sparsity X x ↔
      ∀ u ∈ plusMin X x, ∀ v ∈ plusMin X x, u < v → m ≤ setDist X u v := by
  rw [sparsity_ge_coe_iff]
  refine ⟨fun h u hu v hv huv ↦ h u hu v hv huv.ne, fun h u hu v hv hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact h u hu v hv h1
  · rw [setDist_comm]; exact h v hv u hu h2
/-- Extracting a `setDist` lower bound from `(m : WithTop ℕ) ≤ sparsity X x`. -/
theorem le_setDist_of_le_sparsity {X : Set ℕ} {x : Finset ℕ} {m : ℕ}
    (hm : (m : WithTop ℕ) ≤ sparsity X x) {u v : ℕ} (hu : u ∈ plusMin X x) (hv : v ∈ plusMin X x)
    (hne : u ≠ v) : m ≤ setDist X u v := sparsity_ge_coe_iff.mp hm u hu v hv hne
/-- Antitonicity of `sparsity` under inclusion: `x ⊆ y → sparsity X y ≤ sparsity X x`. -/
theorem sparsity_anti {X : Set ℕ} {x y : Finset ℕ} (hxy : x ⊆ y) :
    sparsity X y ≤ sparsity X x := Finset.inf_mono fun p hp ↦ by
  simp only [Finset.mem_offDiag] at hp ⊢
  exact ⟨plusMin_mono hxy hp.1, plusMin_mono hxy hp.2.1, hp.2.2⟩
/-- Sparsity `setSparsity X S` of an arbitrary set `S : Set ℕ` in `WithTop ℕ`: infimum of
`setDist X u v` over distinct `u, v ∈ setPlusMin X S` (equal to `⊤` when `S = ∅`). -/
noncomputable def setSparsity (X S : Set ℕ) : WithTop ℕ :=
  ⨅ u ∈ setPlusMin X S, ⨅ v ∈ setPlusMin X S, ⨅ (_ : u ≠ v), (setDist X u v : WithTop ℕ)
/-- Definitional equality for `setSparsity`. -/
lemma setSparsity_def (X S : Set ℕ) : setSparsity X S =
    ⨅ u ∈ setPlusMin X S, ⨅ v ∈ setPlusMin X S, ⨅ (_ : u ≠ v), (setDist X u v : WithTop ℕ) := by
  rfl
/-- Sparsity of the empty set `∅ : Set ℕ` is `⊤`. -/
@[simp] theorem setSparsity_empty (X : Set ℕ) : setSparsity X ∅ = ⊤ := by
  simp [setSparsity, setPlusMin]
/-- Lower-bound characterization for `setSparsity` against an arbitrary `w : WithTop ℕ`. -/
theorem le_setSparsity_iff {X S : Set ℕ} {w : WithTop ℕ} :
    w ≤ setSparsity X S ↔
      ∀ u ∈ setPlusMin X S, ∀ v ∈ setPlusMin X S, u ≠ v → w ≤ (setDist X u v : WithTop ℕ) := by
  simp [setSparsity]
/-- Lower-bound characterization for `setSparsity` against a natural number `m : ℕ`. -/
theorem setSparsity_ge_coe_iff {X S : Set ℕ} {m : ℕ} :
    (m : WithTop ℕ) ≤ setSparsity X S ↔
      ∀ u ∈ setPlusMin X S, ∀ v ∈ setPlusMin X S, u ≠ v → m ≤ setDist X u v := by
  rw [le_setSparsity_iff]
  exact ⟨fun h u hu v hv hne ↦ WithTop.coe_le_coe.mp (h u hu v hv hne),
    fun h u hu v hv hne ↦ WithTop.coe_le_coe.mpr (h u hu v hv hne)⟩
/-- Ordered lower-bound characterization for `setSparsity`. -/
theorem setSparsity_ge_coe_iff_of_lt {X S : Set ℕ} {m : ℕ} :
    (m : WithTop ℕ) ≤ setSparsity X S ↔
      ∀ u ∈ setPlusMin X S, ∀ v ∈ setPlusMin X S, u < v → m ≤ setDist X u v := by
  rw [setSparsity_ge_coe_iff]
  refine ⟨fun h u hu v hv huv ↦ h u hu v hv huv.ne, fun h u hu v hv hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact h u hu v hv h1
  · rw [setDist_comm]; exact h v hv u hu h2
/-- Compatibility between `sparsity` on `Finset ℕ` and `setSparsity` on `Set ℕ`. -/
theorem sparsity_eq_setSparsity (X : Set ℕ) (x : Finset ℕ) :
    sparsity X x = setSparsity X (x : Set ℕ) := by
  refine eq_of_forall_le_iff fun w ↦ ?_
  rw [sparsity_def, Finset.le_inf_iff, le_setSparsity_iff]
  simp only [Finset.mem_offDiag, Prod.forall, ← coe_plusMin, Finset.mem_coe]
  exact ⟨fun h u hu v hv hne ↦ h u v ⟨hu, hv, hne⟩,
    fun h u v ⟨hu, hv, hne⟩ ↦ h u hu v hv hne⟩
/-- Antitonicity of `setSparsity` under arbitrary set inclusion:
`A ⊆ B → setSparsity X B ≤ setSparsity X A`. -/
theorem setSparsity_anti {X A B : Set ℕ} (hAB : A ⊆ B) :
    setSparsity X B ≤ setSparsity X A := by
  rw [le_setSparsity_iff]
  intro u hu v hv hne
  exact (le_setSparsity_iff.mp le_rfl) u (setPlusMin_mono hAB hu) v (setPlusMin_mono hAB hv) hne
/-- Gap radius `gapRadius X x y = max_{b ∈ y \ x} setDist X (maxLtPlusMin X x b) b`. -/
noncomputable def gapRadius (X : Set ℕ) (x y : Finset ℕ) : ℕ :=
  (y \ x).sup (fun b ↦ setDist X (maxLtPlusMin X x b) b)
/-- Definitional equality for `gapRadius`. -/
lemma gapRadius_def (X : Set ℕ) (x y : Finset ℕ) :
    gapRadius X x y = (y \ x).sup (fun b ↦ setDist X (maxLtPlusMin X x b) b) := by rfl
/-- When `y ⊆ x`, `gapRadius X x y = 0`. -/
theorem gapRadius_eq_zero_of_subset {X : Set ℕ} {x y : Finset ℕ} (hyx : y ⊆ x) :
    gapRadius X x y = 0 := by
  rw [gapRadius_def, Finset.sdiff_eq_empty_iff_subset.mpr hyx, Finset.sup_empty]; rfl
/-- Upper-bound characterization for `gapRadius`. -/
theorem gapRadius_le_iff {X : Set ℕ} {x y : Finset ℕ} {m : ℕ} :
    gapRadius X x y ≤ m ↔ ∀ b ∈ y \ x, setDist X (maxLtPlusMin X x b) b ≤ m := by
  rw [gapRadius_def, Finset.sup_le_iff]
/-- Every `b ∈ y \ x` satisfies `setDist X (maxLtPlusMin X x b) b ≤ gapRadius X x y`. -/
theorem setDist_maxLtPlusMin_le_gapRadius {X : Set ℕ} {x y : Finset ℕ} {b : ℕ} (hb : b ∈ y)
    (hbx : b ∉ x) : setDist X (maxLtPlusMin X x b) b ≤ gapRadius X x y :=
  Finset.le_sup (f := fun b ↦ setDist X (maxLtPlusMin X x b) b) (Finset.mem_sdiff.mpr ⟨hb, hbx⟩)
/-- Equivalent $\max$-$\min$ characterization of `gapRadius`: for infinite `X` and
`(y : Set ℕ) ⊆ minusMin X`, `gapRadius X x y` equals the maximum over `b ∈ y` of the minimum of
`setDist X a b` over `a ∈ plusMin X x` with `a ≤ b`. -/
theorem gapRadius_eq_sup_inf' {X : Set ℕ} (hX : X.Infinite) (x : Finset ℕ) {y : Finset ℕ}
    (hy : (y : Set ℕ) ⊆ minusMin X) :
    gapRadius X x y = y.attach.sup (fun b ↦
      ((plusMin X x).filter (· ≤ b.1)).inf'
        (filter_le_plusMin_nonempty (minElem_lt_of_mem_minusMin hX (hy b.2)).le)
        (fun a ↦ setDist X a b.1)) := by
  have hterm : ∀ (b : ℕ) (hb : b ∈ y),
      ((plusMin X x).filter (· ≤ b)).inf'
        (filter_le_plusMin_nonempty (minElem_lt_of_mem_minusMin hX (hy hb)).le)
        (fun a ↦ setDist X a b) =
      if b ∈ x then 0 else setDist X (maxLtPlusMin X x b) b := fun b hb ↦ by
    have hmb : minElem X < b := minElem_lt_of_mem_minusMin hX (hy hb)
    let S := (plusMin X x).filter (· ≤ b)
    split_ifs with hbx
    · have hmem : b ∈ S := Finset.mem_filter.mpr ⟨subset_plusMin X x hbx, le_rfl⟩
      exact le_antisymm
        ((Finset.inf'_le (f := fun a ↦ setDist X a b) hmem).trans_eq (setDist_self X b))
        (Nat.zero_le _)
    · refine le_antisymm ?_ ?_
      · have hmem : maxLtPlusMin X x b ∈ S :=
          Finset.mem_filter.mpr ⟨maxLtPlusMin_mem X x b, (maxLtPlusMin_lt hmb).le⟩
        exact Finset.inf'_le (f := fun a ↦ setDist X a b) hmem
      · rw [Finset.le_inf'_iff]
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_mem, hab⟩
        have hab_lt : a < b := lt_of_le_of_ne hab fun hEq ↦ by
          subst hEq
          rcases mem_plusMin.mp ha_mem with ha0 | hax
          · exact hmb.ne ha0.symm
          · exact hbx hax
        exact setDist_le_of_le_of_le (le_maxLtPlusMin ha_mem hab_lt)
          (maxLtPlusMin_lt hmb).le le_rfl
  refine le_antisymm ?_ ?_
  · rw [gapRadius_le_iff]
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hby, hbx⟩
    have hle := Finset.le_sup
      (f := fun b : {u // u ∈ y} ↦
        ((plusMin X x).filter (· ≤ b.1)).inf'
          (filter_le_plusMin_nonempty (minElem_lt_of_mem_minusMin hX (hy b.2)).le)
          (fun a ↦ setDist X a b.1))
      (Finset.mem_attach y ⟨b, hby⟩)
    dsimp only at hle
    rwa [hterm b hby, ite_eq_right hbx] at hle
  · rw [Finset.sup_le_iff]
    rintro ⟨b, hby⟩ -
    dsimp only
    rw [hterm b hby]
    split_ifs with hbx
    · exact Nat.zero_le _
    · exact setDist_maxLtPlusMin_le_gapRadius hby hbx
/-- Monotonicity of `gapRadius` in its second set argument. -/
theorem gapRadius_mono {X : Set ℕ} {x y z : Finset ℕ} (hyz : y ⊆ z) :
    gapRadius X x y ≤ gapRadius X x z :=
  Finset.sup_mono (Finset.sdiff_subset_sdiff hyz Finset.Subset.rfl)
/-- Triangle inequality for `gapRadius` when `(z : Set ℕ) ⊆ minusMin X`. -/
theorem gapRadius_triangle {X : Set ℕ} (hX : X.Infinite) {x y z : Finset ℕ}
    (hz : (z : Set ℕ) ⊆ minusMin X) : gapRadius X x z ≤ gapRadius X x y + gapRadius X y z := by
  rw [gapRadius_le_iff]; intro c hc; rcases Finset.mem_sdiff.mp hc with ⟨hcz, hcx⟩
  have hmc := minElem_lt_of_mem_minusMin hX (hz hcz); let a := maxLtPlusMin X x c
  have ha_mem := maxLtPlusMin_mem X x c; have hac := maxLtPlusMin_lt (x := x) hmc
  by_cases hcy : c ∈ y
  · exact (setDist_maxLtPlusMin_le_gapRadius hcy hcx).trans (Nat.le_add_right _ _)
  · let b := maxLtPlusMin X y c; have hb_mem := maxLtPlusMin_mem X y c
    have hbc := maxLtPlusMin_lt (x := y) hmc
    have hbc_le := setDist_maxLtPlusMin_le_gapRadius (X := X) (x := y) hcz hcy
    rcases le_or_gt b a with hba | hab
    · exact (setDist_le_of_le_of_le hba hac.le le_rfl).trans (hbc_le.trans (Nat.le_add_left _ _))
    · have hmb : minElem X < b := lt_of_le_of_lt (le_maxLtPlusMin (minElem_mem_plusMin X x) hmc) hab
      have hby : b ∈ y := (mem_plusMin.mp hb_mem).elim (fun h ↦ absurd (h ▸ hmb) (lt_irrefl _)) id
      have hbx : b ∉ x :=
        fun h ↦ absurd (le_maxLtPlusMin (subset_plusMin X x h) hbc) (not_le_of_gt hab)
      have ha_eq : maxLtPlusMin X x b = a := (maxLtPlusMin_eq_iff hmb).mpr
        ⟨ha_mem, hab, fun _ hu hub ↦ le_maxLtPlusMin hu (hub.trans hbc)⟩
      rw [setDist_add_of_le hab.le hbc.le]
      exact Nat.add_le_add (ha_eq ▸ setDist_maxLtPlusMin_le_gapRadius hby hbx) hbc_le

end MetricAndStabilizers

/-! ### 2. Arrow Relations and Order-Preserving Partial Maps -/

section ArrowRelations

/-- Arrow relation `RelArrowPQ X n p q x y` (`x →_{p q} y`). -/
def RelArrowPQ (X : Set ℕ) (n : ℕ) (p q x y : Finset ℕ) : Prop :=
  ∃ z ∈ Finset.kSubsets X (2 * n), p.image (finsetNth z) = x ∧ q.image (finsetNth z) = y
/-- Definitional equality for `RelArrowPQ`. -/
lemma relArrowPQ_def (X : Set ℕ) (n : ℕ) (p q x y : Finset ℕ) : RelArrowPQ X n p q x y =
    (∃ z ∈ Finset.kSubsets X (2 * n), p.image (finsetNth z) = x ∧ q.image (finsetNth z) = y) :=
  by rfl
/-- Characterization for `RelArrowPQ`. -/
@[simp, grind =] lemma relArrowPQ_iff {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ} :
    RelArrowPQ X n p q x y ↔
      ∃ z ∈ Finset.kSubsets X (2 * n), p.image (finsetNth z) = x ∧ q.image (finsetNth z) = y :=
  by rfl
/-- Symmetry of `RelArrowPQ` upon swapping `p, q` and `x, y`. -/
theorem relArrowPQ_symm {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ}
    (h : RelArrowPQ X n p q x y) : RelArrowPQ X n q p y x :=
  let ⟨z, hz, hpx, hqy⟩ := h; ⟨z, hz, hqy, hpx⟩
/-- Symmetry equivalence for `RelArrowPQ`. -/
theorem relArrowPQ_comm {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ} :
    RelArrowPQ X n p q x y ↔ RelArrowPQ X n q p y x := ⟨relArrowPQ_symm, relArrowPQ_symm⟩
/-- Both endpoints of `RelArrowPQ X n p q x y` belong to `Finset.kSubsets X n`. -/
theorem endpoints_mem_kSubsets_of_relArrowPQ {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (h : RelArrowPQ X n p q x y) :
    x ∈ Finset.kSubsets X n ∧ y ∈ Finset.kSubsets X n := by
  obtain ⟨z, hz, rfl, rfl⟩ := h; rw [Finset.mem_kSubsets] at hp hq hz
  have mk : ∀ {u : Finset ℕ}, (u : Set ℕ) ⊆ Set.Iio (2 * n) → u.card = n →
      u.image (finsetNth z) ∈ Finset.kSubsets X n := fun {u} hu huc ↦ Finset.mem_kSubsets.mpr
    ⟨fun _ ha ↦ let ⟨_, hk, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      he ▸ hz.1 (finsetNth_mem (hz.2 ▸ hu hk)), by rw [card_image_finsetNth (hz.2 ▸ hu), huc]⟩
  exact ⟨mk hp.1 hp.2, mk hq.1 hq.2⟩

/-- Induced `Q`-equivalence relation `RelEquivQ X n P Q x y` (`x ↔_Q y`). -/
def RelEquivQ (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (x y : Finset ℕ) : Prop :=
  ∃ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
  ∃ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, Q ⊆ QSet n P p q ∧ RelArrowPQ X n p q x y
/-- Definitional equality for `RelEquivQ`. -/
lemma relEquivQ_def (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (x y : Finset ℕ) : RelEquivQ X n P Q x y = (∃ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ∃ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, Q ⊆ QSet n P p q ∧ RelArrowPQ X n p q x y) :=
  by rfl
/-- Characterization for `RelEquivQ`. -/
lemma relEquivQ_iff {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {x y : Finset ℕ} : RelEquivQ X n P Q x y ↔ ∃ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ∃ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, Q ⊆ QSet n P p q ∧ RelArrowPQ X n p q x y :=
  by rfl
/-- Symmetry of `RelEquivQ`. -/
theorem relEquivQ_symm {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {x y : Finset ℕ} (h : RelEquivQ X n P Q x y) : RelEquivQ X n P Q y x := by
  obtain ⟨p, hp, q, hq, hQ, hrel⟩ := h
  exact ⟨q, hq, p, hp, (QSet_comm n P p q) ▸ hQ, relArrowPQ_symm hrel⟩
/-- Symmetry equivalence for `RelEquivQ`. -/
theorem relEquivQ_comm {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {x y : Finset ℕ} :
    RelEquivQ X n P Q x y ↔ RelEquivQ X n P Q y x := ⟨relEquivQ_symm, relEquivQ_symm⟩
/-- Both endpoints of `RelEquivQ X n P Q x y` lie in `Finset.kSubsets X n`. -/
theorem endpoints_mem_kSubsets_of_relEquivQ {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} {x y : Finset ℕ} (h : RelEquivQ X n P Q x y) :
    x ∈ Finset.kSubsets X n ∧ y ∈ Finset.kSubsets X n := by
  obtain ⟨p, hp, q, hq, _, hrel⟩ := h; exact endpoints_mem_kSubsets_of_relArrowPQ hp hq hrel
/-- When `X` is infinite, `Q ∈ canonPartition n P`, and `Finset.kSubsets X (2 * n) ⊆ Q`,
`RelEquivQ X n P Q x y` coincides with `partEquiv P x y` on `Finset.kSubsets X n`. -/
theorem relEquivQ_iff_partEquiv {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} (hX : X.Infinite) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x y : Finset ℕ}
    (hx : x ∈ Finset.kSubsets X n) (hy : y ∈ Finset.kSubsets X n) :
    RelEquivQ X n P Q x y ↔ partEquiv P x y := by
  classical
  refine ⟨fun ⟨p, _, q, _, hQsub, z, hz, hpx, hqy⟩ ↦ hpx ▸ hqy ▸ (hQsub (hXQ hz)).2, fun heq ↦ ?_⟩
  rw [Finset.mem_kSubsets] at hx hy
  have hcard_le : (x ∪ y).card ≤ 2 * n :=
    (Finset.card_union_le x y).trans_eq (by rw [hx.2, hy.2, two_mul])
  obtain ⟨w, hwmem⟩ :=
    Finset.nonempty_kSubsets (hX.sdiff (x ∪ y).finite_toSet) (2 * n - (x ∪ y).card)
  obtain ⟨hwsub, hwcard⟩ := Finset.mem_kSubsets.mp hwmem
  have hdisj : Disjoint (x ∪ y) w :=
    Finset.disjoint_left.mpr fun _ ha haw ↦ (hwsub haw).2 (Finset.mem_coe.mpr ha)
  let z := (x ∪ y) ∪ w
  have hz_card : z.card = 2 * n := by rw [Finset.card_union_of_disjoint hdisj, hwcard]; omega
  have hz_mem : z ∈ Finset.kSubsets X (2 * n) := Finset.mem_kSubsets.mpr ⟨fun a ha ↦
    (Finset.mem_union.mp (Finset.mem_coe.mp ha)).elim
      (fun h ↦ (Finset.mem_union.mp h).elim (fun h1 ↦ hx.1 h1) (fun h2 ↦ hy.1 h2))
      (fun h ↦ (hwsub h).1), hz_card⟩
  let rank : ℕ → ℕ := fun a ↦ (z.filter (· < a)).card
  have hrank_inj : Set.InjOn rank (z : Set ℕ) := fun a ha b hb hab ↦ by
    dsimp [rank] at hab; rw [← finsetNth_card_filter_lt ha, ← finsetNth_card_filter_lt hb, hab]
  have mk_mem : ∀ {u : Finset ℕ}, u ⊆ z → u.card = n →
      u.image rank ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
      (u.image rank).image (finsetNth z) = u := fun {u} huz huc ↦ by
    refine ⟨Finset.mem_kSubsets.mpr ⟨fun k hk ↦ ?_, ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hk) with ⟨a, ha, rfl⟩
      simpa only [Set.mem_Iio, ← hz_card] using card_filter_lt_lt_card (huz ha)
    · rw [Finset.card_image_of_injOn (hrank_inj.mono (Finset.coe_subset.mpr huz)), huc]
    · ext a; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, he⟩ ↦ he ▸ (finsetNth_card_filter_lt (huz hb)).symm ▸ hb,
        fun ha ↦ ⟨rank a, ⟨a, ha, rfl⟩, finsetNth_card_filter_lt (huz ha)⟩⟩
  obtain ⟨hp_mem, hp_img⟩ := mk_mem (Finset.subset_union_left.trans Finset.subset_union_left) hx.2
  obtain ⟨hq_mem, hq_img⟩ := mk_mem (Finset.subset_union_right.trans Finset.subset_union_left) hy.2
  obtain ⟨_, S, rfl⟩ := mem_canonPartition_iff.mp hQ
  have hStrue : S (x.image rank, y.image rank) = true :=
    ((mem_atomPiece_iff.mp (hXQ hz_mem)).2 _ hp_mem _ hq_mem).mpr
      ⟨Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, hz_card⟩, by rwa [hp_img, hq_img]⟩
  exact ⟨_, hp_mem, _, hq_mem, fun w hw ↦
    ((mem_atomPiece_iff.mp hw).2 _ hp_mem _ hq_mem).mp hStrue, z, hz_mem, hp_img, hq_img⟩
/-- Reflexivity of `RelEquivQ` on `Finset.kSubsets X n` under standing hypotheses. -/
theorem relEquivQ_refl {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hX : X.Infinite)
    (hQ : Q ∈ canonPartition n P) (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x : Finset ℕ}
    (hx : x ∈ Finset.kSubsets X n) : RelEquivQ X n P Q x x :=
  (relEquivQ_iff_partEquiv hX hQ hXQ hx hx).mpr
    (hP.partEquiv_refl (Finset.kSubsets_mono (Set.subset_univ X) hx))
/-- Transitivity of `RelEquivQ` on `Finset.kSubsets X n` under standing hypotheses. -/
theorem relEquivQ_trans {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hX : X.Infinite)
    (hQ : Q ∈ canonPartition n P) (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x y z : Finset ℕ}
    (hxy : RelEquivQ X n P Q x y) (hyz : RelEquivQ X n P Q y z) : RelEquivQ X n P Q x z := by
  obtain ⟨hx, hy⟩ := endpoints_mem_kSubsets_of_relEquivQ hxy
  obtain ⟨_, hz⟩ := endpoints_mem_kSubsets_of_relEquivQ hyz
  exact (relEquivQ_iff_partEquiv hX hQ hXQ hx hz).mpr (hP.partEquiv_trans
    ((relEquivQ_iff_partEquiv hX hQ hXQ hx hy).mp hxy)
    ((relEquivQ_iff_partEquiv hX hQ hXQ hy hz).mp hyz))
/-- Index stabilization along `RelArrowPQ`. -/
theorem mem_I_pq_iff_finsetNth_eq {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (hrel : RelArrowPQ X n p q x y)
    (i : Fin n) : i ∈ I_pq n p q ↔ finsetNth x i.1 = finsetNth y i.1 := by
  obtain ⟨z, hz, rfl, rfl⟩ := hrel; rw [Finset.mem_kSubsets] at hp hq hz
  rw [finsetNth_image_finsetNth (hz.2 ▸ hp.1) (hp.2 ▸ i.2),
    finsetNth_image_finsetNth (hz.2 ▸ hq.1) (hq.2 ▸ i.2),
    finsetNth_eq_iff_eq (hz.2 ▸ hp.1 (finsetNth_mem (hp.2 ▸ i.2)))
      (hz.2 ▸ hq.1 (finsetNth_mem (hq.2 ▸ i.2))), mem_I_pq]
/-- Coordinate equality on `IQ n P Q` from `RelEquivQ X n P Q x y`. -/
theorem finsetNth_eq_of_relEquivQ {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} {x y : Finset ℕ} (hrel : RelEquivQ X n P Q x y) {i : Fin n}
    (hi : i ∈ IQ n P Q) : finsetNth x i.1 = finsetNth y i.1 := by
  obtain ⟨p, hp, q, hq, hQ, h⟩ := hrel
  exact (mem_I_pq_iff_finsetNth_eq hp hq h i).mp (IQ_subset_I_pq hp hq hQ hi)
/-- Coordinate equality on `IQ n P Q` from `partEquiv P x y`. -/
theorem finsetNth_eq_of_partEquiv {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} (hX : X.Infinite) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x y : Finset ℕ}
    (hx : x ∈ Finset.kSubsets X n) (hy : y ∈ Finset.kSubsets X n)
    (heq : partEquiv P x y) {i : Fin n} (hi : i ∈ IQ n P Q) :
    finsetNth x i.1 = finsetNth y i.1 :=
  finsetNth_eq_of_relEquivQ ((relEquivQ_iff_partEquiv hX hQ hXQ hx hy).mpr heq) hi
/-- Domain of `phiPQ`: `{i < n | finsetNth p i ∈ q}`. -/
def domPhi (n : ℕ) (p q : Finset ℕ) : Set ℕ := {i : ℕ | i < n ∧ finsetNth p i ∈ q}
/-- Definitional equality for `domPhi`. -/
lemma domPhi_def (n : ℕ) (p q : Finset ℕ) :
    domPhi n p q = {i : ℕ | i < n ∧ finsetNth p i ∈ q} := by rfl
/-- Membership characterization for `domPhi`. -/
@[simp, grind =] lemma mem_domPhi {n : ℕ} {p q : Finset ℕ} {i : ℕ} :
    i ∈ domPhi n p q ↔ i < n ∧ finsetNth p i ∈ q := by rfl
/-- Partial order-preserving index map `phiPQ p q i = (q.filter (· < finsetNth p i)).card`. -/
def phiPQ (p q : Finset ℕ) (i : ℕ) : ℕ := (q.filter (· < finsetNth p i)).card
/-- Definitional equality for `phiPQ`. -/
lemma phiPQ_def (p q : Finset ℕ) (i : ℕ) :
    phiPQ p q i = (q.filter (· < finsetNth p i)).card := by rfl
/-- Values of `phiPQ p q` on `domPhi n p q` lie strictly below `n` when `q.card = n`. -/
theorem phiPQ_lt {n : ℕ} {p q : Finset ℕ} (hq : q.card = n) {i : ℕ} (hi : i ∈ domPhi n p q) :
    phiPQ p q i < n := hq ▸ card_filter_lt_lt_card hi.2
/-- `phiPQ p q` is strictly monotone on `domPhi n p q` when `p.card = n`. -/
theorem strictMonoOn_phiPQ {n : ℕ} {p q : Finset ℕ} (hp : p.card = n) :
    StrictMonoOn (phiPQ p q) (domPhi n p q) := fun i hi j hj hij ↦
  let hlt := finsetNth_strictMono p (hp.symm ▸ hi.1) (hp.symm ▸ hj.1) hij
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ ha ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp ha; Finset.mem_filter.mpr ⟨h1, h2.trans hlt⟩,
     fun heq ↦ by
      have hm : finsetNth p i ∈ q.filter (· < finsetNth p j) := Finset.mem_filter.mpr ⟨hi.2, hlt⟩
      rw [← heq] at hm; exact (lt_irrefl _) (Finset.mem_filter.mp hm).2⟩)
/-- Characterization of `finsetNth x i = finsetNth y j` via `domPhi` and `phiPQ`. -/
theorem finsetNth_eq_iff_phiPQ {X : Set ℕ} {n : ℕ} {p q x y : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (hrel : RelArrowPQ X n p q x y)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    finsetNth x i = finsetNth y j ↔ i ∈ domPhi n p q ∧ phiPQ p q i = j := by
  obtain ⟨z, hz, rfl, rfl⟩ := hrel; rw [Finset.mem_kSubsets] at hp hq hz
  rw [finsetNth_image_finsetNth (hz.2 ▸ hp.1) (hp.2 ▸ hi),
    finsetNth_image_finsetNth (hz.2 ▸ hq.1) (hq.2 ▸ hj),
    finsetNth_eq_iff_eq (hz.2 ▸ hp.1 (finsetNth_mem (hp.2 ▸ hi)))
      (hz.2 ▸ hq.1 (finsetNth_mem (hq.2 ▸ hj))),
    finsetNth_eq_iff (hq.2 ▸ hj), mem_domPhi, phiPQ_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hi, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
/-- Characterization of `i ∈ I_pq n p q` via `domPhi` and `phiPQ`. -/
theorem mem_I_pq_iff_phiPQ {n : ℕ} {p q : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (i : Fin n) :
    i ∈ I_pq n p q ↔ i.1 ∈ domPhi n p q ∧ phiPQ p q i.1 = i.1 := by
  rw [Finset.mem_kSubsets] at hp hq
  rw [mem_I_pq, finsetNth_eq_iff (hq.2 ▸ i.2), mem_domPhi, phiPQ_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

end ArrowRelations

end Papers.arxiv_2203_10293
