module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import Papers.arxiv_2204_06853.MonomialGraph

/-!
# Graph Polynomials, Structural Isomorphisms, and Independence Calculus

This module constructs genuine graph polynomials $p(G_1, \dots, G_n)$ on `SimpleGraph` carriers
for multivariate polynomials $p \in \mathbb{N}[x_1, \dots, x_n]$ (`MvPolynomial (Fin n) ℕ`) over
`Papers.arxiv_2204_06853.monomialGraph`, and develops their complete structural isomorphism
algebra and strong-power independence-number calculus:

1. **Polynomial graphs (`Papers.arxiv_2204_06853.PolyGraphIdx`,
   `Papers.arxiv_2204_06853.polyGraph`)**: For `p : MvPolynomial (Fin n) ℕ`, the finite index
   type `PolyGraphIdx n p` pairs each multi-index `e : Fin n →₀ ℕ` with copy index
   `k : Fin (p.coeff e)`, and `polyGraph G p` is the indexed disjoint union
   `SimpleGraph.disjointUnion fun m : PolyGraphIdx n p ↦ monomialGraph G m.1`.
2. **Semiring isomorphism algebra and Shannon capacity**: Canonical graph isomorphisms for `0`,
   `1`, `MvPolynomial.C c`, `MvPolynomial.X i`, `MvPolynomial.monomial e 1`, `p + q`, `p * q`,
   and `p ^ k`, together with exact Shannon capacity evaluations at `0`, `1`, `MvPolynomial.C c`,
   and `MvPolynomial.X i`.
3. **Strong-power expansion and nonemptiness**: Disjoint-union decomposition of
   `(polyGraph G r).strongPow k` (`polyGraphStrongPowDecompIso`), its exact `indepNum` sum formula
   (`indepNum_polyGraph_strongPow`), and nonemptiness of `polyGraph G p` whenever `p ≠ 0` and
   every `V i` is nonempty (`nonempty_polyGraph_of_ne_zero`).

## Main declarations

* `Papers.arxiv_2204_06853.PolyGraphIdx`,
  `Papers.arxiv_2204_06853.polyGraphIdx_def`,
  `Papers.arxiv_2204_06853.instFintypePolyGraphIdx`,
  `Papers.arxiv_2204_06853.card_polyGraphIdx`.
* `Papers.arxiv_2204_06853.polyGraph`,
  `Papers.arxiv_2204_06853.polyGraph_def`,
  `Papers.arxiv_2204_06853.polyGraph_adj`,
  `Papers.arxiv_2204_06853.polyGraph_adj_mk_mk`.
* `Papers.arxiv_2204_06853.isEmpty_polyGraph_zero`,
  `Papers.arxiv_2204_06853.shannonCapacity_polyGraph_zero`,
  `Papers.arxiv_2204_06853.polyGraphMonomialOneIso`,
  `Papers.arxiv_2204_06853.polyGraphOneIso`,
  `Papers.arxiv_2204_06853.shannonCapacity_polyGraph_one`,
  `Papers.arxiv_2204_06853.polyGraphCIso`,
  `Papers.arxiv_2204_06853.shannonCapacity_polyGraph_C`,
  `Papers.arxiv_2204_06853.polyGraphXIso`,
  `Papers.arxiv_2204_06853.shannonCapacity_polyGraph_X`,
  `Papers.arxiv_2204_06853.polyGraphAddIso`,
  `Papers.arxiv_2204_06853.polyGraphMulIso`,
  `Papers.arxiv_2204_06853.polyGraphPowIso`.
* `Papers.arxiv_2204_06853.polyGraphStrongPowDecompIso`,
  `Papers.arxiv_2204_06853.indepNum_polyGraph_strongPow`,
  `Papers.arxiv_2204_06853.nonempty_polyGraph_of_ne_zero`.

## Source correspondence

Corresponds to `main.tex`:

* Section 1 (`Introduction`, ): semiring structure of graphs under disjoint union
  and strong product with unit $K_1$, and evaluation $p(G_1, \dots, G_n)$ for
  $p \in \mathbb{N}[x_1, \dots, x_n]$ (`PolyGraphIdx`, `polyGraph`, `polyGraphOneIso`,
  `polyGraphCIso`, `polyGraphXIso`, `polyGraphAddIso`, `polyGraphMulIso`, `polyGraphPowIso`).
* Section 4 (`Extension to polynomials`): nonemptiness of $p(G_1, \dots, G_n)$ for $p \neq 0$ when
  each $G_i$ has at least one vertex (`nonempty_polyGraph_of_ne_zero`), and the strong-power
  expansion $r(\underline{G})^k$ together with additivity of `indepNum` across
  monomial summands (`polyGraphStrongPowDecompIso`, `indepNum_polyGraph_strongPow`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06853

open SimpleGraph
open scoped Finset

section PolyGraph

/-- Index type for the monomial summands of `p : MvPolynomial (Fin n) ℕ`: pairs `⟨e, k⟩` where
`e : Fin n →₀ ℕ` is an exponent multi-index and `k : Fin (p.coeff e)` selects a copy of the
monomial `X ^ e` in `p`. -/
@[expose] def PolyGraphIdx (n : ℕ) (p : MvPolynomial (Fin n) ℕ) : Type :=
  Σ e : Fin n →₀ ℕ, Fin (p.coeff e)

/-- Definitional unfolding of `Papers.arxiv_2204_06853.PolyGraphIdx`. -/
theorem polyGraphIdx_def (n : ℕ) (p : MvPolynomial (Fin n) ℕ) :
    PolyGraphIdx n p = Σ e : Fin n →₀ ℕ, Fin (p.coeff e) :=
  rfl

/-- `PolyGraphIdx n p` is finite, inheriting its `Fintype` structure from `p.support`. -/
noncomputable instance instFintypePolyGraphIdx (n : ℕ) (p : MvPolynomial (Fin n) ℕ) :
    Fintype (PolyGraphIdx n p) :=
  Fintype.ofEquiv (Σ e : p.support, Fin (p.coeff e.1))
    { toFun := fun m ↦ ⟨m.1.1, m.2⟩
      invFun := fun m ↦
        ⟨⟨m.1, MvPolynomial.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp m.2.pos)⟩, m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The cardinality of `PolyGraphIdx n p` equals the sum of coefficients of `p`. -/
theorem card_polyGraphIdx (n : ℕ) (p : MvPolynomial (Fin n) ℕ) :
    Fintype.card (PolyGraphIdx n p) = ∑ e ∈ p.support, p.coeff e := by
  classical
  let eSupp : PolyGraphIdx n p ≃ Σ e : p.support, Fin (p.coeff e.1) :=
    { toFun := fun m ↦
        ⟨⟨m.1, MvPolynomial.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp m.2.pos)⟩, m.2⟩
      invFun := fun m ↦ ⟨m.1.1, m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eSupp, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach p.support fun e ↦ p.coeff e

/-- The **graph polynomial** $p(G_1, \dots, G_n)$ for `p : MvPolynomial (Fin n) ℕ`, defined as the
indexed disjoint union of the monomial graphs `monomialGraph G m.1` over `m : PolyGraphIdx n p`. -/
@[expose] def polyGraph {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i))
    (p : MvPolynomial (Fin n) ℕ) :
    SimpleGraph (Σ m : PolyGraphIdx n p, ∀ i : Fin n, Fin (m.1 i) → V i) :=
  disjointUnion fun m : PolyGraphIdx n p ↦ monomialGraph G m.1

/-- Definitional unfolding of `Papers.arxiv_2204_06853.polyGraph`. -/
theorem polyGraph_def {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i))
    (p : MvPolynomial (Fin n) ℕ) :
    polyGraph G p = disjointUnion (fun m : PolyGraphIdx n p ↦ monomialGraph G m.1) :=
  rfl

/-- Adjacency characterization for `Papers.arxiv_2204_06853.polyGraph`. -/
@[simp, grind =]
theorem polyGraph_adj {n : ℕ} {V : Fin n → Type*} {G : ∀ i : Fin n, SimpleGraph (V i)}
    {p : MvPolynomial (Fin n) ℕ}
    {x y : Σ m : PolyGraphIdx n p, ∀ i : Fin n, Fin (m.1 i) → V i} :
    (polyGraph G p).Adj x y ↔
      ∃ h : x.1 = y.1,
        x.2 ≠ h ▸ y.2 ∧
          ∀ (i : Fin n) (j : Fin (x.1.1 i)),
            x.2 i j = (h ▸ y.2) i j ∨ (G i).Adj (x.2 i j) ((h ▸ y.2) i j) := by
  rcases x with ⟨m₁, u⟩
  rcases y with ⟨m₂, v⟩
  rw [polyGraph_def, disjointUnion_adj]
  refine exists_congr fun h ↦ ?_
  dsimp only at h
  subst h
  exact monomialGraph_adj

/-- Fiberwise adjacency characterization for `Papers.arxiv_2204_06853.polyGraph`. -/
@[grind =]
theorem polyGraph_adj_mk_mk {n : ℕ} {V : Fin n → Type*} {G : ∀ i : Fin n, SimpleGraph (V i)}
    {p : MvPolynomial (Fin n) ℕ} {m : PolyGraphIdx n p} {u v : ∀ i : Fin n, Fin (m.1 i) → V i} :
    (polyGraph G p).Adj ⟨m, u⟩ ⟨m, v⟩ ↔ (monomialGraph G m.1).Adj u v := by
  rw [polyGraph_def, disjointUnion_adj_mk_mk]

/-- The vertex type of `polyGraph G 0` is empty. -/
theorem isEmpty_polyGraph_zero {n : ℕ} {V : Fin n → Type*} :
    IsEmpty (Σ m : PolyGraphIdx n 0, ∀ i : Fin n, Fin (m.1 i) → V i) :=
  ⟨fun x ↦ Fin.elim0 (Fin.cast (by simp) x.1.2)⟩

/-- The zero polynomial graph has Shannon capacity `0`. -/
theorem shannonCapacity_polyGraph_zero {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    (polyGraph G 0).shannonCapacity = 0 := by
  have : IsEmpty (Σ m : PolyGraphIdx n 0, ∀ i : Fin n, Fin (m.1 i) → V i) :=
    isEmpty_polyGraph_zero
  exact (polyGraph G 0).shannonCapacity_eq_zero_of_isEmpty

private lemma polyGraphIdx_monomial_one_eq_unique {n : ℕ} (e : Fin n →₀ ℕ)
    (m : PolyGraphIdx n (MvPolynomial.monomial e 1)) :
    m = ⟨e, ⟨0, by classical simp⟩⟩ := by
  classical
  rcases m with ⟨d, k⟩
  have hne : (MvPolynomial.monomial e (1 : ℕ)).coeff d ≠ 0 := Nat.pos_iff_ne_zero.mp k.pos
  rw [MvPolynomial.coeff_monomial] at hne
  by_cases hed : e = d
  · subst hed
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have h1 : k.val < 1 := lt_of_lt_of_eq k.isLt (by simp)
    exact Nat.lt_one_iff.mp h1
  · simp [hed] at hne

/-- The polynomial graph of a monic monomial `MvPolynomial.monomial e 1` is canonically isomorphic
to `monomialGraph G e`. -/
noncomputable def polyGraphMonomialOneIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (e : Fin n →₀ ℕ) :
    polyGraph G (MvPolynomial.monomial e 1) ≃g monomialGraph G e where
  toFun x :=
    have he : x.1.1 = e := by
      classical
      have hne : (MvPolynomial.monomial e (1 : ℕ)).coeff x.1.1 ≠ 0 :=
        Nat.pos_iff_ne_zero.mp x.1.2.pos
      rw [MvPolynomial.coeff_monomial] at hne
      by_contra hne'
      simp [Ne.symm hne'] at hne
    he ▸ x.2
  invFun u := ⟨⟨e, ⟨0, by classical simp⟩⟩, u⟩
  left_inv x := by
    rcases x with ⟨m, u⟩
    have hm := polyGraphIdx_monomial_one_eq_unique e m
    subst hm
    rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨m₁, u₁⟩
    rcases y with ⟨m₂, u₂⟩
    have hm₁ := polyGraphIdx_monomial_one_eq_unique e m₁
    have hm₂ := polyGraphIdx_monomial_one_eq_unique e m₂
    subst hm₁; subst hm₂
    dsimp only
    exact (polyGraph_adj_mk_mk (G := G)).symm

/-- The polynomial graph of `1` is canonically isomorphic to `(⊤ : SimpleGraph Unit)`. -/
noncomputable def polyGraphOneIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    polyGraph G 1 ≃g (⊤ : SimpleGraph Unit) :=
  (polyGraphMonomialOneIso G 0).trans (monomialGraphZeroIso G)

/-- The polynomial graph of `1` has Shannon capacity `1`. -/
theorem shannonCapacity_polyGraph_one {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    (polyGraph G 1).shannonCapacity = 1 := by
  rw [(polyGraphOneIso G).shannonCapacity_eq, shannonCapacity_top]

private lemma polyGraphIdx_C_fst_eq_zero {n : ℕ} {c : ℕ}
    (m : PolyGraphIdx n (MvPolynomial.C c)) : m.1 = 0 := by
  classical
  have hne : (MvPolynomial.C c : MvPolynomial (Fin n) ℕ).coeff m.1 ≠ 0 :=
    Nat.pos_iff_ne_zero.mp m.2.pos
  rw [MvPolynomial.coeff_C] at hne
  by_contra hne'
  simp [Ne.symm hne'] at hne

/-- The polynomial graph of a constant polynomial `MvPolynomial.C c` is canonically isomorphic to
the edgeless graph `(⊥ : SimpleGraph (Fin c))`. -/
noncomputable def polyGraphCIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (c : ℕ) :
    polyGraph G (MvPolynomial.C c) ≃g (⊥ : SimpleGraph (Fin c)) where
  toFun x :=
    have he : x.1.1 = 0 := by
      classical
      have hne : (MvPolynomial.C c : MvPolynomial (Fin n) ℕ).coeff x.1.1 ≠ 0 :=
        Nat.pos_iff_ne_zero.mp x.1.2.pos
      rw [MvPolynomial.coeff_C] at hne
      by_contra hne'
      simp [Ne.symm hne'] at hne
    Fin.cast (by classical simp [he]) x.1.2
  invFun k := ⟨⟨0, Fin.cast (by classical simp) k⟩, fun _ j ↦ Fin.elim0 j⟩
  left_inv x := by
    rcases x with ⟨⟨e, k⟩, u⟩
    have he : e = 0 := polyGraphIdx_C_fst_eq_zero ⟨e, k⟩
    subst he
    refine Sigma.ext (Sigma.ext rfl (heq_of_eq (by ext; simp))) ?_
    refine heq_of_eq (funext fun _ ↦ funext fun j ↦ j.elim0)
  right_inv k := by
    ext
    simp
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨e₁, k₁⟩, u₁⟩
    rcases y with ⟨⟨e₂, k₂⟩, u₂⟩
    have he₁ : e₁ = 0 := polyGraphIdx_C_fst_eq_zero ⟨e₁, k₁⟩
    have he₂ : e₂ = 0 := polyGraphIdx_C_fst_eq_zero ⟨e₂, k₂⟩
    subst he₁; subst he₂
    simp only [Equiv.coe_fn_mk, bot_adj, polyGraph_adj, false_iff, not_exists, not_and]
    rintro h hne _
    exact hne (funext fun _ ↦ funext fun j ↦ j.elim0)

/-- The polynomial graph of a constant polynomial `MvPolynomial.C c` has Shannon capacity `c`. -/
theorem shannonCapacity_polyGraph_C {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (c : ℕ) :
    (polyGraph G (MvPolynomial.C c)).shannonCapacity = c := by
  rw [(polyGraphCIso G c).shannonCapacity_eq]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    rw [shannonCapacity_bot, Fintype.card_fin]

/-- The polynomial graph of a single variable `MvPolynomial.X i` is canonically isomorphic to
`G i`. -/
noncomputable def polyGraphXIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (i : Fin n) :
    polyGraph G (MvPolynomial.X i) ≃g G i :=
  (polyGraphMonomialOneIso G (Finsupp.single i 1)).trans (monomialGraphSingleIso G i)

/-- The polynomial graph of a single variable `MvPolynomial.X i` has Shannon capacity
`(G i).shannonCapacity`. -/
theorem shannonCapacity_polyGraph_X {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (i : Fin n) :
    (polyGraph G (MvPolynomial.X i)).shannonCapacity = (G i).shannonCapacity :=
  (polyGraphXIso G i).shannonCapacity_eq

/-- Additive isomorphism law for polynomial graphs:
`polyGraph G (p + q) ≃g polyGraph G p ⊕g polyGraph G q`. -/
noncomputable def polyGraphAddIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p q : MvPolynomial (Fin n) ℕ) :
    polyGraph G (p + q) ≃g polyGraph G p ⊕g polyGraph G q := by
  have hcoeff : ∀ e : Fin n →₀ ℕ, p.coeff e + q.coeff e = (p + q).coeff e :=
    fun e ↦ by simp
  let idxEquiv : PolyGraphIdx n p ⊕ PolyGraphIdx n q ≃ PolyGraphIdx n (p + q) :=
    { toFun := fun
        | .inl m =>
          ⟨m.1, Fin.cast (hcoeff m.1)
              (finSumFinEquiv (m := p.coeff m.1) (n := q.coeff m.1) (.inl m.2))⟩
        | .inr m =>
          ⟨m.1, Fin.cast (hcoeff m.1)
              (finSumFinEquiv (m := p.coeff m.1) (n := q.coeff m.1) (.inr m.2))⟩
      invFun := fun m ↦
        match (finSumFinEquiv (m := p.coeff m.1) (n := q.coeff m.1)).symm
            (Fin.cast (hcoeff m.1).symm m.2) with
        | .inl k₁ => .inl ⟨m.1, k₁⟩
        | .inr k₂ => .inr ⟨m.1, k₂⟩
      left_inv := fun z ↦ by
        rcases z with ⟨e, k₁⟩ | ⟨e, k₂⟩ <;> dsimp only <;>
          rw [show ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (t : Fin a),
              Fin.cast h2 (Fin.cast h1 t) = t from fun _ _ _ ↦ Fin.ext rfl,
            finSumFinEquiv.symm_apply_apply]
      right_inv := fun ⟨e, k⟩ ↦ by
        dsimp only
        rcases h : (finSumFinEquiv (m := p.coeff e) (n := q.coeff e)).symm
            (Fin.cast (hcoeff e).symm k) with k₁ | k₂
        · have hk : finSumFinEquiv (m := p.coeff e) (n := q.coeff e) (.inl k₁) =
              Fin.cast (hcoeff e).symm k := (Equiv.eq_symm_apply finSumFinEquiv).mp h.symm
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          exact (congrArg Fin.val hk).trans (Fin.val_cast _ k)
        · have hk : finSumFinEquiv (m := p.coeff e) (n := q.coeff e) (.inr k₂) =
              Fin.cast (hcoeff e).symm k := (Equiv.eq_symm_apply finSumFinEquiv).mp h.symm
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          exact (congrArg Fin.val hk).trans (Fin.val_cast _ k) }
  let fstSum : PolyGraphIdx n p ⊕ PolyGraphIdx n q → (Fin n →₀ ℕ) :=
    Sum.elim Sigma.fst Sigma.fst
  let step1 :
      disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
        monomialGraph G (fstSum z)) ≃g polyGraph G (p + q) :=
    Iso.disjointUnionCongr idxEquiv fun z ↦ match z with
      | .inl _ => Iso.refl
      | .inr _ => Iso.refl
  let step2 :
      disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
        monomialGraph G (fstSum z)) ≃g polyGraph G p ⊕g polyGraph G q :=
    { toFun := fun
        | ⟨.inl m₁, u⟩ => .inl ⟨m₁, u⟩
        | ⟨.inr m₂, v⟩ => .inr ⟨m₂, v⟩
      invFun := fun
        | .inl ⟨m₁, u⟩ => ⟨.inl m₁, u⟩
        | .inr ⟨m₂, v⟩ => ⟨.inr m₂, v⟩
      left_inv := fun ⟨z, u⟩ ↦ by rcases z with m₁ | m₂ <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨m₁, u⟩ | ⟨m₂, v⟩ <;> rfl
      map_rel_iff' := by
        rintro ⟨z₁, u⟩ ⟨z₂, v⟩
        rcases z₁ with m₁ | m₁ <;> rcases z₂ with m₂ | m₂
        · change (polyGraph G p).Adj ⟨m₁, u⟩ ⟨m₂, v⟩ ↔
            (disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
              monomialGraph G (fstSum z))).Adj ⟨.inl m₁, u⟩ ⟨.inl m₂, v⟩
          rw [polyGraph_def, disjointUnion_adj, disjointUnion_adj]
          constructor
          · rintro ⟨h, hadj⟩
            dsimp only at h hadj
            subst h
            exact ⟨rfl, hadj⟩
          · rintro ⟨h, hadj⟩
            dsimp only at h hadj
            cases h
            exact ⟨rfl, hadj⟩
        · change (polyGraph G p ⊕g polyGraph G q).Adj (.inl ⟨m₁, u⟩) (.inr ⟨m₂, v⟩) ↔
            (disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
              monomialGraph G (fstSum z))).Adj ⟨.inl m₁, u⟩ ⟨.inr m₂, v⟩
          rw [disjointUnion_adj]
          refine ⟨fun hadj ↦ False.elim (by simp at hadj), fun ⟨h, _⟩ ↦ ?_⟩
          cases h
        · change (polyGraph G p ⊕g polyGraph G q).Adj (.inr ⟨m₁, u⟩) (.inl ⟨m₂, v⟩) ↔
            (disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
              monomialGraph G (fstSum z))).Adj ⟨.inr m₁, u⟩ ⟨.inl m₂, v⟩
          rw [disjointUnion_adj]
          refine ⟨fun hadj ↦ False.elim (by simp at hadj), fun ⟨h, _⟩ ↦ ?_⟩
          cases h
        · change (polyGraph G q).Adj ⟨m₁, u⟩ ⟨m₂, v⟩ ↔
            (disjointUnion (fun z : PolyGraphIdx n p ⊕ PolyGraphIdx n q ↦
              monomialGraph G (fstSum z))).Adj ⟨.inr m₁, u⟩ ⟨.inr m₂, v⟩
          rw [polyGraph_def, disjointUnion_adj, disjointUnion_adj]
          constructor
          · rintro ⟨h, hadj⟩
            dsimp only at h hadj
            subst h
            exact ⟨rfl, hadj⟩
          · rintro ⟨h, hadj⟩
            dsimp only at h hadj
            cases h
            exact ⟨rfl, hadj⟩ }
  exact step1.symm.trans step2

private lemma coeffMulEquiv_heq {n : ℕ} {p q : MvPolynomial (Fin n) ℕ}
    (f : ∀ e : Fin n →₀ ℕ,
      (Σ x : (Finset.antidiagonal e : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))),
        Fin (p.coeff x.1.1) × Fin (q.coeff x.1.2)) ≃ Fin ((p * q).coeff e))
    {e₁ e₂ : Fin n →₀ ℕ} (he : e₁ = e₂)
    (y₁ : Σ x : (Finset.antidiagonal e₁ : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))),
      Fin (p.coeff x.1.1) × Fin (q.coeff x.1.2))
    (y₂ : Σ x : (Finset.antidiagonal e₂ : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))),
      Fin (p.coeff x.1.1) × Fin (q.coeff x.1.2))
    (hy1 : y₁.1.1 = y₂.1.1) (hy2 : HEq y₁.2 y₂.2) :
    HEq (f e₁ y₁) (f e₂ y₂) := by
  subst he
  have hy : y₁ = y₂ := by
    rcases y₁ with ⟨⟨x₁, hx₁⟩, k₁⟩
    rcases y₂ with ⟨⟨x₂, hx₂⟩, k₂⟩
    dsimp only at hy1 hy2
    subst hy1
    cases hy2
    rfl
  rw [hy]

/-- Multiplicative isomorphism law for polynomial graphs:
`polyGraph G (p * q) ≃g polyGraph G p ⊠ polyGraph G q`. -/
noncomputable def polyGraphMulIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p q : MvPolynomial (Fin n) ℕ) :
    polyGraph G (p * q) ≃g polyGraph G p ⊠ polyGraph G q := by
  classical
  let coeffMulEquiv : ∀ e : Fin n →₀ ℕ,
      (Σ x : (Finset.antidiagonal e : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))),
        Fin (p.coeff x.1.1) × Fin (q.coeff x.1.2)) ≃ Fin ((p * q).coeff e) :=
    fun e ↦ Fintype.equivOfCardEq (by
      rw [Fintype.card_sigma, Fintype.card_fin, MvPolynomial.coeff_mul]
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Finset.sum_attach (Finset.antidiagonal e) fun x ↦ p.coeff x.1 * q.coeff x.2)
  let mulIdxEquiv : PolyGraphIdx n p × PolyGraphIdx n q ≃ PolyGraphIdx n (p * q) :=
    { toFun := fun x ↦
        ⟨x.1.1 + x.2.1,
         coeffMulEquiv (x.1.1 + x.2.1)
           ⟨⟨(x.1.1, x.2.1), Finset.mem_antidiagonal.mpr rfl⟩, (x.1.2, x.2.2)⟩⟩
      invFun := fun m ↦
        let res := (coeffMulEquiv m.1).symm m.2
        (⟨res.1.1.1, res.2.1⟩, ⟨res.1.1.2, res.2.2⟩)
      left_inv := fun ⟨⟨e₁, k₁⟩, ⟨e₂, k₂⟩⟩ ↦ by
        dsimp only
        rw [(coeffMulEquiv (e₁ + e₂)).symm_apply_apply]
      right_inv := fun ⟨e, k⟩ ↦ by
        dsimp only
        have he : ((coeffMulEquiv e).symm k).1.1.1 +
            ((coeffMulEquiv e).symm k).1.1.2 = e :=
          Finset.mem_antidiagonal.mp ((coeffMulEquiv e).symm k).1.2
        refine Sigma.ext he ?_
        refine (coeffMulEquiv_heq coeffMulEquiv he _ ((coeffMulEquiv e).symm k) rfl
          HEq.rfl).trans ?_
        rw [(coeffMulEquiv e).apply_symm_apply] }
  let step1 :
      disjointUnion (fun x : PolyGraphIdx n p × PolyGraphIdx n q ↦
        monomialGraph G (x.1.1 + x.2.1)) ≃g
      polyGraph G (p * q) :=
    Iso.disjointUnionCongr mulIdxEquiv (fun _ ↦ Iso.refl)
  let stepInner :
      ∀ m₁ : PolyGraphIdx n p,
        monomialGraph G m₁.1 ⊠ polyGraph G q ≃g
          disjointUnion (fun m₂ : PolyGraphIdx n q ↦ monomialGraph G (m₁.1 + m₂.1)) :=
    fun m₁ ↦
      (Iso.strongProdDisjointUnionDistribLeft (monomialGraph G m₁.1)
        (fun m₂ : PolyGraphIdx n q ↦ monomialGraph G m₂.1)).trans
        (Iso.disjointUnionCongr (Equiv.refl _) fun m₂ ↦ (monomialGraphAddIso G m₁.1 m₂.1).symm)
  let sigmaProdIso :
      disjointUnion (fun m₁ : PolyGraphIdx n p ↦
        disjointUnion (fun m₂ : PolyGraphIdx n q ↦ monomialGraph G (m₁.1 + m₂.1))) ≃g
      disjointUnion (fun x : PolyGraphIdx n p × PolyGraphIdx n q ↦
        monomialGraph G (x.1.1 + x.2.1)) :=
    { toFun := fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨a₁, ⟨b₁, u⟩⟩ ⟨a₂, ⟨b₂, v⟩⟩
        change (disjointUnion (fun x : PolyGraphIdx n p × PolyGraphIdx n q ↦
            monomialGraph G (x.1.1 + x.2.1))).Adj ⟨(a₁, b₁), u⟩ ⟨(a₂, b₂), v⟩ ↔ _
        rw [disjointUnion_adj, disjointUnion_adj]
        constructor
        · rintro ⟨h, hadj⟩
          dsimp only at h hadj
          obtain ⟨ha, hb⟩ := Prod.mk.inj h
          subst ha; subst hb
          exact ⟨rfl, rfl, hadj⟩
        · rintro ⟨ha, h⟩
          dsimp only at ha h
          subst ha
          rw [disjointUnion_adj] at h
          rcases h with ⟨hb, hadj⟩
          dsimp only at hb hadj
          subst hb
          exact ⟨rfl, hadj⟩ }
  let step2 :
      polyGraph G p ⊠ polyGraph G q ≃g
      disjointUnion (fun x : PolyGraphIdx n p × PolyGraphIdx n q ↦
        monomialGraph G (x.1.1 + x.2.1)) :=
    (Iso.strongProdDisjointUnionDistribRight
      (fun m₁ : PolyGraphIdx n p ↦ monomialGraph G m₁.1) (polyGraph G q)).trans
      ((Iso.disjointUnionCongr (Equiv.refl _) stepInner).trans sigmaProdIso)
  exact step1.symm.trans step2.symm

/-- Power isomorphism law for polynomial graphs:
`polyGraph G (p ^ k) ≃g (polyGraph G p).strongPow k`. -/
noncomputable def polyGraphPowIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p : MvPolynomial (Fin n) ℕ) :
    ∀ k : ℕ, polyGraph G (p ^ k) ≃g (polyGraph G p).strongPow k
  | 0 =>
    (show polyGraph G (p ^ 0) ≃g polyGraph G 1 from by rw [pow_zero]).trans
      ((polyGraphOneIso G).trans (Iso.strongPowZero (polyGraph G p)).symm)
  | k + 1 =>
    (show polyGraph G (p ^ (k + 1)) ≃g polyGraph G (p * p ^ k) from by rw [pow_succ']).trans
      ((polyGraphMulIso G p (p ^ k)).trans
        ((Iso.strongProdCongr Iso.refl (polyGraphPowIso G p k)).trans
          (Iso.strongPowSucc (polyGraph G p) k).symm))

/-- Strong powers of a polynomial graph decompose as a disjoint union of monomial graphs indexed by
copy-profile tuples `φ : Fin k → PolyGraphIdx n r`. -/
noncomputable def polyGraphStrongPowDecompIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (r : MvPolynomial (Fin n) ℕ) (k : ℕ) :
    (polyGraph G r).strongPow k ≃g
      disjointUnion (fun φ : Fin k → PolyGraphIdx n r ↦ monomialGraph G (∑ t : Fin k, (φ t).1)) :=
  (Iso.disjointUnionStrongPow (fun m : PolyGraphIdx n r ↦ monomialGraph G m.1) k).trans
    (Iso.disjointUnionCongr (Equiv.refl _) fun φ ↦
      monomialGraphStrongProdPiIso G fun t ↦ (φ t).1)

/-- Independence-number formula for strong powers of a polynomial graph over finite vertex types:
`((polyGraph G r).strongPow k).indepNum` equals the sum over `φ : Fin k → PolyGraphIdx n r` of
`(monomialGraph G (∑ t : Fin k, (φ t).1)).indepNum`. -/
theorem indepNum_polyGraph_strongPow {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) (r : MvPolynomial (Fin n) ℕ) (k : ℕ) :
    ((polyGraph G r).strongPow k).indepNum =
      ∑ φ : Fin k → PolyGraphIdx n r, (monomialGraph G (∑ t : Fin k, (φ t).1)).indepNum := by
  rw [indepNum_eq_of_iso (polyGraphStrongPowDecompIso G r k), indepNum_disjointUnion]

/-- Every nonzero polynomial graph built from nonempty vertex types has a nonempty vertex set. -/
theorem nonempty_polyGraph_of_ne_zero {n : ℕ} {V : Fin n → Type*} [∀ i, Nonempty (V i)]
    {p : MvPolynomial (Fin n) ℕ} (hp : p ≠ 0) :
    Nonempty (Σ m : PolyGraphIdx n p, ∀ i : Fin n, Fin (m.1 i) → V i) := by
  obtain ⟨e, he⟩ := MvPolynomial.exists_coeff_ne_zero hp
  obtain ⟨v⟩ := nonempty_monomialGraph (V := V) e
  exact ⟨⟨⟨e, ⟨0, Nat.pos_of_ne_zero he⟩⟩, v⟩⟩

end PolyGraph

end Papers.arxiv_2204_06853
