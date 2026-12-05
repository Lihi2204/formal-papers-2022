module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741
   (v1), https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11741.IntersectionBoolean

/-!
# Extended Zero-Divisor Graphs, Dot Product Graphs, and 3-Colored Complete Graph Realization

This module formalizes Section 5 of Arunkumar, Cameron, Kavaskar, and Tamizh Chelvam
(*Induced subgraphs of zero-divisor graphs*, `arXiv:2207.11741v1`):

1. **Extended zero-divisor graph on nonzero elements**:
   `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A` on `{a : A // a ≠ 0}` for a commutative
   monoid with zero `A` (`a ~ b ↔ a ≠ b ∧ a * b = 0`), with decidability, `MulEquiv`/`RingEquiv`
   functoriality, isolation of elements outside `Ring.nonZeroZeroDivisors A`, and the canonical
   induced subgraph embedding `Papers.arxiv_2207_11741.zeroDivisorGraphEmbeddingNonzero :
   zeroDivisorGraph A ↪g nonzeroZeroDivisorGraph A`.
2. **$m$-dimensional and $2$-dimensional dot product graphs**:
   `Papers.arxiv_2207_11741.dotProductGraph A m` on `{a : Fin m → A // a ≠ 0}`,
   `Papers.arxiv_2207_11741.twoDimDotProductGraph A` on `{a : A × A // a ≠ 0}`, the explicit
   graph isomorphism `Papers.arxiv_2207_11741.twoDimDotProductGraphIso` intertwining
   `Papers.arxiv_2207_11741.ringEquivFinTwoArrowEquiv` on `nonzeroZeroDivisorGraph`, and the
   spanning subgraph relations
   `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph_pi_le_dotProductGraph` and
   `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph`.
3. **Three-colored complete graph realization**: for any finite type `X` and 3-coloring
   `c : Sym2 X → Papers.arxiv_2207_11741.EdgeThreeColor`, realization by an injection
   `θ : X → A × A` into a finite Boolean (hence commutative) ring `A` landing in
   `Ring.nonZeroZeroDivisors (A × A)` with red edges in `nonzeroZeroDivisorGraph (A × A)` (and
   `SimpleGraph.zeroDivisorGraph`), green edges in
   `twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)`, and blue edges outside
   `twoDimDotProductGraph A` (together with the `Fin 2 → A` and biconditional formulations).
4. **Three universality consequences**: direct deductions of universality for product-ring
   zero-divisor graphs (both extended and standard), $2$-dimensional dot product graphs, and the
   edge-difference graphs `twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)`, together with
   their `Papers.arxiv_2207_11741.IsUniversalGraphClass` formulations.
5. **Concrete nontrivial witness**: simultaneous realization of a red/green/blue 3-colored `K₃`
   (`Papers.arxiv_2207_11741.triangleThreeColor`) over the finite Boolean ring `Fin 2 → ZMod 2`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `nonzeroZeroDivisorGraph`, `nonzeroZeroDivisorGraph_def`, `nonzeroZeroDivisorGraph_adj`,
  `nonzeroZeroDivisorGraph_adj_iff_val_ne`, `mulEquivNonzeroZeroDivisorGraphIso`,
  `ringEquivNonzeroZeroDivisorGraphIso`, `isIsolated_nonzeroZeroDivisorGraph_of_notMem`,
  `degree_nonzeroZeroDivisorGraph_eq_zero_of_notMem`, `zeroDivisorGraphEmbeddingNonzero`
* `ringEquivFinTwoArrowEquiv`, `dotProductGraph`, `ringEquivDotProductGraphIso`,
  `twoDimDotProductGraph`, `ringEquivTwoDimDotProductGraphIso`, `twoDimDotProductGraphIso`,
  `twoDimDotProductGraphSdiffIso`, `nonzeroZeroDivisorGraph_pi_le_dotProductGraph`,
  `nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph`
* `EdgeThreeColor`, `edgeThreeColor_iff_of_realization`,
  `exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ`,
  `exists_booleanRing_prod_nonZeroZeroDivisors_threeColor`,
  `exists_commRing_prod_threeColor_realization`, `exists_commRing_prod_threeColor_iff`,
  `exists_commRing_pi_two_threeColor_realization`, `exists_commRing_pi_two_threeColor_iff`
* `exists_prod_ring_nonzeroZeroDivisorGraph_embedding`,
  `exists_prod_ring_zeroDivisorGraph_embedding`, `exists_twoDimDotProductGraph_embedding`,
  `exists_dotProductGraph_two_embedding`, `exists_twoDimDotProductGraph_sdiff_embedding`,
  `exists_dotProductGraph_two_sdiff_embedding`,
  `isUniversalGraphClass_prodRingNonzeroZeroDivisorGraphs`,
  `isUniversalGraphClass_prodRingZeroDivisorGraphs`,
  `isUniversalGraphClass_twoDimDotProductGraphs`, `isUniversalGraphClass_dotProductTwoGraphs`,
  `isUniversalGraphClass_twoDimDotProductSdiffGraphs`,
  `isUniversalGraphClass_dotProductTwoSdiffGraphs`
* `triangleThreeColor`, `exists_fin_two_zmod_two_triangleThreeColor_witness`,
  `exists_fin_two_zmod_two_triangleThreeColor_zd_witness`,
  `isIsolated_nonzeroZeroDivisorGraph_fin_two_zmod_two_one`

## Source correspondence

`main.tex` (`arXiv:2207.11741v1`, Section 5, lines 568–662):
* Extended zero-divisor graph on nonzero elements (lines 591–595):
  `nonzeroZeroDivisorGraph`, `nonzeroZeroDivisorGraph_def`, `nonzeroZeroDivisorGraph_adj`,
  `isIsolated_nonzeroZeroDivisorGraph_of_notMem`,
  `degree_nonzeroZeroDivisorGraph_eq_zero_of_notMem`, `zeroDivisorGraphEmbeddingNonzero`,
  `isIsolated_nonzeroZeroDivisorGraph_fin_two_zmod_two_one`
* $m$-dimensional and $2$-dimensional dot product graphs (lines 595–605):
  `dotProductGraph`, `twoDimDotProductGraph`, `twoDimDotProductGraphIso`,
  `nonzeroZeroDivisorGraph_pi_le_dotProductGraph`,
  `nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph`
* `\label{t:three}` (lines 608–649): `EdgeThreeColor`,
  `exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ`,
  `exists_commRing_prod_threeColor_realization`, `exists_commRing_prod_threeColor_iff`,
  `exists_commRing_pi_two_threeColor_realization`, `exists_commRing_pi_two_threeColor_iff`
* Remark 2, bullets 1–3 (lines 651–662):
  `exists_prod_ring_nonzeroZeroDivisorGraph_embedding`,
  `exists_prod_ring_zeroDivisorGraph_embedding`,
  `isUniversalGraphClass_prodRingNonzeroZeroDivisorGraphs`,
  `isUniversalGraphClass_prodRingZeroDivisorGraphs`,
  `exists_twoDimDotProductGraph_embedding`, `exists_dotProductGraph_two_embedding`,
  `isUniversalGraphClass_twoDimDotProductGraphs`, `isUniversalGraphClass_dotProductTwoGraphs`,
  `exists_twoDimDotProductGraph_sdiff_embedding`, `exists_dotProductGraph_two_sdiff_embedding`,
  `isUniversalGraphClass_twoDimDotProductSdiffGraphs`,
  `isUniversalGraphClass_dotProductTwoSdiffGraphs`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11741

open SimpleGraph
open scoped symmDiff

universe u v

/-! ### 1. Extended Zero-Divisor Graph on Nonzero Elements -/

/-- The extended zero-divisor graph on all nonzero elements `{a : A // a ≠ 0}` of a commutative
monoid with zero `A`, where distinct elements `a ≠ b` are adjacent iff `a * b = 0`. -/
def nonzeroZeroDivisorGraph (A : Type*) [CommMonoidWithZero A] :
    SimpleGraph {a : A // a ≠ 0} where
  Adj a b := a ≠ b ∧ a.1 * b.1 = 0
  symm := ⟨fun a b ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm b.1 a.1 ▸ hmul⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph`. -/
theorem nonzeroZeroDivisorGraph_def (A : Type*) [CommMonoidWithZero A]
    (a b : {a : A // a ≠ 0}) :
    (nonzeroZeroDivisorGraph A).Adj a b = (a ≠ b ∧ a.1 * b.1 = 0) := rfl

/-- Logical characterization of adjacency in
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph`. -/
@[simp, grind =] theorem nonzeroZeroDivisorGraph_adj {A : Type*} [CommMonoidWithZero A]
    {a b : {a : A // a ≠ 0}} :
    (nonzeroZeroDivisorGraph A).Adj a b ↔ a ≠ b ∧ a.1 * b.1 = 0 := Iff.rfl

/-- Adjacency in `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A` in terms of underlying
elements of `A`. -/
theorem nonzeroZeroDivisorGraph_adj_iff_val_ne {A : Type*} [CommMonoidWithZero A]
    {a b : {a : A // a ≠ 0}} :
    (nonzeroZeroDivisorGraph A).Adj a b ↔ a.1 ≠ b.1 ∧ a.1 * b.1 = 0 := by
  rw [nonzeroZeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]

/-- Decidability of adjacency in `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A` when
`[DecidableEq A]`. -/
instance instDecidableRelNonzeroZeroDivisorGraphAdj (A : Type*) [CommMonoidWithZero A]
    [DecidableEq A] : DecidableRel (nonzeroZeroDivisorGraph A).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

/-- Any nonzero element of `A` outside `Ring.nonZeroZeroDivisors A` has no neighbors in
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A`. -/
theorem not_adj_nonzeroZeroDivisorGraph_of_notMem {A : Type*} [CommMonoidWithZero A]
    {a : {a : A // a ≠ 0}} (ha : a.1 ∉ Ring.nonZeroZeroDivisors A) (b : {a : A // a ≠ 0}) :
    ¬ (nonzeroZeroDivisorGraph A).Adj a b := fun hab ↦
  ha (Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨a.2, b.1, b.2, hab.2⟩)

/-- Every nonzero element of `A` outside `Ring.nonZeroZeroDivisors A` is an isolated vertex in
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A`. -/
theorem isIsolated_nonzeroZeroDivisorGraph_of_notMem {A : Type*} [CommMonoidWithZero A]
    {a : {a : A // a ≠ 0}} (ha : a.1 ∉ Ring.nonZeroZeroDivisors A) :
    (nonzeroZeroDivisorGraph A).IsIsolated a :=
  not_adj_nonzeroZeroDivisorGraph_of_notMem ha

/-- Every nonzero element of `A` outside `Ring.nonZeroZeroDivisors A` has degree `0` in
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A`. -/
theorem degree_nonzeroZeroDivisorGraph_eq_zero_of_notMem {A : Type*} [CommMonoidWithZero A]
    {a : {a : A // a ≠ 0}} [Fintype ((nonzeroZeroDivisorGraph A).neighborSet a)]
    (ha : a.1 ∉ Ring.nonZeroZeroDivisors A) :
    (nonzeroZeroDivisorGraph A).degree a = 0 :=
  (isIsolated_nonzeroZeroDivisorGraph_of_notMem ha).degree_eq_zero

/-- Whenever `A` has no zero divisors, `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A` is
the empty graph `⊥`. -/
theorem nonzeroZeroDivisorGraph_eq_bot_of_noZeroDivisors (A : Type*) [CommMonoidWithZero A]
    [NoZeroDivisors A] :
    nonzeroZeroDivisorGraph A = ⊥ := by
  rw [eq_bot_iff_isIsolated]
  intro a
  apply isIsolated_nonzeroZeroDivisorGraph_of_notMem
  rw [Ring.nonZeroZeroDivisors_eq_empty]
  exact Set.notMem_empty a.1

/-- Canonical induced-subgraph embedding from the standard zero-divisor graph
`SimpleGraph.zeroDivisorGraph A` into `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph A`. -/
def zeroDivisorGraphEmbeddingNonzero (A : Type*) [CommMonoidWithZero A] :
    zeroDivisorGraph A ↪g nonzeroZeroDivisorGraph A where
  toFun x := ⟨x.1, x.2.1⟩
  inj' _ _ h := Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' {x y} := by
    rw [nonzeroZeroDivisorGraph_adj_iff_val_ne, zeroDivisorGraph_adj_iff_val_ne]
    rfl

@[simp] theorem coe_zeroDivisorGraphEmbeddingNonzero_apply {A : Type*} [CommMonoidWithZero A]
    (x : Ring.nonZeroZeroDivisors A) :
    (zeroDivisorGraphEmbeddingNonzero A x : A) = x.1 := rfl

section

variable {M N P : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N] [CommMonoidWithZero P]

/-- A multiplicative equivalence `e : M ≃* N` induces an isomorphism between the extended
zero-divisor graphs `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph M` and
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph N`. -/
def mulEquivNonzeroZeroDivisorGraphIso (e : M ≃* N) :
    nonzeroZeroDivisorGraph M ≃g nonzeroZeroDivisorGraph N where
  toFun a := ⟨e a.1, fun h0 ↦ a.2 (by
    have hzero : e 0 = 0 := by
      rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]
    exact e.injective (h0.trans hzero.symm))⟩
  invFun b := ⟨e.symm b.1, fun h0 ↦ b.2 (by
    have hzero : e.symm 0 = 0 := by
      rw [← zero_mul (e 0), map_mul, e.symm_apply_apply, mul_zero]
    exact e.symm.injective (h0.trans hzero.symm))⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_rel_iff' {a b} := by
    change (nonzeroZeroDivisorGraph N).Adj ⟨e a.1, _⟩ ⟨e b.1, _⟩ ↔ _
    rw [nonzeroZeroDivisorGraph_adj_iff_val_ne,
      nonzeroZeroDivisorGraph_adj_iff_val_ne, ← map_mul, e.injective.ne_iff]
    have hzero : e 0 = 0 := by
      rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]
    exact and_congr Iff.rfl ⟨fun h ↦ e.injective (h.trans hzero.symm), fun h ↦ by rw [h, hzero]⟩

@[simp] theorem coe_mulEquivNonzeroZeroDivisorGraphIso_apply (e : M ≃* N)
    (a : {a : M // a ≠ 0}) :
    (mulEquivNonzeroZeroDivisorGraphIso e a : N) = e a.1 := rfl

@[simp] theorem coe_mulEquivNonzeroZeroDivisorGraphIso_symm_apply (e : M ≃* N)
    (b : {b : N // b ≠ 0}) :
    ((mulEquivNonzeroZeroDivisorGraphIso e).symm b : M) = e.symm b.1 := rfl

@[simp] theorem mulEquivNonzeroZeroDivisorGraphIso_refl :
    mulEquivNonzeroZeroDivisorGraphIso (MulEquiv.refl M) = SimpleGraph.Iso.refl := by ext; rfl

theorem mulEquivNonzeroZeroDivisorGraphIso_symm (e : M ≃* N) :
    (mulEquivNonzeroZeroDivisorGraphIso e).symm = mulEquivNonzeroZeroDivisorGraphIso e.symm := by
  ext; rfl

theorem mulEquivNonzeroZeroDivisorGraphIso_trans (e₁ : M ≃* N) (e₂ : N ≃* P) :
    mulEquivNonzeroZeroDivisorGraphIso (e₁.trans e₂) =
      (mulEquivNonzeroZeroDivisorGraphIso e₁).trans (mulEquivNonzeroZeroDivisorGraphIso e₂) := by
  ext; rfl

end

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring equivalence `e : R ≃+* S` induces an isomorphism of extended zero-divisor graphs. -/
def ringEquivNonzeroZeroDivisorGraphIso (e : R ≃+* S) :
    nonzeroZeroDivisorGraph R ≃g nonzeroZeroDivisorGraph S :=
  mulEquivNonzeroZeroDivisorGraphIso e.toMulEquiv

@[simp] theorem coe_ringEquivNonzeroZeroDivisorGraphIso_apply (e : R ≃+* S)
    (a : {a : R // a ≠ 0}) :
    (ringEquivNonzeroZeroDivisorGraphIso e a : S) = e a.1 := rfl

@[simp] theorem coe_ringEquivNonzeroZeroDivisorGraphIso_symm_apply (e : R ≃+* S)
    (b : {b : S // b ≠ 0}) :
    ((ringEquivNonzeroZeroDivisorGraphIso e).symm b : R) = e.symm b.1 := rfl

end

/-! ### 2. Dot Product Graphs and Spanning Subgraph Relations -/

/-- The ring isomorphism `(Fin 2 → A) ≃+* A × A` sending `f` to `(f 0, f 1)`. -/
def ringEquivFinTwoArrowEquiv (A : Type*) [Semiring A] : (Fin 2 → A) ≃+* A × A :=
  { _root_.finTwoArrowEquiv A with
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

@[simp] theorem ringEquivFinTwoArrowEquiv_apply (A : Type*) [Semiring A] (f : Fin 2 → A) :
    ringEquivFinTwoArrowEquiv A f = (f 0, f 1) := rfl

@[simp] theorem ringEquivFinTwoArrowEquiv_symm_apply (A : Type*) [Semiring A] (p : A × A) :
    (ringEquivFinTwoArrowEquiv A).symm p = ![p.1, p.2] := rfl

/-- The `m`-dimensional dot product graph of a commutative semiring `A`: vertices are nonzero
tuples `a : Fin m → A`, and distinct vertices `a ≠ b` are adjacent iff `dotProduct a b = 0`. -/
def dotProductGraph (A : Type*) [CommSemiring A] (m : ℕ) :
    SimpleGraph {a : Fin m → A // a ≠ 0} where
  Adj a b := a ≠ b ∧ dotProduct a.1 b.1 = 0
  symm := ⟨fun a b ⟨hne, hdot⟩ ↦ ⟨hne.symm, dotProduct_comm b.1 a.1 ▸ hdot⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in
`Papers.arxiv_2207_11741.dotProductGraph`. -/
theorem dotProductGraph_def (A : Type*) [CommSemiring A] (m : ℕ)
    (a b : {a : Fin m → A // a ≠ 0}) :
    (dotProductGraph A m).Adj a b = (a ≠ b ∧ dotProduct a.1 b.1 = 0) := rfl

/-- Logical characterization of adjacency in `Papers.arxiv_2207_11741.dotProductGraph`. -/
@[simp, grind =] theorem dotProductGraph_adj {A : Type*} [CommSemiring A] {m : ℕ}
    {a b : {a : Fin m → A // a ≠ 0}} :
    (dotProductGraph A m).Adj a b ↔ a ≠ b ∧ dotProduct a.1 b.1 = 0 := Iff.rfl

/-- Adjacency in `Papers.arxiv_2207_11741.dotProductGraph A m` in terms of underlying vectors. -/
theorem dotProductGraph_adj_iff_val_ne {A : Type*} [CommSemiring A] {m : ℕ}
    {a b : {a : Fin m → A // a ≠ 0}} :
    (dotProductGraph A m).Adj a b ↔ a.1 ≠ b.1 ∧ dotProduct a.1 b.1 = 0 := by
  rw [dotProductGraph_adj, ne_eq, Subtype.ext_iff]

/-- Decidability of adjacency in `Papers.arxiv_2207_11741.dotProductGraph A m` when
`[DecidableEq A]`. -/
instance instDecidableRelDotProductGraphAdj (A : Type*) [CommSemiring A] [DecidableEq A] (m : ℕ) :
    DecidableRel (dotProductGraph A m).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

/-- The $2$-dimensional dot product graph of a commutative semiring `A` on the binary product
carrier `{a : A × A // a ≠ 0}`, where distinct pairs are adjacent iff
`a.1.1 * b.1.1 + a.1.2 * b.1.2 = 0`. -/
def twoDimDotProductGraph (A : Type*) [CommSemiring A] :
    SimpleGraph {a : A × A // a ≠ 0} where
  Adj a b := a ≠ b ∧ a.1.1 * b.1.1 + a.1.2 * b.1.2 = 0
  symm := ⟨fun a b ⟨hne, hdot⟩ ↦
    ⟨hne.symm, by rw [mul_comm b.1.1 a.1.1, mul_comm b.1.2 a.1.2]; exact hdot⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in
`Papers.arxiv_2207_11741.twoDimDotProductGraph`. -/
theorem twoDimDotProductGraph_def (A : Type*) [CommSemiring A] (a b : {a : A × A // a ≠ 0}) :
    (twoDimDotProductGraph A).Adj a b = (a ≠ b ∧ a.1.1 * b.1.1 + a.1.2 * b.1.2 = 0) := rfl

/-- Logical characterization of adjacency in
`Papers.arxiv_2207_11741.twoDimDotProductGraph`. -/
@[simp, grind =] theorem twoDimDotProductGraph_adj {A : Type*} [CommSemiring A]
    {a b : {a : A × A // a ≠ 0}} :
    (twoDimDotProductGraph A).Adj a b ↔ a ≠ b ∧ a.1.1 * b.1.1 + a.1.2 * b.1.2 = 0 := Iff.rfl

/-- Adjacency in `Papers.arxiv_2207_11741.twoDimDotProductGraph A` in terms of underlying pairs
in `A × A`. -/
theorem twoDimDotProductGraph_adj_iff_val_ne {A : Type*} [CommSemiring A]
    {a b : {a : A × A // a ≠ 0}} :
    (twoDimDotProductGraph A).Adj a b ↔ a.1 ≠ b.1 ∧ a.1.1 * b.1.1 + a.1.2 * b.1.2 = 0 := by
  rw [twoDimDotProductGraph_adj, ne_eq, Subtype.ext_iff]

/-- Decidability of adjacency in `Papers.arxiv_2207_11741.twoDimDotProductGraph A` when
`[DecidableEq A]`. -/
instance instDecidableRelTwoDimDotProductGraphAdj (A : Type*) [CommSemiring A] [DecidableEq A] :
    DecidableRel (twoDimDotProductGraph A).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring equivalence `e : R ≃+* S` induces an isomorphism of `m`-dimensional dot product
graphs. -/
def ringEquivDotProductGraphIso (e : R ≃+* S) (m : ℕ) :
    dotProductGraph R m ≃g dotProductGraph S m where
  toFun a := ⟨fun i ↦ e (a.1 i), fun h0 ↦ a.2 (funext fun i ↦ e.injective
    (by simpa [map_zero] using congrFun h0 i))⟩
  invFun b := ⟨fun i ↦ e.symm (b.1 i), fun h0 ↦ b.2 (funext fun i ↦ e.symm.injective
    (by simpa [map_zero] using congrFun h0 i))⟩
  left_inv a := Subtype.ext (funext fun i ↦ e.symm_apply_apply (a.1 i))
  right_inv b := Subtype.ext (funext fun i ↦ e.apply_symm_apply (b.1 i))
  map_rel_iff' {a b} := by
    change (dotProductGraph S m).Adj ⟨fun i ↦ e (a.1 i), _⟩
      ⟨fun i ↦ e (b.1 i), _⟩ ↔ _
    rw [dotProductGraph_adj_iff_val_ne, dotProductGraph_adj_iff_val_ne]
    have hne : (fun i ↦ e (a.1 i)) ≠ (fun i ↦ e (b.1 i)) ↔ a.1 ≠ b.1 :=
      not_congr ⟨fun h ↦ funext fun i ↦ e.injective (congrFun h i),
        fun h ↦ funext fun i ↦ congrArg e (congrFun h i)⟩
    have hdot : dotProduct (fun i ↦ e (a.1 i)) (fun i ↦ e (b.1 i)) =
        e (dotProduct a.1 b.1) := by
      simp only [dotProduct, map_sum, map_mul]
    rw [hne, hdot, map_eq_zero_iff e e.injective]

@[simp] theorem coe_ringEquivDotProductGraphIso_apply (e : R ≃+* S) (m : ℕ)
    (a : {a : Fin m → R // a ≠ 0}) :
    (ringEquivDotProductGraphIso e m a : Fin m → S) = fun i ↦ e (a.1 i) := rfl

@[simp] theorem coe_ringEquivDotProductGraphIso_symm_apply (e : R ≃+* S) (m : ℕ)
    (b : {b : Fin m → S // b ≠ 0}) :
    ((ringEquivDotProductGraphIso e m).symm b : Fin m → R) = fun i ↦ e.symm (b.1 i) := rfl

/-- A ring equivalence `e : R ≃+* S` induces an isomorphism of $2$-dimensional dot product
graphs. -/
def ringEquivTwoDimDotProductGraphIso (e : R ≃+* S) :
    twoDimDotProductGraph R ≃g twoDimDotProductGraph S where
  toFun a := ⟨(e a.1.1, e a.1.2), fun h0 ↦ a.2 (Prod.ext
    (e.injective ((congrArg Prod.fst h0).trans (map_zero e).symm))
    (e.injective ((congrArg Prod.snd h0).trans (map_zero e).symm)))⟩
  invFun b := ⟨(e.symm b.1.1, e.symm b.1.2), fun h0 ↦ b.2 (Prod.ext
    (e.symm.injective ((congrArg Prod.fst h0).trans (map_zero e.symm).symm))
    (e.symm.injective ((congrArg Prod.snd h0).trans (map_zero e.symm).symm)))⟩
  left_inv a := Subtype.ext (Prod.ext (e.symm_apply_apply a.1.1) (e.symm_apply_apply a.1.2))
  right_inv b := Subtype.ext (Prod.ext (e.apply_symm_apply b.1.1) (e.apply_symm_apply b.1.2))
  map_rel_iff' {a b} := by
    change (twoDimDotProductGraph S).Adj ⟨(e a.1.1, e a.1.2), _⟩
      ⟨(e b.1.1, e b.1.2), _⟩ ↔ _
    rw [twoDimDotProductGraph_adj_iff_val_ne, twoDimDotProductGraph_adj_iff_val_ne]
    have hne : (e a.1.1, e a.1.2) ≠ (e b.1.1, e b.1.2) ↔ a.1 ≠ b.1 :=
      not_congr ⟨fun h ↦ Prod.ext (e.injective (congrArg Prod.fst h))
        (e.injective (congrArg Prod.snd h)), fun h ↦ by rw [h]⟩
    have hdot : e a.1.1 * e b.1.1 + e a.1.2 * e b.1.2 = e (a.1.1 * b.1.1 + a.1.2 * b.1.2) := by
      simp only [map_add, map_mul]
    rw [hne, hdot, map_eq_zero_iff e e.injective]

@[simp] theorem coe_ringEquivTwoDimDotProductGraphIso_apply (e : R ≃+* S)
    (a : {a : R × R // a ≠ 0}) :
    (ringEquivTwoDimDotProductGraphIso e a : S × S) = (e a.1.1, e a.1.2) := rfl

@[simp] theorem coe_ringEquivTwoDimDotProductGraphIso_symm_apply (e : R ≃+* S)
    (b : {b : S × S // b ≠ 0}) :
    ((ringEquivTwoDimDotProductGraphIso e).symm b : R × R) = (e.symm b.1.1, e.symm b.1.2) := rfl

end

/-- Canonical graph isomorphism between `Papers.arxiv_2207_11741.twoDimDotProductGraph A` and
`Papers.arxiv_2207_11741.dotProductGraph A 2`, built from
`(Papers.arxiv_2207_11741.ringEquivFinTwoArrowEquiv A).symm`. -/
def twoDimDotProductGraphIso (A : Type*) [CommSemiring A] :
    twoDimDotProductGraph A ≃g dotProductGraph A 2 where
  toFun a := ⟨(ringEquivFinTwoArrowEquiv A).symm a.1,
    fun h0 ↦ a.2 ((ringEquivFinTwoArrowEquiv A).symm.injective
      (h0.trans (map_zero (ringEquivFinTwoArrowEquiv A).symm).symm))⟩
  invFun v := ⟨ringEquivFinTwoArrowEquiv A v.1,
    fun h0 ↦ v.2 ((ringEquivFinTwoArrowEquiv A).injective
      (h0.trans (map_zero (ringEquivFinTwoArrowEquiv A)).symm))⟩
  left_inv a := Subtype.ext ((ringEquivFinTwoArrowEquiv A).apply_symm_apply a.1)
  right_inv v := Subtype.ext ((ringEquivFinTwoArrowEquiv A).symm_apply_apply v.1)
  map_rel_iff' {a b} := by
    change (dotProductGraph A 2).Adj ⟨(ringEquivFinTwoArrowEquiv A).symm a.1, _⟩
      ⟨(ringEquivFinTwoArrowEquiv A).symm b.1, _⟩ ↔ _
    rw [dotProductGraph_adj_iff_val_ne, twoDimDotProductGraph_adj_iff_val_ne,
      (ringEquivFinTwoArrowEquiv A).symm.injective.ne_iff]
    refine and_congr Iff.rfl ?_
    rw [dotProduct, Fin.sum_univ_two]
    simp

@[simp] theorem coe_twoDimDotProductGraphIso_apply {A : Type*} [CommSemiring A]
    (a : {a : A × A // a ≠ 0}) :
    (twoDimDotProductGraphIso A a : Fin 2 → A) = (ringEquivFinTwoArrowEquiv A).symm a.1 := rfl

@[simp] theorem coe_twoDimDotProductGraphIso_symm_apply {A : Type*} [CommSemiring A]
    (v : {v : Fin 2 → A // v ≠ 0}) :
    ((twoDimDotProductGraphIso A).symm v : A × A) = ringEquivFinTwoArrowEquiv A v.1 := rfl

/-- `Papers.arxiv_2207_11741.twoDimDotProductGraphIso A` coincides on vertices with the extended
zero-divisor graph isomorphism induced by
`(Papers.arxiv_2207_11741.ringEquivFinTwoArrowEquiv A).symm`. -/
theorem twoDimDotProductGraphIso_eq_nonzeroZeroDivisorGraphIso (A : Type*) [CommSemiring A]
    (a : {a : A × A // a ≠ 0}) :
    twoDimDotProductGraphIso A a =
      ringEquivNonzeroZeroDivisorGraphIso (ringEquivFinTwoArrowEquiv A).symm a := by
  ext1; rfl

/-- `Papers.arxiv_2207_11741.twoDimDotProductGraphIso A` preserves and reflects adjacency in the
extended zero-divisor graphs of `A × A` and `Fin 2 → A`. -/
theorem nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff {A : Type*} [CommSemiring A]
    (a b : {a : A × A // a ≠ 0}) :
    (nonzeroZeroDivisorGraph (Fin 2 → A)).Adj
        (twoDimDotProductGraphIso A a) (twoDimDotProductGraphIso A b) ↔
      (nonzeroZeroDivisorGraph (A × A)).Adj a b := by
  rw [twoDimDotProductGraphIso_eq_nonzeroZeroDivisorGraphIso,
    twoDimDotProductGraphIso_eq_nonzeroZeroDivisorGraphIso,
    (ringEquivNonzeroZeroDivisorGraphIso (ringEquivFinTwoArrowEquiv A).symm).map_rel_iff]

/-- Canonical graph isomorphism between the edge-difference graphs
`twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)` and
`dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)`. -/
def twoDimDotProductGraphSdiffIso (A : Type*) [CommSemiring A] :
    (twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)) ≃g
      (dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)) where
  toEquiv := (twoDimDotProductGraphIso A).toEquiv
  map_rel_iff' {a b} := by
    change (dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)).Adj
        (twoDimDotProductGraphIso A a) (twoDimDotProductGraphIso A b) ↔
      (twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)).Adj a b
    rw [sdiff_adj, sdiff_adj, (twoDimDotProductGraphIso A).map_rel_iff,
      nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff]

@[simp] theorem coe_twoDimDotProductGraphSdiffIso_apply {A : Type*} [CommSemiring A]
    (a : {a : A × A // a ≠ 0}) :
    (twoDimDotProductGraphSdiffIso A a : Fin 2 → A) = (ringEquivFinTwoArrowEquiv A).symm a.1 :=
  rfl

@[simp] theorem coe_twoDimDotProductGraphSdiffIso_symm_apply {A : Type*} [CommSemiring A]
    (v : {v : Fin 2 → A // v ≠ 0}) :
    ((twoDimDotProductGraphSdiffIso A).symm v : A × A) = ringEquivFinTwoArrowEquiv A v.1 :=
  rfl

/-- The extended zero-divisor graph of `Fin m → A` is a spanning subgraph of
`Papers.arxiv_2207_11741.dotProductGraph A m`. -/
theorem nonzeroZeroDivisorGraph_pi_le_dotProductGraph (A : Type*) [CommSemiring A] (m : ℕ) :
    nonzeroZeroDivisorGraph (Fin m → A) ≤ dotProductGraph A m := by
  intro a b hab
  rw [nonzeroZeroDivisorGraph_adj] at hab
  rw [dotProductGraph_adj]
  refine ⟨hab.1, ?_⟩
  rw [dotProduct]
  exact Finset.sum_eq_zero fun i _ ↦ congrFun hab.2 i

/-- The extended zero-divisor graph of `A × A` is a spanning subgraph of
`Papers.arxiv_2207_11741.twoDimDotProductGraph A`. -/
theorem nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph (A : Type*) [CommSemiring A] :
    nonzeroZeroDivisorGraph (A × A) ≤ twoDimDotProductGraph A := by
  intro a b hab
  rw [nonzeroZeroDivisorGraph_adj] at hab
  rw [twoDimDotProductGraph_adj]
  refine ⟨hab.1, ?_⟩
  have h1 : a.1.1 * b.1.1 = 0 := congrArg Prod.fst hab.2
  have h2 : a.1.2 * b.1.2 = 0 := congrArg Prod.snd hab.2
  rw [h1, h2, zero_add]

/-! ### 3. Three-Colored Complete Graph Realization Theorem -/

/-- The three edge colors (`red`, `green`, `blue`) used to classify pairs of distinct vertices in
`A × A` with respect to `nonzeroZeroDivisorGraph (A × A)` and `twoDimDotProductGraph A`. -/
inductive EdgeThreeColor : Type
  | red
  | green
  | blue
  deriving DecidableEq

instance instFintypeEdgeThreeColor : Fintype EdgeThreeColor where
  elems := {.red, .green, .blue}
  complete c := by cases c <;> decide

/-- Any map `θ : X → {p : A × A // p ≠ 0}` satisfying the red/green/blue implications relative to a
coloring `c : Sym2 X → EdgeThreeColor` automatically characterizes adjacency in
`nonzeroZeroDivisorGraph (A × A)`, `twoDimDotProductGraph A`, and their graph difference
biconditionally for distinct vertices `v ≠ w`. -/
theorem edgeThreeColor_iff_of_realization {X : Type*} {A : Type*} [CommSemiring A]
    (c : Sym2 X → EdgeThreeColor) (θ : X → {p : A × A // p ≠ 0})
    (hreal : ∀ ⦃v w : X⦄, v ≠ w →
      (c s(v, w) = .red → (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
      (c s(v, w) = .green → (twoDimDotProductGraph A).Adj (θ v) (θ w) ∧
        ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
      (c s(v, w) = .blue → ¬ (twoDimDotProductGraph A).Adj (θ v) (θ w)))
    {v w : X} (hvw : v ≠ w) :
    ((nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔ c s(v, w) = .red) ∧
    ((twoDimDotProductGraph A).Adj (θ v) (θ w) ↔ c s(v, w) = .red ∨ c s(v, w) = .green) ∧
    ((twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔
      c s(v, w) = .green) := by
  obtain ⟨hred, hgreen, hblue⟩ := hreal hvw
  have hle := nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph A
  cases hc : c s(v, w)
  · have hzd : (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) := hred hc
    have hdp : (twoDimDotProductGraph A).Adj (θ v) (θ w) := hle hzd
    rw [sdiff_adj]
    exact ⟨iff_of_true hzd rfl, iff_of_true hdp (Or.inl rfl),
      iff_of_false (fun h ↦ h.2 hzd) (by decide)⟩
  · obtain ⟨hdp, hnzd⟩ := hgreen hc
    rw [sdiff_adj]
    exact ⟨iff_of_false hnzd (by decide), iff_of_true hdp (Or.inr rfl),
      iff_of_true ⟨hdp, hnzd⟩ rfl⟩
  · have hndp : ¬ (twoDimDotProductGraph A).Adj (θ v) (θ w) := hblue hc
    have hnzd : ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) := fun h ↦ hndp (hle h)
    rw [sdiff_adj]
    exact ⟨iff_of_false hnzd (by decide), iff_of_false hndp (by decide),
      iff_of_false (fun h ↦ hndp h.1) (by decide)⟩

private lemma sym2_eq_mk_of_not_isDiag {α : Type*} {q : Sym2 α} {a b : α}
    (hq : ¬ q.IsDiag) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b) : q = s(a, b) := by
  induction q using Sym2.ind with
  | _ x y =>
    rw [Sym2.mk_isDiag_iff] at hq
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

private lemma toBoolRing_eq_zero_iff {α : Type*} {S : Set α} :
    toBoolRing S = (0 : AsBoolRing (Set α)) ↔ S = ∅ :=
  ⟨fun h ↦ congrArg ofBoolRing h, fun h ↦ by rw [h]; rfl⟩

private lemma toBoolRing_singleton_ne_zero {α : Type*} (a : α) :
    toBoolRing ({a} : Set α) ≠ (0 : AsBoolRing (Set α)) := by
  intro h0
  have hsub : ({a} : Set α) = ∅ := toBoolRing_eq_zero_iff.mp h0
  have hin : a ∈ ({a} : Set α) := rfl
  rw [hsub] at hin
  exact hin

/-- Refined universe-polymorphic 3-colored complete graph realization theorem: for any finite type
`X : Type u` and edge coloring `c : Sym2 X → EdgeThreeColor`, there exist a finite Boolean ring
`A : Type u` and an injective map `θ : X → Ring.nonZeroZeroDivisors (A × A)` realizing all three
color regimes simultaneously for `zeroDivisorGraph (A × A)`, `nonzeroZeroDivisorGraph (A × A)`,
and `twoDimDotProductGraph A`. -/
theorem exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type u) (_ : BooleanRing A) (_ : Finite A)
      (θ : X → Ring.nonZeroZeroDivisors (A × A)),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          let θ' : X → {p : A × A // p ≠ 0} := fun x ↦ ⟨(θ x).1, (θ x).2.1⟩
          (c s(v, w) = .red →
            (zeroDivisorGraph (A × A)).Adj (θ v) (θ w) ∧
              (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w)) ∧
          (c s(v, w) = .green →
            (twoDimDotProductGraph A).Adj (θ' v) (θ' w) ∧
              ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w) ∧
              ¬ (zeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .blue →
            ¬ (twoDimDotProductGraph A).Adj (θ' v) (θ' w)) := by
  let P : Type u := Sym2 X ⊕ X ⊕ PUnit.{u + 1}
  have hfin_sym2 : Finite (Sym2 X) :=
    Finite.of_surjective (fun p : X × X ↦ s(p.1, p.2))
      fun q ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) q
  have hfin_P : Finite P := inferInstance
  have hfin_A : Finite (AsBoolRing (Set P)) := Finite.of_equiv (Set P) toBoolRing
  let S : X → Set P := fun x ↦
    {p | ∃ q : Sym2 X, ¬ q.IsDiag ∧ x ∈ q ∧ c q = .green ∧ p = .inl q}
  let T : X → Set P := fun x ↦
    {p | ∃ q : Sym2 X, ¬ q.IsDiag ∧ x ∈ q ∧ (c q = .green ∨ c q = .blue) ∧ p = .inl q} ∪
      {.inr (.inl x)}
  let θ₀ : X → AsBoolRing (Set P) × AsBoolRing (Set P) :=
    fun x ↦ (toBoolRing (S x), toBoolRing (T x))
  have hmem : ∀ x : X, θ₀ x ∈ Ring.nonZeroZeroDivisors (AsBoolRing (Set P) × AsBoolRing (Set P)) :=
    fun x ↦ by
      rw [Ring.mem_nonZeroZeroDivisors_iff]
      refine ⟨fun h0 ↦ ?_, (toBoolRing ({.inr (.inr PUnit.unit)} : Set P), 0), fun h0 ↦ ?_, ?_⟩
      · have hT : toBoolRing (T x) = 0 := congrArg Prod.snd h0
        have hT' : T x = ∅ := toBoolRing_eq_zero_iff.mp hT
        have hin : (.inr (.inl x) : P) ∈ T x := Or.inr rfl
        rw [hT'] at hin
        exact hin
      · have hz : toBoolRing ({.inr (.inr PUnit.unit)} : Set P) = 0 := congrArg Prod.fst h0
        have hz' : ({.inr (.inr PUnit.unit)} : Set P) = ∅ := toBoolRing_eq_zero_iff.mp hz
        have hin : (.inr (.inr PUnit.unit) : P) ∈ ({.inr (.inr PUnit.unit)} : Set P) := rfl
        rw [hz'] at hin
        exact hin
      · refine Prod.ext ?_ (mul_zero _)
        change toBoolRing (S x) * toBoolRing ({.inr (.inr PUnit.unit)} : Set P) = 0
        rw [← toBoolRing_inf, toBoolRing_eq_zero_iff]
        ext p
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro ⟨_, _, _, _, rfl⟩ h
        cases h
  let θ : X → Ring.nonZeroZeroDivisors (AsBoolRing (Set P) × AsBoolRing (Set P)) :=
    fun x ↦ ⟨θ₀ x, hmem x⟩
  have hθ_inj : Function.Injective θ := by
    intro v w hvw
    have hT : toBoolRing (T v) = toBoolRing (T w) := congrArg (fun z ↦ z.1.2) hvw
    have hTeq : T v = T w := toBoolRing.injective hT
    have hin : (.inr (.inl v) : P) ∈ T w := hTeq ▸ Or.inr rfl
    rcases hin with ⟨_, _, _, _, h⟩ | h
    · cases h
    · exact Sum.inl.inj (Sum.inr.inj h)
  have hS_inter : ∀ {v w : X}, v ≠ w →
      ∀ {p : P}, p ∈ S v ∩ S w ↔ c s(v, w) = .green ∧ p = .inl s(v, w) := by
    intro v w hvw p
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hqd, hvq, hcg, rfl⟩, ⟨q', _, hwq', _, hqq'⟩⟩
      obtain rfl := Sum.inl.inj hqq'.symm
      obtain rfl := sym2_eq_mk_of_not_isDiag hqd hvq hwq' hvw
      exact ⟨hcg, rfl⟩
    · rintro ⟨hcg, rfl⟩
      have hnd : ¬ s(v, w).IsDiag := Sym2.mk_isDiag_iff.not.mpr hvw
      exact ⟨⟨s(v, w), hnd, Sym2.mem_mk_left v w, hcg, rfl⟩,
        ⟨s(v, w), hnd, Sym2.mem_mk_right v w, hcg, rfl⟩⟩
  have hT_inter : ∀ {v w : X}, v ≠ w →
      ∀ {p : P}, p ∈ T v ∩ T w ↔ (c s(v, w) = .green ∨ c s(v, w) = .blue) ∧ p = .inl s(v, w) := by
    intro v w hvw p
    refine ⟨?_, ?_⟩
    · rintro ⟨hv, hw⟩
      rcases hv with ⟨q, hqd, hvq, hcb, rfl⟩ | h
      · rcases hw with ⟨q', _, hwq', _, hqq'⟩ | h
        · obtain rfl := Sum.inl.inj hqq'.symm
          obtain rfl := sym2_eq_mk_of_not_isDiag hqd hvq hwq' hvw
          exact ⟨hcb, rfl⟩
        · cases h
      · rw [Set.mem_singleton_iff] at h
        subst h
        rcases hw with ⟨_, _, _, _, h⟩ | h
        · cases h
        · exact absurd (Sum.inl.inj (Sum.inr.inj h)) hvw
    · rintro ⟨hcb, rfl⟩
      have hnd : ¬ s(v, w).IsDiag := Sym2.mk_isDiag_iff.not.mpr hvw
      exact ⟨Or.inl ⟨s(v, w), hnd, Sym2.mem_mk_left v w, hcb, rfl⟩,
        Or.inl ⟨s(v, w), hnd, Sym2.mem_mk_right v w, hcb, rfl⟩⟩
  refine ⟨AsBoolRing (Set P), inferInstance, hfin_A, θ, hθ_inj, fun v w hvw ↦ ?_⟩
  let θ' : X → {p : AsBoolRing (Set P) × AsBoolRing (Set P) // p ≠ 0} :=
    fun x ↦ ⟨(θ x).1, (θ x).2.1⟩
  have hθne : θ v ≠ θ w := hθ_inj.ne hvw
  have hθ'ne : θ' v ≠ θ' w := fun h ↦ hθne (Subtype.ext (by simpa using congrArg Subtype.val h))
  refine ⟨fun hred ↦ ?_, fun hgreen ↦ ?_, fun hblue ↦ ?_⟩
  · have hSS : S v ∩ S w = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hcg := ((hS_inter hvw).mp hp).1
      rw [hred] at hcg
      cases hcg
    have hTT : T v ∩ T w = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      rcases ((hT_inter hvw).mp hp).1 with h | h <;> rw [hred] at h <;> cases h
    have hmul : θ₀ v * θ₀ w = 0 := Prod.ext
      (by change toBoolRing (S v) * toBoolRing (S w) = 0; rw [← toBoolRing_inf, hSS]; rfl)
      (by change toBoolRing (T v) * toBoolRing (T w) = 0; rw [← toBoolRing_inf, hTT]; rfl)
    exact ⟨⟨hθne, hmul⟩, ⟨hθ'ne, hmul⟩⟩
  · have hSS : S v ∩ S w = {.inl s(v, w)} := by
      ext p
      rw [hS_inter hvw, Set.mem_singleton_iff]
      simp [hgreen]
    have hTT : T v ∩ T w = {.inl s(v, w)} := by
      ext p
      rw [hT_inter hvw, Set.mem_singleton_iff]
      simp [hgreen]
    have h1 : (θ₀ v).1 * (θ₀ w).1 = toBoolRing ({.inl s(v, w)} : Set P) := by
      change toBoolRing (S v) * toBoolRing (S w) = _
      rw [← toBoolRing_inf, hSS]
    have h2 : (θ₀ v).2 * (θ₀ w).2 = toBoolRing ({.inl s(v, w)} : Set P) := by
      change toBoolRing (T v) * toBoolRing (T w) = _
      rw [← toBoolRing_inf, hTT]
    have hne0 : toBoolRing ({.inl s(v, w)} : Set P) ≠ 0 :=
      toBoolRing_singleton_ne_zero (Sum.inl s(v, w))
    have hmul_ne : θ₀ v * θ₀ w ≠ 0 := fun h0 ↦ hne0 (h1.symm.trans (congrArg Prod.fst h0))
    have hdot : (θ₀ v).1 * (θ₀ w).1 + (θ₀ v).2 * (θ₀ w).2 = 0 := by
      rw [h1, h2, ← toBoolRing_symmDiff, symmDiff_self, toBoolRing_bot]
    exact ⟨⟨hθ'ne, hdot⟩, fun h ↦ hmul_ne h.2, fun h ↦ hmul_ne h.2⟩
  · have hSS : S v ∩ S w = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hcg := ((hS_inter hvw).mp hp).1
      rw [hblue] at hcg
      cases hcg
    have hTT : T v ∩ T w = {.inl s(v, w)} := by
      ext p
      rw [hT_inter hvw, Set.mem_singleton_iff]
      simp [hblue]
    have h1 : (θ₀ v).1 * (θ₀ w).1 = 0 := by
      change toBoolRing (S v) * toBoolRing (S w) = 0
      rw [← toBoolRing_inf, hSS]
      rfl
    have h2 : (θ₀ v).2 * (θ₀ w).2 = toBoolRing ({.inl s(v, w)} : Set P) := by
      change toBoolRing (T v) * toBoolRing (T w) = _
      rw [← toBoolRing_inf, hTT]
    have hne0 : toBoolRing ({.inl s(v, w)} : Set P) ≠ 0 :=
      toBoolRing_singleton_ne_zero (Sum.inl s(v, w))
    intro hadj
    apply hne0
    have hdot := hadj.2
    change (θ₀ v).1 * (θ₀ w).1 + (θ₀ v).2 * (θ₀ w).2 = 0 at hdot
    rwa [h1, h2, zero_add] at hdot

/-- Refined 3-colored complete graph realization theorem producing a finite Boolean ring `A : Type`
and an injective map into `Ring.nonZeroZeroDivisors (A × A)`. -/
theorem exists_booleanRing_prod_nonZeroZeroDivisors_threeColor {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : BooleanRing A) (_ : Finite A)
      (θ : X → Ring.nonZeroZeroDivisors (A × A)),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          let θ' : X → {p : A × A // p ≠ 0} := fun x ↦ ⟨(θ x).1, (θ x).2.1⟩
          (c s(v, w) = .red →
            (zeroDivisorGraph (A × A)).Adj (θ v) (θ w) ∧
              (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w)) ∧
          (c s(v, w) = .green →
            (twoDimDotProductGraph A).Adj (θ' v) (θ' w) ∧
              ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w) ∧
              ¬ (zeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .blue →
            ¬ (twoDimDotProductGraph A).Adj (θ' v) (θ' w)) := by
  let e : X ≃ Fin (Nat.card X) := Finite.equivFin X
  let c' : Sym2 (Fin (Nat.card X)) → EdgeThreeColor := fun q ↦ c (q.map e.symm)
  obtain ⟨A, hbool, hfin, θ₀, hθ₀_inj, hreal⟩ :=
    exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ c'
  refine ⟨A, hbool, hfin, fun x ↦ θ₀ (e x), hθ₀_inj.comp e.injective, fun v w hvw ↦ ?_⟩
  have h := hreal (e.injective.ne hvw)
  have hmap : s(e v, e w).map e.symm = s(v, w) := by simp [Sym2.map_mk]
  simpa only [c', hmap] using h

/-- Three-colored complete graph realization theorem over a finite Boolean ring `A : Type` with
explicit vertex map into `{p : A × A // p ≠ 0}`. -/
theorem exists_booleanRing_prod_threeColor_realization {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : BooleanRing A) (_ : Finite A) (θ : X → {p : A × A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          (c s(v, w) = .red → (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .green → (twoDimDotProductGraph A).Adj (θ v) (θ w) ∧
            ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .blue → ¬ (twoDimDotProductGraph A).Adj (θ v) (θ w)) := by
  obtain ⟨A, hbool, hfin, θ, hθ_inj, hreal⟩ :=
    exists_booleanRing_prod_nonZeroZeroDivisors_threeColor c
  refine ⟨A, hbool, hfin, fun x ↦ ⟨(θ x).1, (θ x).2.1⟩,
    fun v w h ↦ hθ_inj (Subtype.ext (by simpa using congrArg Subtype.val h)), fun v w hvw ↦ ?_⟩
  obtain ⟨hr, hg, hb⟩ := hreal hvw
  exact ⟨fun h ↦ (hr h).2, fun h ↦ ⟨(hg h).1, (hg h).2.1⟩, hb⟩

/-- Universe-polymorphic biconditional characterization of three-colored complete graph
realization in `A × A`. -/
theorem exists_commRing_prod_threeColor_iff_univ {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A) (θ : X → {p : A × A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          ((nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔ c s(v, w) = .red) ∧
          ((twoDimDotProductGraph A).Adj (θ v) (θ w) ↔
            c s(v, w) = .red ∨ c s(v, w) = .green) ∧
          ((twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔
            c s(v, w) = .green) := by
  obtain ⟨A, hbool, hfin, θ, hθ_inj, hreal⟩ :=
    exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ c
  let θ' : X → {p : A × A // p ≠ 0} := fun x ↦ ⟨(θ x).1, (θ x).2.1⟩
  have hθ'_inj : Function.Injective θ' :=
    fun v w h ↦ hθ_inj (Subtype.ext (by simpa using congrArg Subtype.val h))
  have hreal' : ∀ ⦃v w : X⦄, v ≠ w →
      (c s(v, w) = .red → (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w)) ∧
      (c s(v, w) = .green → (twoDimDotProductGraph A).Adj (θ' v) (θ' w) ∧
        ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ' v) (θ' w)) ∧
      (c s(v, w) = .blue → ¬ (twoDimDotProductGraph A).Adj (θ' v) (θ' w)) := fun v w hvw ↦ by
    obtain ⟨hr, hg, hb⟩ := hreal hvw
    exact ⟨fun h ↦ (hr h).2, fun h ↦ ⟨(hg h).1, (hg h).2.1⟩, hb⟩
  exact ⟨A, inferInstance, hfin, θ', hθ'_inj, fun _ _ hvw ↦
    edgeThreeColor_iff_of_realization c θ' hreal' hvw⟩

/-- Three-colored complete graph realization theorem for `A × A`: for any finite type `X` and
3-coloring `c : Sym2 X → EdgeThreeColor`, there exist a finite commutative ring `A` and an
injective map `θ : X → {p : A × A // p ≠ 0}` realizing red edges in
`nonzeroZeroDivisorGraph (A × A)`, green edges in
`twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)`, and blue edges as non-edges of
`twoDimDotProductGraph A`. -/
theorem exists_commRing_prod_threeColor_realization {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (θ : X → {p : A × A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          (c s(v, w) = .red → (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .green → (twoDimDotProductGraph A).Adj (θ v) (θ w) ∧
            ¬ (nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .blue → ¬ (twoDimDotProductGraph A).Adj (θ v) (θ w)) := by
  obtain ⟨A, hbool, hfin, θ, hθ_inj, hreal⟩ := exists_booleanRing_prod_threeColor_realization c
  exact ⟨A, inferInstance, hfin, θ, hθ_inj, hreal⟩

/-- Biconditional characterization of three-colored complete graph realization in `A × A`. -/
theorem exists_commRing_prod_threeColor_iff {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (θ : X → {p : A × A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          ((nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔ c s(v, w) = .red) ∧
          ((twoDimDotProductGraph A).Adj (θ v) (θ w) ↔
            c s(v, w) = .red ∨ c s(v, w) = .green) ∧
          ((twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)).Adj (θ v) (θ w) ↔
            c s(v, w) = .green) := by
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hreal⟩ := exists_commRing_prod_threeColor_realization c
  exact ⟨A, hcomm, hfin, θ, hθ_inj, fun _ _ hvw ↦
    edgeThreeColor_iff_of_realization c θ hreal hvw⟩

/-- Three-colored complete graph realization theorem in `Fin 2 → A` (`dotProductGraph A 2` and
`nonzeroZeroDivisorGraph (Fin 2 → A)`). -/
theorem exists_commRing_pi_two_threeColor_realization {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (θ : X → {p : Fin 2 → A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          (c s(v, w) = .red → (nonzeroZeroDivisorGraph (Fin 2 → A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .green → (dotProductGraph A 2).Adj (θ v) (θ w) ∧
            ¬ (nonzeroZeroDivisorGraph (Fin 2 → A)).Adj (θ v) (θ w)) ∧
          (c s(v, w) = .blue → ¬ (dotProductGraph A 2).Adj (θ v) (θ w)) := by
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hreal⟩ := exists_commRing_prod_threeColor_realization c
  refine ⟨A, hcomm, hfin, fun x ↦ twoDimDotProductGraphIso A (θ x),
    (twoDimDotProductGraphIso A).injective.comp hθ_inj, fun v w hvw ↦ ?_⟩
  obtain ⟨hr, hg, hb⟩ := hreal hvw
  dsimp only
  rw [nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff,
    (twoDimDotProductGraphIso A).map_rel_iff]
  exact ⟨hr, hg, hb⟩

/-- Biconditional characterization of three-colored complete graph realization in `Fin 2 → A`. -/
theorem exists_commRing_pi_two_threeColor_iff {X : Type u} [Finite X]
    (c : Sym2 X → EdgeThreeColor) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (θ : X → {p : Fin 2 → A // p ≠ 0}),
      Function.Injective θ ∧
        ∀ ⦃v w : X⦄, v ≠ w →
          ((nonzeroZeroDivisorGraph (Fin 2 → A)).Adj (θ v) (θ w) ↔ c s(v, w) = .red) ∧
          ((dotProductGraph A 2).Adj (θ v) (θ w) ↔
            c s(v, w) = .red ∨ c s(v, w) = .green) ∧
          ((dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)).Adj (θ v) (θ w) ↔
            c s(v, w) = .green) := by
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff c
  refine ⟨A, hcomm, hfin, fun x ↦ twoDimDotProductGraphIso A (θ x),
    (twoDimDotProductGraphIso A).injective.comp hθ_inj, fun v w hvw ↦ ?_⟩
  dsimp only
  rw [nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff,
    (twoDimDotProductGraphIso A).map_rel_iff,
    sdiff_adj, (twoDimDotProductGraphIso A).map_rel_iff,
    nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff, ← sdiff_adj]
  exact hiff hvw

/-! ### 4. Three Universality Consequences -/

private noncomputable def embeddingOfRealization {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (θ : V → W) (hθ : Function.Injective θ)
    (hiff : ∀ ⦃v w : V⦄, v ≠ w → (H.Adj (θ v) (θ w) ↔ G.Adj v w)) : G ↪g H where
  toFun := θ
  inj' := hθ
  map_rel_iff' {v w} := by
    by_cases hvw : v = w
    · subst hvw
      simp
    · exact hiff hvw

/-- Universe-polymorphic universality of extended zero-divisor graphs of product rings
`A × A`: every finite graph `G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into
`Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (A × A)` for a finite commutative ring
`A : Type u`. -/
theorem exists_prod_ring_nonzeroZeroDivisorGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g nonzeroZeroDivisorGraph (A × A)) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .red else .blue
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff_univ c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).1]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universality of extended zero-divisor graphs of product rings `A × A`: every finite graph
`G` embeds as an induced subgraph into `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (A × A)`
for a finite commutative ring `A : Type`. -/
theorem exists_prod_ring_nonzeroZeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g nonzeroZeroDivisorGraph (A × A)) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .red else .blue
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).1]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universe-polymorphic universality of standard zero-divisor graphs of product rings `A × A`. -/
theorem exists_prod_ring_zeroDivisorGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g zeroDivisorGraph (A × A)) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .red else .blue
  obtain ⟨A, hbool, hfin, θ, hθ_inj, hreal⟩ :=
    exists_booleanRing_prod_nonZeroZeroDivisors_threeColor_univ c
  refine ⟨A, inferInstance, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  obtain ⟨hred, _, hblue⟩ := hreal hvw
  have hle := nonzeroZeroDivisorGraph_prod_le_twoDimDotProductGraph A
  by_cases hadj : G.Adj v w
  · have hc : c s(v, w) = .red := by simp [c, mem_edgeSet, hadj]
    exact iff_of_true (hred hc).1 hadj
  · have hc : c s(v, w) = .blue := by simp [c, mem_edgeSet, hadj]
    refine iff_of_false (fun hzd ↦ hblue hc (hle ?_)) hadj
    exact (zeroDivisorGraphEmbeddingNonzero (A × A)).map_rel_iff.mpr hzd

/-- Universality of standard zero-divisor graphs of product rings `A × A`: every finite graph `G`
embeds as an induced subgraph into `SimpleGraph.zeroDivisorGraph (A × A)` for a finite commutative
ring `A : Type`. -/
theorem exists_prod_ring_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g zeroDivisorGraph (A × A)) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_prod_ring_zeroDivisorGraph_embedding_univ G'
  exact ⟨A, hcomm, hfin, ⟨f.comp hiso.toEmbedding⟩⟩

/-- Universe-polymorphic universality of $2$-dimensional dot product graphs. -/
theorem exists_twoDimDotProductGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g twoDimDotProductGraph A) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .green else .blue
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff_univ c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).2.1]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universality of $2$-dimensional dot product graphs: every finite graph `G` embeds as an induced
subgraph into `Papers.arxiv_2207_11741.twoDimDotProductGraph A` for a finite commutative ring
`A : Type`. -/
theorem exists_twoDimDotProductGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g twoDimDotProductGraph A) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .green else .blue
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).2.1]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universe-polymorphic universality of `Papers.arxiv_2207_11741.dotProductGraph A 2`. -/
theorem exists_dotProductGraph_two_embedding_univ {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g dotProductGraph A 2) := by
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_embedding_univ G
  exact ⟨A, hcomm, hfin, ⟨(twoDimDotProductGraphIso A).toEmbedding.comp f⟩⟩

/-- Universality of `Papers.arxiv_2207_11741.dotProductGraph A 2`: every finite graph `G` embeds
as an induced subgraph into `Papers.arxiv_2207_11741.dotProductGraph A 2` for a finite
commutative ring `A : Type`. -/
theorem exists_dotProductGraph_two_embedding {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g dotProductGraph A 2) := by
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_embedding G
  exact ⟨A, hcomm, hfin, ⟨(twoDimDotProductGraphIso A).toEmbedding.comp f⟩⟩

/-- Universe-polymorphic universality of edge-difference graphs
`Papers.arxiv_2207_11741.twoDimDotProductGraph A \
Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (A × A)`. -/
theorem exists_twoDimDotProductGraph_sdiff_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g (twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A))) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .green else .red
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff_univ c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).2.2]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universality of edge-difference graphs: every finite graph `G` embeds as an induced subgraph
into `Papers.arxiv_2207_11741.twoDimDotProductGraph A \
Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (A × A)` for a finite commutative ring
`A : Type`. -/
theorem exists_twoDimDotProductGraph_sdiff_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g (twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A))) := by
  classical
  let c : Sym2 V → EdgeThreeColor := fun e ↦ if e ∈ G.edgeSet then .green else .red
  obtain ⟨A, hcomm, hfin, θ, hθ_inj, hiff⟩ := exists_commRing_prod_threeColor_iff c
  refine ⟨A, hcomm, hfin, ⟨embeddingOfRealization θ hθ_inj fun v w hvw ↦ ?_⟩⟩
  rw [(hiff hvw).2.2]
  by_cases hadj : G.Adj v w <;> simp [c, mem_edgeSet, hadj]

/-- Universe-polymorphic universality of `Papers.arxiv_2207_11741.dotProductGraph A 2 \
Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (Fin 2 → A)`. -/
theorem exists_dotProductGraph_two_sdiff_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g (dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A))) := by
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_sdiff_embedding_univ G
  exact ⟨A, hcomm, hfin, ⟨(twoDimDotProductGraphSdiffIso A).toEmbedding.comp f⟩⟩

/-- Universality of
`Papers.arxiv_2207_11741.dotProductGraph A 2 \ Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph`
on `Fin 2 → A`. -/
theorem exists_dotProductGraph_two_sdiff_embedding {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A),
      Nonempty (G ↪g (dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A))) := by
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_sdiff_embedding G
  exact ⟨A, hcomm, hfin, ⟨(twoDimDotProductGraphSdiffIso A).toEmbedding.comp f⟩⟩

/-- The class of extended zero-divisor graphs of product rings `A × A` over finite commutative
rings `A : Type u`. -/
def prodRingNonzeroZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨{p : A × A // p ≠ 0}, nonzeroZeroDivisorGraph (A × A)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.prodRingNonzeroZeroDivisorGraphClass`. -/
theorem prodRingNonzeroZeroDivisorGraphClass_def :
    prodRingNonzeroZeroDivisorGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0}, nonzeroZeroDivisorGraph (A × A)⟩} := rfl

@[simp, grind =] theorem mem_prodRingNonzeroZeroDivisorGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ prodRingNonzeroZeroDivisorGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0}, nonzeroZeroDivisorGraph (A × A)⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.prodRingNonzeroZeroDivisorGraphClass` is universal. -/
theorem isUniversalGraphClass_prodRingNonzeroZeroDivisorGraphs :
    IsUniversalGraphClass prodRingNonzeroZeroDivisorGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_prod_ring_nonzeroZeroDivisorGraph_embedding_univ G
  exact ⟨⟨{p : A × A // p ≠ 0}, nonzeroZeroDivisorGraph (A × A)⟩, ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-- The class of standard zero-divisor graphs of product rings `A × A` over finite commutative
rings `A : Type u`. -/
def prodRingZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨Ring.nonZeroZeroDivisors (A × A), zeroDivisorGraph (A × A)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.prodRingZeroDivisorGraphClass`. -/
theorem prodRingZeroDivisorGraphClass_def :
    prodRingZeroDivisorGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨Ring.nonZeroZeroDivisors (A × A), zeroDivisorGraph (A × A)⟩} := rfl

@[simp, grind =] theorem mem_prodRingZeroDivisorGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ prodRingZeroDivisorGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨Ring.nonZeroZeroDivisors (A × A), zeroDivisorGraph (A × A)⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.prodRingZeroDivisorGraphClass` is universal. -/
theorem isUniversalGraphClass_prodRingZeroDivisorGraphs :
    IsUniversalGraphClass prodRingZeroDivisorGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_prod_ring_zeroDivisorGraph_embedding_univ G
  exact ⟨⟨Ring.nonZeroZeroDivisors (A × A), zeroDivisorGraph (A × A)⟩,
    ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-- The class of $2$-dimensional dot product graphs
`Papers.arxiv_2207_11741.twoDimDotProductGraph A` over finite commutative rings `A : Type u`. -/
def twoDimDotProductGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.twoDimDotProductGraphClass`. -/
theorem twoDimDotProductGraphClass_def :
    twoDimDotProductGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A⟩} := rfl

@[simp, grind =] theorem mem_twoDimDotProductGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ twoDimDotProductGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.twoDimDotProductGraphClass` of $2$-dimensional dot product
graphs of finite commutative rings is universal. -/
theorem isUniversalGraphClass_twoDimDotProductGraphs :
    IsUniversalGraphClass twoDimDotProductGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_embedding_univ G
  exact ⟨⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A⟩, ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-- The class of $2$-dimensional dot product graphs `Papers.arxiv_2207_11741.dotProductGraph A 2`
over finite commutative rings `A : Type u`. -/
def dotProductTwoGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.dotProductTwoGraphClass`. -/
theorem dotProductTwoGraphClass_def :
    dotProductTwoGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2⟩} := rfl

@[simp, grind =] theorem mem_dotProductTwoGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ dotProductTwoGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.dotProductTwoGraphClass` of $2$-dimensional dot product
graphs `Papers.arxiv_2207_11741.dotProductGraph A 2` is universal. -/
theorem isUniversalGraphClass_dotProductTwoGraphs :
    IsUniversalGraphClass dotProductTwoGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_dotProductGraph_two_embedding_univ G
  exact ⟨⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2⟩, ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-- The class of edge-difference graphs `Papers.arxiv_2207_11741.twoDimDotProductGraph A \
Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (A × A)` over finite commutative rings
`A : Type u`. -/
def twoDimDotProductSdiffGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.twoDimDotProductSdiffGraphClass`. -/
theorem twoDimDotProductSdiffGraphClass_def :
    twoDimDotProductSdiffGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0},
          twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)⟩} := rfl

@[simp, grind =] theorem mem_twoDimDotProductSdiffGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ twoDimDotProductSdiffGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : A × A // p ≠ 0},
          twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.twoDimDotProductSdiffGraphClass` is universal. -/
theorem isUniversalGraphClass_twoDimDotProductSdiffGraphs :
    IsUniversalGraphClass twoDimDotProductSdiffGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_twoDimDotProductGraph_sdiff_embedding_univ G
  exact ⟨⟨{p : A × A // p ≠ 0}, twoDimDotProductGraph A \ nonzeroZeroDivisorGraph (A × A)⟩,
    ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-- The class of edge-difference graphs `Papers.arxiv_2207_11741.dotProductGraph A 2 \
Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph (Fin 2 → A)` over finite commutative rings
`A : Type u`. -/
def dotProductTwoSdiffGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
    H = ⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.dotProductTwoSdiffGraphClass`. -/
theorem dotProductTwoSdiffGraphClass_def :
    dotProductTwoSdiffGraphClass.{u} =
      {H | ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : Fin 2 → A // p ≠ 0},
          dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)⟩} := rfl

@[simp, grind =] theorem mem_dotProductTwoSdiffGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ dotProductTwoSdiffGraphClass.{u} ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Finite A),
        H = ⟨{p : Fin 2 → A // p ≠ 0},
          dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.dotProductTwoSdiffGraphClass` is universal. -/
theorem isUniversalGraphClass_dotProductTwoSdiffGraphs :
    IsUniversalGraphClass dotProductTwoSdiffGraphClass.{u} := by
  intro V _ G
  obtain ⟨A, hcomm, hfin, ⟨f⟩⟩ := exists_dotProductGraph_two_sdiff_embedding_univ G
  exact ⟨⟨{p : Fin 2 → A // p ≠ 0}, dotProductGraph A 2 \ nonzeroZeroDivisorGraph (Fin 2 → A)⟩,
    ⟨A, hcomm, hfin, rfl⟩, ⟨f⟩⟩

/-! ### 5. Concrete Nontrivial Witness on a 3-Colored Triangle `K₃` -/

/-- Explicit 3-coloring of `K₃` (`Fin 3`) with edge `s(0, 1)` colored `.red`, `s(1, 2)` colored
`.green`, and `s(0, 2)` colored `.blue`. -/
def triangleThreeColor (e : Sym2 (Fin 3)) : EdgeThreeColor :=
  if e = s(0, 1) then .red else if e = s(1, 2) then .green else .blue

@[simp] theorem triangleThreeColor_zero_one : triangleThreeColor s(0, 1) = .red := by
  decide

@[simp] theorem triangleThreeColor_one_two : triangleThreeColor s(1, 2) = .green := by
  decide

@[simp] theorem triangleThreeColor_zero_two : triangleThreeColor s(0, 2) = .blue := by
  decide

private lemma triangleWitnessVec_ne_zero (i : Fin 3) :
    (match i with
      | 0 => ((![0, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))
      | 1 => ((![0, 1] : Fin 2 → ZMod 2), (![0, 1] : Fin 2 → ZMod 2))
      | 2 => ((![0, 1] : Fin 2 → ZMod 2), (![1, 1] : Fin 2 → ZMod 2))) ≠ 0 := by
  fin_cases i
  · exact fun h ↦ by have := congrFun (congrArg Prod.snd h) 0; revert this; decide
  · exact fun h ↦ by have := congrFun (congrArg Prod.fst h) 1; revert this; decide
  · exact fun h ↦ by have := congrFun (congrArg Prod.fst h) 1; revert this; decide

private lemma triangleWitnessVec_mem_nonZeroZeroDivisors (i : Fin 3) :
    (match i with
      | 0 => ((![0, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))
      | 1 => ((![0, 1] : Fin 2 → ZMod 2), (![0, 1] : Fin 2 → ZMod 2))
      | 2 => ((![0, 1] : Fin 2 → ZMod 2), (![1, 1] : Fin 2 → ZMod 2))) ∈
      Ring.nonZeroZeroDivisors ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨triangleWitnessVec_ne_zero i, ((![1, 0] : Fin 2 → ZMod 2), 0),
    fun h ↦ by have := congrFun (congrArg Prod.fst h) 0; revert this; decide, ?_⟩
  fin_cases i <;> ext k <;> fin_cases k <;> decide

/-- Concrete intended-domain non-vacuity witness: over the finite Boolean ring `Fin 2 → ZMod 2`,
the three vectors realizing `Papers.arxiv_2207_11741.triangleThreeColor` simultaneously inhabit
all three edge regimes (red in `nonzeroZeroDivisorGraph`, green in
`twoDimDotProductGraph \ nonzeroZeroDivisorGraph`, and blue outside `twoDimDotProductGraph`). -/
theorem exists_fin_two_zmod_two_triangleThreeColor_witness :
    ∃ θ : Fin 3 → {p : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) // p ≠ 0},
      Function.Injective θ ∧
        (nonzeroZeroDivisorGraph ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).Adj (θ 0) (θ 1) ∧
        (twoDimDotProductGraph (Fin 2 → ZMod 2)).Adj (θ 1) (θ 2) ∧
        ¬ (nonzeroZeroDivisorGraph ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).Adj (θ 1) (θ 2) ∧
        ¬ (twoDimDotProductGraph (Fin 2 → ZMod 2)).Adj (θ 0) (θ 2) := by
  let θ : Fin 3 → {p : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) // p ≠ 0} := fun i ↦
    ⟨match i with
      | 0 => (![0, 0], ![1, 0])
      | 1 => (![0, 1], ![0, 1])
      | 2 => (![0, 1], ![1, 1]),
      triangleWitnessVec_ne_zero i⟩
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (exfalso; revert h; decide)
  · rw [nonzeroZeroDivisorGraph_adj_iff_val_ne]
    refine ⟨fun h ↦ by have := congrFun (congrArg Prod.fst h) 1; revert this; decide, ?_⟩
    ext k <;> fin_cases k <;> decide
  · rw [twoDimDotProductGraph_adj_iff_val_ne]
    refine ⟨fun h ↦ by have := congrFun (congrArg Prod.snd h) 0; revert this; decide, ?_⟩
    ext k; fin_cases k <;> decide
  · rw [nonzeroZeroDivisorGraph_adj_iff_val_ne]
    rintro ⟨_, hmul⟩
    have h0 := congrFun (congrArg Prod.fst hmul) 1
    revert h0; decide
  · rw [twoDimDotProductGraph_adj_iff_val_ne]
    rintro ⟨_, hdot⟩
    have h0 := congrFun hdot 0
    revert h0; decide

/-- Companion witness over `Fin 2 → ZMod 2` in `Ring.nonZeroZeroDivisors` and
`Papers.arxiv_2207_11741.dotProductGraph (Fin 2 → ZMod 2) 2`: the same 3-colored `K₃` vectors
lie in `Ring.nonZeroZeroDivisors`, distinguish `zeroDivisorGraph` adjacency on `(0, 1)` vs `(1, 2)`,
and transport to `dotProductGraph (Fin 2 → ZMod 2) 2`. -/
theorem exists_fin_two_zmod_two_triangleThreeColor_zd_witness :
    ∃ θ : Fin 3 → Ring.nonZeroZeroDivisors ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)),
      Function.Injective θ ∧
        (zeroDivisorGraph ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).Adj (θ 0) (θ 1) ∧
        ¬ (zeroDivisorGraph ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).Adj (θ 1) (θ 2) ∧
        let θ₂ : Fin 3 → {v : Fin 2 → (Fin 2 → ZMod 2) // v ≠ 0} :=
          fun i ↦ twoDimDotProductGraphIso (Fin 2 → ZMod 2) ⟨(θ i).1, (θ i).2.1⟩
        (dotProductGraph (Fin 2 → ZMod 2) 2 \
          nonzeroZeroDivisorGraph (Fin 2 → (Fin 2 → ZMod 2))).Adj (θ₂ 1) (θ₂ 2) ∧
        ¬ (dotProductGraph (Fin 2 → ZMod 2) 2).Adj (θ₂ 0) (θ₂ 2) := by
  let θ : Fin 3 → Ring.nonZeroZeroDivisors ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := fun i ↦
    ⟨match i with
      | 0 => (![0, 0], ![1, 0])
      | 1 => (![0, 1], ![0, 1])
      | 2 => (![0, 1], ![1, 1]),
      triangleWitnessVec_mem_nonZeroZeroDivisors i⟩
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (exfalso; revert h; decide)
  · rw [zeroDivisorGraph_adj_iff_val_ne]
    refine ⟨fun h ↦ by have := congrFun (congrArg Prod.fst h) 1; revert this; decide, ?_⟩
    ext k <;> fin_cases k <;> decide
  · rw [zeroDivisorGraph_adj_iff_val_ne]
    rintro ⟨_, hmul⟩
    have h0 := congrFun (congrArg Prod.fst hmul) 1
    revert h0; decide
  · dsimp only
    rw [sdiff_adj, (twoDimDotProductGraphIso (Fin 2 → ZMod 2)).map_rel_iff,
      nonzeroZeroDivisorGraph_adj_twoDimDotProductGraphIso_iff,
      twoDimDotProductGraph_adj_iff_val_ne, nonzeroZeroDivisorGraph_adj_iff_val_ne]
    refine ⟨⟨fun h ↦ by have := congrFun (congrArg Prod.snd h) 0; revert this; decide,
        by ext k; fin_cases k <;> decide⟩,
      fun ⟨_, hmul⟩ ↦ by have h0 := congrFun (congrArg Prod.fst hmul) 1; revert h0; decide⟩
  · dsimp only
    rw [(twoDimDotProductGraphIso (Fin 2 → ZMod 2)).map_rel_iff,
      twoDimDotProductGraph_adj_iff_val_ne]
    rintro ⟨_, hdot⟩
    have h0 := congrFun hdot 0
    revert h0; decide

/-- Isolation witness in the extended zero-divisor graph: the identity element `1` of
`(Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)` is outside `Ring.nonZeroZeroDivisors` and hence isolated
in `Papers.arxiv_2207_11741.nonzeroZeroDivisorGraph`. -/
theorem isIsolated_nonzeroZeroDivisorGraph_fin_two_zmod_two_one :
    (nonzeroZeroDivisorGraph ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).IsIsolated
      ⟨1, one_ne_zero⟩ := by
  apply isIsolated_nonzeroZeroDivisorGraph_of_notMem
  rw [Ring.mem_nonZeroZeroDivisors_iff, not_and]
  rintro _ ⟨b, hb0, hmul⟩
  exact hb0 (by simpa using hmul)

end Papers.arxiv_2207_11741
