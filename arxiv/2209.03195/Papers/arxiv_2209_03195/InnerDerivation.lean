module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simion Breaz, Cristian Rafiliu,
   "Decompositions of matrices by using commutators", arXiv:2209.03195 (v1),
   https://arxiv.org/abs/2209.03195. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import Mathlib.Algebra.Polynomial.Splits
public import Papers.arxiv_2209_03195.MatrixCommutator

/-!
# Rings with a Surjective Inner Derivation, Nilpotent Subring Sums, and Braceable Subtrusses

This module formalizes Section 3.2 (*Rings with a surjective inner derivation*) of Simion Breaz and
Cristian Rafiliu, *Decompositions of matrices by using commutators* (`arXiv:2209.03195v1`), under
standard Lean axioms over arbitrary (not necessarily commutative) unital associative rings.

Over any ring `R` possessing a surjective inner derivation
`Papers.arxiv_2209_03195.innerDerivation r` (`s ↦ r * s - s * r`), we construct a uniform
invertible `3 × 3` matrix `U` realizing arbitrary pairs of upper-triangular and conjugated
diagonals, establish nilpotent subring (`Papers.arxiv_2209_03195.HasNilpotencyIndex 3`, under
sharp `[Nontrivial R]`) and braceable subtruss decompositions of `Matrix (Fin 3) (Fin 3) R`, prove
Mesyan's surjective inner derivation theorem (`Mesyan (2007), Proposition 12`) for endomorphism
rings of infinite-rank free modules, construct the unique maximal ideal
`Papers.arxiv_2209_03195.rankLtIdeal hV` of bounded-rank operators on an infinite-dimensional
vector space `V` together with simplicity and decompositions of
`Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV`, and deduce three-term central cubic
splitting-polynomial decompositions.

## Main declarations

- `Papers.arxiv_2209_03195.innerDerivation`, `Papers.arxiv_2209_03195.innerDerivation_mul`,
  `Papers.arxiv_2209_03195.isCommutator_innerDerivation`,
  `Papers.arxiv_2209_03195.isCommutator_of_surjective_innerDerivation`,
  `Papers.arxiv_2209_03195.surjective_innerDerivation_of_surjective`,
  `Papers.arxiv_2209_03195.surjective_innerDerivation_equiv_iff`.
- `Papers.arxiv_2209_03195.HasNilpotencyIndex`,
  `Papers.arxiv_2209_03195.hasNilpotencyIndex_three_iff`,
  `Papers.arxiv_2209_03195.HasNilpotencyIndex.isNilpotent`,
  `Papers.arxiv_2209_03195.map_powSucc`,
  `Papers.arxiv_2209_03195.hasNilpotencyIndex_map_equiv_iff`,
  `Papers.arxiv_2209_03195.IsNil`, `Papers.arxiv_2209_03195.isNil_of_isNilpotent`,
  `Papers.arxiv_2209_03195.HasNilpotencyIndex.isNil`.
- `Papers.arxiv_2209_03195.exists_isUpperTriangular_conj_antiDiagShearUnit_diag_eq`,
  `Papers.arxiv_2209_03195.exists_unit_forall_exists_isUpperTriangular_conj_diag_eq`.
- `Papers.arxiv_2209_03195.IsNil.isBraceable_oneAddSubtruss`,
  `Papers.arxiv_2209_03195.isBraceable_and_ternarySet_oneAddSubtruss_eq_univ`,
  `Papers.arxiv_2209_03195.isBraceable_and_ternarySet_oneAddSubtruss_eq_univ_of_sup_eq_top`.
- `Papers.arxiv_2209_03195.strictlyUpperTriangular3`,
  `Papers.arxiv_2209_03195.strictlyLowerTriangular3`,
  `Papers.arxiv_2209_03195.erratum_prop_inner_surj_punit_witness`,
  `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp`,
  `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ`.
- `Papers.arxiv_2209_03195.piAlgEquivMatrix`,
  `Papers.arxiv_2209_03195.exists_surjective_innerDerivation_finsupp_nat`,
  `Papers.arxiv_2209_03195.nontrivial_base_of_infinite`,
  `Papers.arxiv_2209_03195.nontrivial_module_of_infinite`,
  `Papers.arxiv_2209_03195.finsuppNatLinearEquiv`,
  `Papers.arxiv_2209_03195.finThreePiLinearEquiv`,
  `Papers.arxiv_2209_03195.matrixThreeAlgEquiv`,
  `Papers.arxiv_2209_03195.exists_surjective_innerDerivation_of_infinite`,
  `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_of_infinite`,
  `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ_of_infinite`.
- `Papers.arxiv_2209_03195.rankLtIdeal`, `Papers.arxiv_2209_03195.le_rankLtIdeal_of_ne_top`,
  `Papers.arxiv_2209_03195.isMaximal_rankLtIdeal`,
  `Papers.arxiv_2209_03195.isMaximal_iff_eq_rankLtIdeal`,
  `Papers.arxiv_2209_03195.isSimpleRing_quotient_rankLtIdeal`,
  `Papers.arxiv_2209_03195.quotientRankLtIdealEquivMatrixThree`,
  `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_quotient_rankLtIdeal`,
  `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ_quotient_rankLtIdeal`.
- `Papers.arxiv_2209_03195.exists_eq_C_mul_cubic_of_splits_of_degree_eq_three`,
  `Papers.arxiv_2209_03195.exists_eq_C_mul_cubic_of_splits_of_natDegree_eq_three`,
  `Papers.arxiv_2209_03195.exists_aeval_eq_zero_sum_of_splits_degree_three`,
  `Papers.arxiv_2209_03195.exists_aeval_eq_zero_sum_of_splits_natDegree_three`.
- `Papers.arxiv_2209_03195.infinite_chooseBasisIndex_finsupp_nat`,
  `Papers.arxiv_2209_03195.exists_noncomm_infinite_free_witness`,
  `Papers.arxiv_2209_03195.exists_simple_quotient_rat_witness`.

## Source correspondence

- `main.tex` (Section 3.2, lines 288–351, and lines 532–614):
  - Line 290: `Papers.arxiv_2209_03195.innerDerivation`,
    `Papers.arxiv_2209_03195.innerDerivation_mul`,
    `Papers.arxiv_2209_03195.isCommutator_of_surjective_innerDerivation`.
  - `\label{lem:ad-surj}`:
    `Papers.arxiv_2209_03195.exists_isUpperTriangular_conj_antiDiagShearUnit_diag_eq`,
    `Papers.arxiv_2209_03195.exists_unit_forall_exists_isUpperTriangular_conj_diag_eq`.
  - Line 302: `Papers.arxiv_2209_03195.IsNil`, `Papers.arxiv_2209_03195.HasNilpotencyIndex`.
  - `\label{lem:nilp-brace}`: `Papers.arxiv_2209_03195.IsNil.isBraceable_oneAddSubtruss`,
    `Papers.arxiv_2209_03195.isBraceable_and_ternarySet_oneAddSubtruss_eq_univ`,
    `Papers.arxiv_2209_03195.isBraceable_and_ternarySet_oneAddSubtruss_eq_univ_of_sup_eq_top`.
  - `\label{prop:inner-surj}`: `Papers.arxiv_2209_03195.erratum_prop_inner_surj_punit_witness`,
    `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp`,
    `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ`.
  - Line 335: `Papers.arxiv_2209_03195.rankLtIdeal`,
    `Papers.arxiv_2209_03195.le_rankLtIdeal_of_ne_top`,
    `Papers.arxiv_2209_03195.isMaximal_rankLtIdeal`,
    `Papers.arxiv_2209_03195.isMaximal_iff_eq_rankLtIdeal`,
    `Papers.arxiv_2209_03195.isSimpleRing_quotient_rankLtIdeal`.
  - `\label{cor:inf-rank}` & `Mesyan (2007), Proposition 12`:
    `Papers.arxiv_2209_03195.exists_surjective_innerDerivation_of_infinite`,
    `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_of_infinite`,
    `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ_of_infinite`,
    `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_quotient_rankLtIdeal`,
    `Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ_quotient_rankLtIdeal`.
  - Remark 3.7: `Papers.arxiv_2209_03195.exists_eq_C_mul_cubic_of_splits_of_degree_eq_three`,
    `Papers.arxiv_2209_03195.exists_aeval_eq_zero_sum_of_splits_degree_three`,
    `Papers.arxiv_2209_03195.exists_aeval_eq_zero_sum_of_splits_natDegree_three`.

## Formalization Notes

- **Erratum 1 (`\label{prop:inner-surj}` part (a), lines 318–322)**: In the trivial unital ring
  `R = PUnit` (`0 = 1`), `ad_0` is surjective, yet `M₃(PUnit)` is a subsingleton so every
  non-unital subring `S` satisfies `S² = 0`, refuting nilpotency index `3` (`S³ = 0` and `S² ≠ 0`;
  see `Papers.arxiv_2209_03195.erratum_prop_inner_surj_punit_witness`). Adding the sharp
  hypothesis `[Nontrivial R]` repairs part (a)
  (`Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp`), whereas part (b) holds
  unconditionally (`Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ`) and
  `\label{cor:inf-rank}` needs no extra hypothesis since infinite rank implies nontriviality.
-/

set_option linter.style.longFile 1700

@[expose] public section

namespace Papers.arxiv_2209_03195

open PaperLib (Truss Subtruss TrussEquiv)

/-! ### 1. Inner derivations of associative unital rings -/

section InnerDerivation

variable {R S : Type*} [Ring R] [Ring S]

/-- The inner derivation $\mathrm{ad}_r : R \to R$ associated to $r \in R$, sending
$s \mapsto r s - s r$. -/
def innerDerivation (r : R) : R →+ R where
  toFun s := r * s - s * r
  map_zero' := by simp
  map_add' x y := by noncomm_ring

/-- Function-level definitional expansion of `Papers.arxiv_2209_03195.innerDerivation`. -/
theorem innerDerivation_def (r : R) : (innerDerivation r : R → R) = fun s ↦ r * s - s * r := rfl

@[simp, grind =]
theorem innerDerivation_apply (r s : R) : innerDerivation r s = r * s - s * r := rfl

/-- Every element lies in the kernel of its own inner derivation: `ad_r(r) = 0`. -/
theorem innerDerivation_self (r : R) : innerDerivation r r = 0 := sub_self (r * r)

/-- The multiplicative identity `1` lies in the kernel of every inner derivation: `ad_r(1) = 0`. -/
theorem innerDerivation_one (r : R) : innerDerivation r 1 = 0 := by simp

@[simp] theorem innerDerivation_zero : innerDerivation (0 : R) = 0 := by ext s; simp

/-- Leibniz derivation identity $\mathrm{ad}_r(x y) = \mathrm{ad}_r(x) y + x\,\mathrm{ad}_r(y)$. -/
theorem innerDerivation_mul (r x y : R) :
    innerDerivation r (x * y) = innerDerivation r x * y + x * innerDerivation r y := by
  simp only [innerDerivation_apply]; noncomm_ring

/-- Every value in the image of `Papers.arxiv_2209_03195.innerDerivation r` is a commutator
in `R`. -/
theorem isCommutator_innerDerivation (r s : R) : IsCommutator (innerDerivation r s) :=
  isCommutator_iff.mpr ⟨r, s, rfl⟩

/-- If `Papers.arxiv_2209_03195.innerDerivation r` is surjective, then every element of `R` is a
commutator. -/
theorem isCommutator_of_surjective_innerDerivation {r : R}
    (hr : Function.Surjective (innerDerivation r)) (a : R) : IsCommutator a := by
  rcases hr a with ⟨s, rfl⟩
  exact isCommutator_innerDerivation r s

/-- Every ring homomorphism intertwines inner derivations. -/
theorem map_innerDerivation (f : R →+* S) (r s : R) :
    f (innerDerivation r s) = innerDerivation (f r) (f s) := by
  simp only [innerDerivation_apply, map_sub, map_mul]

/-- Surjectivity of `Papers.arxiv_2209_03195.innerDerivation r` pushes forward along any
surjective ring homomorphism `f : R →+* S` to `Papers.arxiv_2209_03195.innerDerivation (f r)`. -/
theorem surjective_innerDerivation_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    {r : R} (hr : Function.Surjective (innerDerivation r)) :
    Function.Surjective (innerDerivation (f r)) := by
  intro y
  rcases hf y with ⟨a, rfl⟩
  rcases hr a with ⟨s, rfl⟩
  exact ⟨f s, (map_innerDerivation f r s).symm⟩

/-- Existence of a surjective inner derivation pushes forward along any surjective `f : R →+* S`. -/
theorem exists_surjective_innerDerivation_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    (h : ∃ r : R, Function.Surjective (innerDerivation r)) :
    ∃ s : S, Function.Surjective (innerDerivation s) := by
  rcases h with ⟨r, hr⟩
  exact ⟨f r, surjective_innerDerivation_of_surjective hf hr⟩

/-- Ring isomorphisms preserve and reflect surjectivity of inner derivations. -/
theorem surjective_innerDerivation_equiv_iff (e : R ≃+* S) {r : R} :
    Function.Surjective (innerDerivation (e r)) ↔ Function.Surjective (innerDerivation r) := by
  refine ⟨fun h ↦ ?_, surjective_innerDerivation_of_surjective (f := e.toRingHom) e.surjective⟩
  have h' := surjective_innerDerivation_of_surjective (f := e.symm.toRingHom) e.symm.surjective h
  simpa using h'

/-- Existence of a surjective inner derivation is invariant under ring isomorphism. -/
theorem exists_surjective_innerDerivation_equiv_iff (e : R ≃+* S) :
    (∃ s : S, Function.Surjective (innerDerivation s)) ↔
      ∃ r : R, Function.Surjective (innerDerivation r) :=
  ⟨exists_surjective_innerDerivation_of_surjective (f := e.symm.toRingHom) e.symm.surjective,
    exists_surjective_innerDerivation_of_surjective (f := e.toRingHom) e.surjective⟩

end InnerDerivation

/-! ### 2. Nil non-unital subrings, nilpotency index `k`, and braceable coset subtrusses -/

section NilpotencyIndex

variable {R R' : Type*} [NonUnitalRing R] [NonUnitalRing R']

/-- A non-unital subring $S \subseteq R$ has **nilpotency index** $k \in \mathbb{N}$ if $k \ge 1$,
$S^k = 0$, and (when $k \ge 2$) $S^{k-1} \ne 0$, expressed via `NonUnitalSubring.powSucc` without
natural-number subtraction junk. -/
def HasNilpotencyIndex (S : NonUnitalSubring R) : ℕ → Prop
  | 0 => False
  | 1 => S = ⊥
  | m + 2 => S.powSucc (m + 1) = ⊥ ∧ S.powSucc m ≠ ⊥

@[simp, grind =] theorem hasNilpotencyIndex_zero (S : NonUnitalSubring R) :
    HasNilpotencyIndex S 0 ↔ False := Iff.rfl

@[simp, grind =] theorem hasNilpotencyIndex_one (S : NonUnitalSubring R) :
    HasNilpotencyIndex S 1 ↔ S = ⊥ := Iff.rfl

@[simp, grind =] theorem hasNilpotencyIndex_succ_succ (S : NonUnitalSubring R) (m : ℕ) :
    HasNilpotencyIndex S (m + 2) ↔ S.powSucc (m + 1) = ⊥ ∧ S.powSucc m ≠ ⊥ := Iff.rfl

@[grind =] theorem hasNilpotencyIndex_three_iff {S : NonUnitalSubring R} :
    HasNilpotencyIndex S 3 ↔ S.powSucc 2 = ⊥ ∧ S.powSucc 1 ≠ ⊥ := Iff.rfl

/-- Every non-unital subring possessing nilpotency index `k` satisfies `1 ≤ k`. -/
theorem HasNilpotencyIndex.one_le {S : NonUnitalSubring R} {k : ℕ}
    (h : HasNilpotencyIndex S k) : 1 ≤ k := by
  cases k with
  | zero => exact False.elim h
  | succ m => exact Nat.succ_pos m

/-- Every non-unital subring of nilpotency index `k` is nilpotent (`NonUnitalSubring.IsNilpotent`).
-/
theorem HasNilpotencyIndex.isNilpotent {S : NonUnitalSubring R} {k : ℕ}
    (h : HasNilpotencyIndex S k) : S.IsNilpotent := by
  cases k with
  | zero => exact False.elim h
  | succ m =>
    cases m with
    | zero =>
      exact NonUnitalSubring.isNilpotent_iff.mpr
        ⟨0, by rw [NonUnitalSubring.powSucc_zero, (hasNilpotencyIndex_one S).mp h]⟩
    | succ n =>
      exact NonUnitalSubring.isNilpotent_iff.mpr
        ⟨n + 1, ((hasNilpotencyIndex_succ_succ S n).mp h).1⟩

private theorem image_prodSet (f : R →ₙ+* R') (S : NonUnitalSubring R) :
    ∀ n : ℕ, (S.map f).prodSet n = f '' (S.prodSet n)
  | 0 => by
    rw [NonUnitalSubring.prodSet_zero, NonUnitalSubring.prodSet_zero, NonUnitalSubring.coe_map]
  | n + 1 => by
    ext z
    rw [NonUnitalSubring.prodSet_succ, NonUnitalSubring.prodSet_succ, image_prodSet f S n]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
        h ▸ ⟨x * y, ⟨x, hx, y, hy, rfl⟩, map_mul f x y⟩,
      fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
        h ▸ ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (map_mul f x y).symm⟩⟩

/-- Non-unital ring homomorphisms commute with the multiplicative power filtration `powSucc`. -/
theorem map_powSucc (f : R →ₙ+* R') (S : NonUnitalSubring R) (n : ℕ) :
    (S.map f).powSucc n = (S.powSucc n).map f := by
  apply NonUnitalSubring.toAddSubgroup_injective
  rw [NonUnitalSubring.toAddSubgroup_powSucc, image_prodSet f S n]
  change AddSubgroup.closure (f.toAddMonoidHom '' S.prodSet n) = _
  rw [← AddMonoidHom.map_closure f.toAddMonoidHom (S.prodSet n)]
  rfl

private theorem map_equiv_eq_bot_iff (e : R ≃+* R') (S : NonUnitalSubring R) :
    S.map (e : R →ₙ+* R') = ⊥ ↔ S = ⊥ := by
  simp only [eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, ?_⟩
  · have hex : e x ∈ (⊥ : NonUnitalSubring R') := h ⟨x, hx, rfl⟩
    rw [NonUnitalSubring.mem_bot] at hex ⊢
    exact e.injective (hex.trans (map_zero e).symm)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [NonUnitalSubring.mem_bot.mp (h hx), map_zero]
    exact zero_mem ⊥

/-- Nilpotency index `k` of a non-unital subring is invariant under ring isomorphism. -/
theorem hasNilpotencyIndex_map_equiv_iff (e : R ≃+* R') (S : NonUnitalSubring R) (k : ℕ) :
    HasNilpotencyIndex (S.map (e : R →ₙ+* R')) k ↔ HasNilpotencyIndex S k := by
  cases k with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => exact map_equiv_eq_bot_iff e S
    | succ n => simp only [hasNilpotencyIndex_succ_succ, map_powSucc, ne_eq, map_equiv_eq_bot_iff]

end NilpotencyIndex

section NilAndBraceable

variable {R S' : Type*} [Ring R] [Ring S']

/-- A non-unital subring $S$ of a unital ring $R$ is **nil** if every $s \in S$ is nilpotent. -/
def IsNil (S : NonUnitalSubring R) : Prop := ∀ s ∈ S, _root_.IsNilpotent s

theorem isNil_def (S : NonUnitalSubring R) : IsNil S = ∀ s ∈ S, _root_.IsNilpotent s := rfl

@[simp, grind =] theorem isNil_iff {S : NonUnitalSubring R} :
    IsNil S ↔ ∀ s ∈ S, _root_.IsNilpotent s := Iff.rfl

private theorem list_ofFn_const_prod {M : Type*} [Monoid M] (x : M) :
    ∀ m : ℕ, (List.ofFn fun _ : Fin m ↦ x).prod = x ^ m
  | 0 => by simp
  | m + 1 => by rw [List.ofFn_succ, List.prod_cons, list_ofFn_const_prod x m, pow_succ']

/-- Every nilpotent non-unital subring of a unital ring is nil. -/
theorem isNil_of_isNilpotent {S : NonUnitalSubring R} (hS : S.IsNilpotent) : IsNil S := by
  rcases NonUnitalSubring.isNilpotent_iff.mp hS with ⟨n, hn⟩
  rw [NonUnitalSubring.powSucc_eq_bot_iff_ofFn_prod] at hn
  exact fun s hs ↦ ⟨n + 1, list_ofFn_const_prod s (n + 1) ▸ hn (fun _ ↦ s) (fun _ ↦ hs)⟩

/-- Every non-unital subring of nilpotency index `k` in a unital ring is nil. -/
theorem HasNilpotencyIndex.isNil {S : NonUnitalSubring R} {k : ℕ}
    (h : HasNilpotencyIndex S k) : IsNil S :=
  isNil_of_isNilpotent h.isNilpotent

/-- Being a nil non-unital subring is invariant under ring isomorphism. -/
theorem isNil_map_equiv_iff (e : R ≃+* S') (S : NonUnitalSubring R) :
    IsNil (S.map (e : R →ₙ+* S')) ↔ IsNil S := by
  simp only [isNil_iff, NonUnitalSubring.mem_map]
  refine ⟨fun h s hs ↦ ?_, ?_⟩
  · rcases h (e s) ⟨s, hs, rfl⟩ with ⟨n, hn⟩
    exact ⟨n, e.injective (by rw [map_pow, hn, map_zero])⟩
  · rintro h _ ⟨s, hs, rfl⟩
    rcases h s hs with ⟨n, hn⟩
    change _root_.IsNilpotent (e s)
    exact ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- The affine coset `1 + S` of a non-unital subring `S ⊆ R` as a subtruss of `R`. -/
def _root_.NonUnitalSubring.oneAddSubtruss {R : Type*} [Ring R] (S : NonUnitalSubring R) :
    Subtruss R :=
  ⟨{x : R | x - 1 ∈ S},
    fun {x y z} hx hy hz ↦ by
      change PaperLib.AbelianHeap.heapOp x y z - 1 ∈ S
      rw [PaperLib.Ring.heapOp_apply]
      have h : x - y + z - 1 = (x - 1) - (y - 1) + (z - 1) := by abel
      rw [h]
      exact S.add_mem (S.sub_mem hx hy) hz,
    fun {x y} hx hy ↦ by
      change x * y - 1 ∈ S
      have h : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
      rw [h]
      exact S.add_mem (S.add_mem (S.mul_mem hx hy) hx) hy⟩

private theorem isBraceable_oneAddSubtruss_of_isNilpotent {R : Type*} [Ring R]
    {S : NonUnitalSubring R} (hS : ∀ s ∈ S, _root_.IsNilpotent s) :
    S.oneAddSubtruss.IsBraceable := by
  rw [Subtruss.isBraceable_iff]
  refine ⟨1, by change (1 : R) - 1 ∈ S; rw [sub_self]; exact S.zero_mem,
    fun x _ ↦ ⟨one_mul x, mul_one x⟩, fun x hx ↦ ?_⟩
  have hs : x - 1 ∈ S := hx
  rcases hS (x - 1) hs with ⟨n, hn⟩
  cases n with
  | zero =>
    have h10 : (1 : R) = 0 := by simpa using hn
    have : Subsingleton R := subsingleton_iff_zero_eq_one.mp h10.symm
    refine ⟨1, by change (1 : R) - 1 ∈ S; rw [sub_self]; exact S.zero_mem,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ m =>
    let s : R := x - 1
    let y : R := ∑ k ∈ Finset.range (m + 1), (-s) ^ k
    have hy_mem : y ∈ S.oneAddSubtruss := by
      change y - 1 ∈ S
      have hy_split : y = (∑ k ∈ Finset.range m, (-s) ^ (k + 1)) + 1 := by
        dsimp [y]
        rw [Finset.sum_range_succ', pow_zero]
      rw [hy_split, add_sub_cancel_right]
      have hpow_mem : ∀ k : ℕ, (-s) ^ (k + 1) ∈ S := by
        intro k
        induction k with
        | zero =>
          rw [zero_add, pow_one]
          exact S.neg_mem hs
        | succ l ih =>
          rw [pow_succ]
          exact S.mul_mem ih (S.neg_mem hs)
      exact sum_mem fun k _ ↦ hpow_mem k
    have hx_eq : x = 1 - (-s) := by dsimp [s]; abel
    have hpow : (-s) ^ (m + 1) = 0 := by rw [neg_pow, hn, mul_zero]
    refine ⟨y, hy_mem, ?_, ?_⟩
    · rw [hx_eq]
      dsimp [y]
      rw [← neg_sub (-s) 1, neg_mul, mul_geom_sum, hpow, zero_sub, neg_neg]
    · rw [hx_eq]
      dsimp [y]
      rw [← neg_sub (-s) 1, mul_neg, geom_sum_mul, hpow, zero_sub, neg_neg]

private theorem ternarySet_oneAddSubtruss_eq_univ {R : Type*} [Ring R]
    {S₁ S₂ S₃ : NonUnitalSubring R}
    (hSum : ∀ r : R, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, r = s₁ + s₂ + s₃) :
    Truss.ternarySet (S₁.oneAddSubtruss : Set R) (S₂.oneAddSubtruss : Set R)
      (S₃.oneAddSubtruss : Set R) = Set.univ := by
  ext r
  simp only [Set.mem_univ, iff_true, Truss.mem_ternarySet_iff, SetLike.mem_coe]
  rcases hSum (r - 1) with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, hr⟩
  refine ⟨1 + s₁, ?_, 1 - s₂, ?_, 1 + s₃, ?_, ?_⟩
  · change (1 + s₁) - 1 ∈ S₁; simpa using hs₁
  · change (1 - s₂) - 1 ∈ S₂; simpa using S₂.neg_mem hs₂
  · change (1 + s₃) - 1 ∈ S₃; simpa using hs₃
  · rw [PaperLib.Ring.heapOp_apply]
    calc
      (1 + s₁) - (1 - s₂) + (1 + s₃) = 1 + (s₁ + s₂ + s₃) := by abel
      _ = 1 + (r - 1) := by rw [← hr]
      _ = r := by abel

private theorem toAddSubgroup_sup_eq_top_imp_ternarySet_eq_univ {R : Type*} [Ring R]
    {S₁ S₂ S₃ : NonUnitalSubring R}
    (hSup : S₁.toAddSubgroup ⊔ S₂.toAddSubgroup ⊔ S₃.toAddSubgroup = ⊤) :
    Truss.ternarySet (S₁.oneAddSubtruss : Set R) (S₂.oneAddSubtruss : Set R)
      (S₃.oneAddSubtruss : Set R) = Set.univ := by
  refine ternarySet_oneAddSubtruss_eq_univ fun r ↦ ?_
  have hr : r ∈ S₁.toAddSubgroup ⊔ S₂.toAddSubgroup ⊔ S₃.toAddSubgroup := by
    rw [hSup]; exact trivial
  rcases AddSubgroup.mem_sup.mp hr with ⟨s₁₂, hs₁₂, s₃, hs₃, hr'⟩
  rcases AddSubgroup.mem_sup.mp hs₁₂ with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  exact ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, hr'.symm⟩

-- Corresponds to `\label{lem:nilp-brace}`, part 1.
/-- For any nil non-unital subring $S$ of a unital associative ring $R$, the affine coset $1 + S$ is
a braceable subtruss of the ring-induced truss $T(R)$. -/
theorem IsNil.isBraceable_oneAddSubtruss {S : NonUnitalSubring R} (hS : IsNil S) :
    S.oneAddSubtruss.IsBraceable :=
  isBraceable_oneAddSubtruss_of_isNilpotent (isNil_iff.mp hS)

-- Corresponds to `\label{lem:nilp-brace}`, combined statement.
/-- If $S_1, S_2, S_3$ are nil non-unital subrings of $R$ whose elements sum to all of $R$, then
$1 + S_1$, $1 + S_2$, and $1 + S_3$ are braceable subtrusses with $R = [1 + S_1, 1 + S_2, 1 + S_3]$.
-/
theorem isBraceable_and_ternarySet_oneAddSubtruss_eq_univ {S₁ S₂ S₃ : NonUnitalSubring R}
    (h₁ : IsNil S₁) (h₂ : IsNil S₂) (h₃ : IsNil S₃)
    (hSum : ∀ r : R, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, r = s₁ + s₂ + s₃) :
    S₁.oneAddSubtruss.IsBraceable ∧ S₂.oneAddSubtruss.IsBraceable ∧
      S₃.oneAddSubtruss.IsBraceable ∧
      Truss.ternarySet (S₁.oneAddSubtruss : Set R) (S₂.oneAddSubtruss : Set R)
        (S₃.oneAddSubtruss : Set R) = Set.univ :=
  ⟨h₁.isBraceable_oneAddSubtruss, h₂.isBraceable_oneAddSubtruss, h₃.isBraceable_oneAddSubtruss,
    ternarySet_oneAddSubtruss_eq_univ hSum⟩

/-- Additive-subgroup join form of `isBraceable_and_ternarySet_oneAddSubtruss_eq_univ`. -/
theorem isBraceable_and_ternarySet_oneAddSubtruss_eq_univ_of_sup_eq_top
    {S₁ S₂ S₃ : NonUnitalSubring R} (h₁ : IsNil S₁) (h₂ : IsNil S₂) (h₃ : IsNil S₃)
    (hSup : S₁.toAddSubgroup ⊔ S₂.toAddSubgroup ⊔ S₃.toAddSubgroup = ⊤) :
    S₁.oneAddSubtruss.IsBraceable ∧ S₂.oneAddSubtruss.IsBraceable ∧
      S₃.oneAddSubtruss.IsBraceable ∧
      Truss.ternarySet (S₁.oneAddSubtruss : Set R) (S₂.oneAddSubtruss : Set R)
        (S₃.oneAddSubtruss : Set R) = Set.univ :=
  ⟨h₁.isBraceable_oneAddSubtruss, h₂.isBraceable_oneAddSubtruss, h₃.isBraceable_oneAddSubtruss,
    toAddSubgroup_sup_eq_top_imp_ternarySet_eq_univ hSup⟩

end NilAndBraceable

/-! ### 3. Uniform `3 × 3` conjugation, Erratum 1 disproof, and `3 × 3` matrix decompositions -/

section SurjectiveInnerDerivation

variable {R : Type*} [Ring R]

@[elab_as_elim]
private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- If `Papers.arxiv_2209_03195.innerDerivation r` is surjective on `R`, then
`Papers.arxiv_2209_03195.antiDiagShearUnit r` conjugates upper triangular `3 × 3` matrices with
diagonal `![s, t, u]` to any prescribed diagonal `![a, b, c]`. -/
theorem exists_isUpperTriangular_conj_antiDiagShearUnit_diag_eq {r : R}
    (hr : Function.Surjective (innerDerivation r)) (a b c s t u : R) :
    ∃ T : Matrix (Fin 3) (Fin 3) R,
      T.IsUpperTriangular ∧ T.diag = ![s, t, u] ∧
        ((antiDiagShearUnit r : Matrix (Fin 3) (Fin 3) R) * T *
          (↑(antiDiagShearUnit r)⁻¹ : Matrix (Fin 3) (Fin 3) R)).diag = ![a, b, c] := by
  rcases hr ((a - u) + (b - t) + (c - s)) with ⟨q, hq⟩
  rw [innerDerivation_apply] at hq
  let r₀ : R := (a - u) - r * q
  let p : R := (b - t) + r₀ + q
  refine ⟨upperTri3 s t u p q r₀, isUpperTriangular_upperTri3 s t u p q r₀,
    diag_upperTri3 s t u p q r₀, ?_⟩
  rw [conj_antiDiagShearUnit_upperTri3_diag]
  ext i
  refine forall_fin_three ?_ ?_ ?_ i
  · change r * q + r₀ + u = a; dsimp [r₀]; abel
  · change p - q - r₀ + t = b; dsimp [p, r₀]; abel
  · change -p + q - q * r + s = c
    dsimp [p, r₀]
    calc
      -((b - t) + (a - u - r * q) + q) + q - q * r + s
        = -(a - u) - (b - t) + (r * q - q * r) + s := by abel
      _ = -(a - u) - (b - t) + (a - u + (b - t) + (c - s)) + s := by rw [hq]
      _ = c := by abel

-- Corresponds to `\label{lem:ad-surj}`.
/-- Over a unital associative ring `R` possessing a surjective inner derivation, there exists a
single invertible `3 × 3` matrix `U` such that for all `a, b, c, s, t, u : R`, some upper triangular
matrix `T` satisfies `T.diag = ![s, t, u]` and `(U * T * U⁻¹).diag = ![a, b, c]`. -/
theorem exists_unit_forall_exists_isUpperTriangular_conj_diag_eq
    (h : ∃ r : R, Function.Surjective (innerDerivation r)) :
    ∃ U : (Matrix (Fin 3) (Fin 3) R)ˣ,
      ∀ a b c s t u : R,
        ∃ T : Matrix (Fin 3) (Fin 3) R,
          T.IsUpperTriangular ∧ T.diag = ![s, t, u] ∧
            ((U : Matrix (Fin 3) (Fin 3) R) * T *
              (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)).diag = ![a, b, c] := by
  rcases h with ⟨r, hr⟩
  exact ⟨antiDiagShearUnit r, exists_isUpperTriangular_conj_antiDiagShearUnit_diag_eq hr⟩

variable (R) in
/-- The non-unital subring $S_u \subseteq M_3(R)$ of strictly upper triangular $3 \times 3$
matrices. -/
def strictlyUpperTriangular3 : NonUnitalSubring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∀ i j : Fin 3, j ≤ i → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  neg_mem' {A} hA i j hij := by simp [hA i j hij]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : k ≤ i
    · rw [hA i k hik, zero_mul]
    · rw [hB k j (hij.trans (le_of_not_ge hik)), mul_zero]

variable (R) in
/-- Carrier set expansion of `Papers.arxiv_2209_03195.strictlyUpperTriangular3`. -/
theorem strictlyUpperTriangular3_def :
    (strictlyUpperTriangular3 R : Set (Matrix (Fin 3) (Fin 3) R)) =
      {M | ∀ i j : Fin 3, j ≤ i → M i j = 0} := rfl

@[simp, grind =] theorem mem_strictlyUpperTriangular3_iff {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ strictlyUpperTriangular3 R ↔ ∀ i j : Fin 3, j ≤ i → M i j = 0 := Iff.rfl

variable (R) in
/-- The non-unital subring $S_\ell \subseteq M_3(R)$ of strictly lower triangular $3 \times 3$
matrices. -/
def strictlyLowerTriangular3 : NonUnitalSubring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∀ i j : Fin 3, i ≤ j → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  neg_mem' {A} hA i j hij := by simp [hA i j hij]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i ≤ k
    · rw [hA i k hik, zero_mul]
    · rw [hB k j ((le_of_not_ge hik).trans hij), mul_zero]

variable (R) in
/-- Carrier set expansion of `Papers.arxiv_2209_03195.strictlyLowerTriangular3`. -/
theorem strictlyLowerTriangular3_def :
    (strictlyLowerTriangular3 R : Set (Matrix (Fin 3) (Fin 3) R)) =
      {M | ∀ i j : Fin 3, i ≤ j → M i j = 0} := rfl

@[simp, grind =] theorem mem_strictlyLowerTriangular3_iff {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ strictlyLowerTriangular3 R ↔ ∀ i j : Fin 3, i ≤ j → M i j = 0 := Iff.rfl

/-- Over any unital associative ring `R`, `(strictlyUpperTriangular3 R).powSucc 2 = ⊥`. -/
theorem powSucc_two_strictlyUpperTriangular3 :
    (strictlyUpperTriangular3 R).powSucc 2 = ⊥ := by
  rw [NonUnitalSubring.powSucc_eq_bot_iff_ofFn_prod]
  intro f hf
  simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  ext i l
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hij : j ≤ i
  · rw [hf 0 i j hij, zero_mul]
  · by_cases hjk : k ≤ j
    · rw [hf 1 j k hjk, zero_mul, mul_zero]
    · by_cases hkl : l ≤ k
      · rw [hf 2 k l hkl, mul_zero, mul_zero]
      · omega

/-- Over any unital associative ring `R`, `(strictlyLowerTriangular3 R).powSucc 2 = ⊥`. -/
theorem powSucc_two_strictlyLowerTriangular3 :
    (strictlyLowerTriangular3 R).powSucc 2 = ⊥ := by
  rw [NonUnitalSubring.powSucc_eq_bot_iff_ofFn_prod]
  intro f hf
  simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  ext i l
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hij : i ≤ j
  · rw [hf 0 i j hij, zero_mul]
  · by_cases hjk : j ≤ k
    · rw [hf 1 j k hjk, zero_mul, mul_zero]
    · by_cases hkl : k ≤ l
      · rw [hf 2 k l hkl, mul_zero, mul_zero]
      · omega

/-- Over any unital associative ring `R`, `strictlyUpperTriangular3 R` is nil. -/
theorem isNil_strictlyUpperTriangular3 : IsNil (strictlyUpperTriangular3 R) :=
  isNil_of_isNilpotent (NonUnitalSubring.isNilpotent_iff.mpr ⟨2,
    powSucc_two_strictlyUpperTriangular3⟩)

/-- Over any unital associative ring `R`, `strictlyLowerTriangular3 R` is nil. -/
theorem isNil_strictlyLowerTriangular3 : IsNil (strictlyLowerTriangular3 R) :=
  isNil_of_isNilpotent (NonUnitalSubring.isNilpotent_iff.mpr ⟨2,
    powSucc_two_strictlyLowerTriangular3⟩)

/-- Over a nontrivial unital associative ring `R`, `strictlyUpperTriangular3 R` has nilpotency
index `3`. -/
theorem hasNilpotencyIndex_three_strictlyUpperTriangular3 [Nontrivial R] :
    HasNilpotencyIndex (strictlyUpperTriangular3 R) 3 := by
  refine ⟨powSucc_two_strictlyUpperTriangular3, fun hbot ↦ ?_⟩
  let E₀₁ : Matrix (Fin 3) (Fin 3) R := Matrix.single 0 1 1
  let E₁₂ : Matrix (Fin 3) (Fin 3) R := Matrix.single 1 2 1
  have h01 : E₀₁ ∈ strictlyUpperTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E₀₁] at hij ⊢
  have h12 : E₁₂ ∈ strictlyUpperTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E₁₂] at hij ⊢
  have hprod : E₀₁ * E₁₂ ∈ (strictlyUpperTriangular3 R).powSucc 1 := by
    apply NonUnitalSubring.prodSet_subset_powSucc
    rw [NonUnitalSubring.prodSet_succ, NonUnitalSubring.prodSet_zero]
    exact ⟨E₀₁, h01, E₁₂, h12, rfl⟩
  rw [hbot, NonUnitalSubring.mem_bot] at hprod
  have h02 : (E₀₁ * E₁₂) 0 2 = 0 := congr_fun (congr_fun hprod 0) 2
  simp [E₀₁, E₁₂] at h02

/-- Over a nontrivial unital associative ring `R`, `strictlyLowerTriangular3 R` has nilpotency
index `3`. -/
theorem hasNilpotencyIndex_three_strictlyLowerTriangular3 [Nontrivial R] :
    HasNilpotencyIndex (strictlyLowerTriangular3 R) 3 := by
  refine ⟨powSucc_two_strictlyLowerTriangular3, fun hbot ↦ ?_⟩
  let E₂₁ : Matrix (Fin 3) (Fin 3) R := Matrix.single 2 1 1
  let E₁₀ : Matrix (Fin 3) (Fin 3) R := Matrix.single 1 0 1
  have h21 : E₂₁ ∈ strictlyLowerTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E₂₁] at hij ⊢
  have h10 : E₁₀ ∈ strictlyLowerTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E₁₀] at hij ⊢
  have hprod : E₂₁ * E₁₀ ∈ (strictlyLowerTriangular3 R).powSucc 1 := by
    apply NonUnitalSubring.prodSet_subset_powSucc
    rw [NonUnitalSubring.prodSet_succ, NonUnitalSubring.prodSet_zero]
    exact ⟨E₂₁, h21, E₁₀, h10, rfl⟩
  rw [hbot, NonUnitalSubring.mem_bot] at hprod
  have h20 : (E₂₁ * E₁₀) 2 0 = 0 := congr_fun (congr_fun hprod 2) 0
  simp [E₂₁, E₁₀] at h20

private def conjUnitsRingEquiv {A : Type*} [Ring A] (u : Aˣ) : A ≃+* A where
  toFun x := (u : A) * x * (↑u⁻¹ : A)
  invFun x := (↑u⁻¹ : A) * x * (u : A)
  left_inv x := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  right_inv x := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  map_mul' x y := by
    calc
      (u : A) * (x * y) * (↑u⁻¹ : A)
        = (u : A) * x * ((↑u⁻¹ : A) * (u : A)) * y * (↑u⁻¹ : A) := by
          rw [Units.inv_mul]; noncomm_ring
      _ = ((u : A) * x * (↑u⁻¹ : A)) * ((u : A) * y * (↑u⁻¹ : A)) := by noncomm_ring
  map_add' x y := by noncomm_ring

private theorem strictlyUpper_add_decomp_of_surjective_innerDerivation
    (h : ∃ r : R, Function.Surjective (innerDerivation r)) :
    ∃ U : (Matrix (Fin 3) (Fin 3) R)ˣ,
      ∀ A : Matrix (Fin 3) (Fin 3) R,
        ∃ s₁ ∈ strictlyUpperTriangular3 R,
        ∃ s₂ ∈ strictlyLowerTriangular3 R,
        ∃ s₃ ∈ (strictlyUpperTriangular3 R).map
          (conjUnitsRingEquiv U : Matrix (Fin 3) (Fin 3) R →ₙ+* Matrix (Fin 3) (Fin 3) R),
          A = s₁ + s₂ + s₃ := by
  rcases exists_unit_forall_exists_isUpperTriangular_conj_diag_eq h with ⟨U, hU⟩
  refine ⟨U, fun A ↦ ?_⟩
  rcases hU (A 0 0) (A 1 1) (A 2 2) 0 0 0 with ⟨T, hT_up, hT_diag, hconj_diag⟩
  have hT_mem : T ∈ strictlyUpperTriangular3 R := fun i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact hT_up hlt
    · have hdi := congr_fun hT_diag j; fin_cases j <;> simpa using hdi
  let C : Matrix (Fin 3) (Fin 3) R :=
    (U : Matrix (Fin 3) (Fin 3) R) * T * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)
  let B : Matrix (Fin 3) (Fin 3) R := A - C
  have hC0 : C 0 0 = A 0 0 := congr_fun hconj_diag 0
  have hC1 : C 1 1 = A 1 1 := congr_fun hconj_diag 1
  have hC2 : C 2 2 = A 2 2 := congr_fun hconj_diag 2
  let Tu : Matrix (Fin 3) (Fin 3) R := upperTri3 0 0 0 (B 0 1) (B 0 2) (B 1 2)
  let Tl : Matrix (Fin 3) (Fin 3) R := lowerTri3 0 0 0 (B 1 0) (B 2 0) (B 2 1)
  have hTu : Tu ∈ strictlyUpperTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Tu] at hij ⊢
  have hTl : Tl ∈ strictlyLowerTriangular3 R := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Tl] at hij ⊢
  refine ⟨Tu, hTu, Tl, hTl, C, ⟨T, hT_mem, rfl⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.add_apply, Matrix.sub_apply, Tu,
      Tl, B, hC0, hC1, hC2, upperTri3_apply_zero_zero, upperTri3_apply_zero_one,
      upperTri3_apply_zero_two, upperTri3_apply_one_zero, upperTri3_apply_one_one,
      upperTri3_apply_one_two, upperTri3_apply_two_zero, upperTri3_apply_two_one,
      upperTri3_apply_two_two, lowerTri3_apply_zero_zero, lowerTri3_apply_zero_one,
      lowerTri3_apply_zero_two, lowerTri3_apply_one_zero, lowerTri3_apply_one_one,
      lowerTri3_apply_one_two, lowerTri3_apply_two_zero, lowerTri3_apply_two_one,
      lowerTri3_apply_two_two] <;>
    abel

-- Erratum 1 disproof (`\label{prop:inner-surj}` part (a) without `[Nontrivial R]`).
/-- Counterexample to the unguarded statement of `M₃(R)` decomposing into three subrings of
nilpotency index `3`: the trivial unital ring `PUnit` admits a surjective inner derivation, yet
`Matrix (Fin 3) (Fin 3) PUnit` possesses no non-unital subring of nilpotency index `3`. -/
theorem erratum_prop_inner_surj_punit_witness :
    (∃ r : PUnit, Function.Surjective (innerDerivation r)) ∧
    ¬ ∃ S₁ S₂ S₃ : NonUnitalSubring (Matrix (Fin 3) (Fin 3) PUnit),
        HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ A : Matrix (Fin 3) (Fin 3) PUnit,
          ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, A = s₁ + s₂ + s₃ := by
  refine ⟨⟨PUnit.unit, fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩, ?_⟩
  rintro ⟨S₁, _, _, h₁, _, _, _⟩
  exact (hasNilpotencyIndex_three_iff.mp h₁).2
    (eq_bot_iff.mpr fun A _ ↦ NonUnitalSubring.mem_bot.mpr (Subsingleton.elim A 0))

-- Corresponds to `\label{prop:inner-surj}` part (a), repaired with `[Nontrivial R]`.
/-- Over any nontrivial unital associative ring `R` possessing a surjective inner derivation, the
matrix ring `Matrix (Fin 3) (Fin 3) R` decomposes as a sum of three nilpotent non-unital subrings
of exact nilpotency index `3`. -/
theorem exists_hasNilpotencyIndex_three_add_decomp [Nontrivial R]
    (h : ∃ r : R, Function.Surjective (innerDerivation r)) :
    ∃ S₁ S₂ S₃ : NonUnitalSubring (Matrix (Fin 3) (Fin 3) R),
      HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ A : Matrix (Fin 3) (Fin 3) R,
          ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, A = s₁ + s₂ + s₃ := by
  rcases strictlyUpper_add_decomp_of_surjective_innerDerivation h with ⟨U, hdecomp⟩
  refine ⟨strictlyUpperTriangular3 R, strictlyLowerTriangular3 R,
    (strictlyUpperTriangular3 R).map
      (conjUnitsRingEquiv U : Matrix (Fin 3) (Fin 3) R →ₙ+* Matrix (Fin 3) (Fin 3) R),
    hasNilpotencyIndex_three_strictlyUpperTriangular3,
    hasNilpotencyIndex_three_strictlyLowerTriangular3,
    (hasNilpotencyIndex_map_equiv_iff (conjUnitsRingEquiv U)
      (strictlyUpperTriangular3 R) 3).mpr hasNilpotencyIndex_three_strictlyUpperTriangular3,
    hdecomp⟩

-- Corresponds to `\label{prop:inner-surj}` part (b), unconditional over `[Ring R]`.
/-- Over any unital associative ring `R` possessing a surjective inner derivation, there exist three
braceable subtrusses `K, L, M` of `Matrix (Fin 3) (Fin 3) R` with `[K, L, M] = Set.univ`. -/
theorem exists_isBraceable_ternarySet_eq_univ
    (h : ∃ r : R, Function.Surjective (innerDerivation r)) :
    ∃ K L M : Subtruss (Matrix (Fin 3) (Fin 3) R),
      K.IsBraceable ∧ L.IsBraceable ∧ M.IsBraceable ∧
        Truss.ternarySet (K : Set (Matrix (Fin 3) (Fin 3) R))
          (L : Set (Matrix (Fin 3) (Fin 3) R))
          (M : Set (Matrix (Fin 3) (Fin 3) R)) = Set.univ := by
  rcases strictlyUpper_add_decomp_of_surjective_innerDerivation h with ⟨U, hdecomp⟩
  let S₃ := (strictlyUpperTriangular3 R).map
    (conjUnitsRingEquiv U : Matrix (Fin 3) (Fin 3) R →ₙ+* Matrix (Fin 3) (Fin 3) R)
  have h₃ : IsNil S₃ :=
    (isNil_map_equiv_iff (conjUnitsRingEquiv U)
      (strictlyUpperTriangular3 R)).mpr isNil_strictlyUpperTriangular3
  rcases isBraceable_and_ternarySet_oneAddSubtruss_eq_univ
      isNil_strictlyUpperTriangular3 isNil_strictlyLowerTriangular3 h₃ hdecomp with
    ⟨hK, hL, hM, huniv⟩
  exact ⟨(strictlyUpperTriangular3 R).oneAddSubtruss,
    (strictlyLowerTriangular3 R).oneAddSubtruss, S₃.oneAddSubtruss, hK, hL, hM, huniv⟩

end SurjectiveInnerDerivation

/-! ### 4. Mesyan's surjective inner derivation and `End_R(F)` of infinite-rank free modules -/

section EndMatrixEquiv

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Canonical `Subring.center R`-algebra isomorphism between `Module.End R (n → M)` and
`Matrix n n (Module.End R M)` for any finite index type `n`, over any unital associative ring `R`.
-/
def piAlgEquivMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    Module.End R (n → M) ≃ₐ[Subring.center R] Matrix n n (Module.End R M) where
  toFun Φ :=
    Matrix.of fun i j ↦ (LinearMap.proj i).comp (Φ.comp (LinearMap.single R (fun _ : n ↦ M) j))
  invFun A :=
    { toFun := fun v i ↦ ∑ j : n, A i j (v j)
      map_add' := fun v w ↦ by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by ext i; simp [Finset.smul_sum] }
  left_inv Φ := LinearMap.ext fun v ↦ funext fun i ↦ by
    dsimp
    have hv : (∑ j : n, LinearMap.single R (fun _ : n ↦ M) j (v j)) = v := by
      ext k; simp [Pi.single_apply]
    calc
      (∑ j : n, Φ (LinearMap.single R (fun _ : n ↦ M) j (v j)) i)
        = (∑ j : n, Φ (LinearMap.single R (fun _ : n ↦ M) j (v j))) i :=
          (Finset.sum_apply i _ _).symm
      _ = Φ (∑ j : n, LinearMap.single R (fun _ : n ↦ M) j (v j)) i := by rw [← map_sum]
      _ = Φ v i := by rw [hv]
  right_inv A := by
    ext i j m
    change ∑ k : n, (A i k) ((Pi.single j m : n → M) k) = (A i j) m
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, map_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  map_mul' Φ Ψ := by
    ext i j m
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    change Φ (Ψ (Pi.single j m)) i = ∑ k : n, Φ ((Pi.single k (Ψ (Pi.single j m) k) : n → M)) i
    have hΨ : (∑ k : n, LinearMap.single R (fun _ : n ↦ M) k (Ψ (Pi.single j m) k)) =
        Ψ (Pi.single j m) := by
      ext k; simp [Pi.single_apply]
    calc
      Φ (Ψ (Pi.single j m)) i
        = Φ (∑ k : n, LinearMap.single R (fun _ : n ↦ M) k (Ψ (Pi.single j m) k)) i := by
          rw [hΨ]
      _ = (∑ k : n, Φ (LinearMap.single R (fun _ : n ↦ M) k (Ψ (Pi.single j m) k))) i := by
        rw [map_sum]
      _ = ∑ k : n, Φ ((Pi.single k (Ψ (Pi.single j m) k) : n → M)) i := Finset.sum_apply i _ _
  map_add' _ _ := by ext i j m; rfl
  commutes' c := by
    ext i j m
    by_cases hij : i = j
    · subst hij; simp [Matrix.algebraMap_matrix_apply, Module.algebraMap_end_apply]
    · simp [Matrix.algebraMap_matrix_apply, Module.algebraMap_end_apply, hij]

@[simp, grind =]
theorem piAlgEquivMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Module.End R (n → M)) (i j : n) (m : M) :
    piAlgEquivMatrix n Φ i j m = Φ (Pi.single j m) i := rfl

@[simp, grind =]
theorem piAlgEquivMatrix_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (Module.End R M)) (v : n → M) (i : n) :
    (piAlgEquivMatrix n).symm A v i = ∑ j : n, A i j (v j) := rfl

-- Mesyan (2007), Proposition 12 (countable direct-sum model).
/-- Every endomorphism of `ℕ →₀ M` lies in the image of the inner derivation attached to the
backward unilateral shift. -/
theorem exists_surjective_innerDerivation_finsupp_nat :
    ∃ r : Module.End R (ℕ →₀ M), Function.Surjective (innerDerivation r) := by
  let bwd : Module.End R (ℕ →₀ M) :=
    Finsupp.lsum ℕ fun n ↦ match n with | 0 => 0 | k + 1 => Finsupp.lsingle k
  let fwd : Module.End R (ℕ →₀ M) := Finsupp.lsum ℕ fun n ↦ Finsupp.lsingle (n + 1)
  have hbwd_zero : bwd.comp (Finsupp.lsingle 0) = 0 := by simp [bwd]
  have hbwd_succ : ∀ k : ℕ, bwd.comp (Finsupp.lsingle (k + 1)) = Finsupp.lsingle k :=
    fun k ↦ by simp [bwd]
  have hfwd : ∀ n : ℕ, fwd.comp (Finsupp.lsingle n) = Finsupp.lsingle (n + 1) :=
    fun n ↦ by simp [fwd]
  have hbwd_fwd : bwd.comp fwd = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro n
    rw [LinearMap.comp_assoc, hfwd n, hbwd_succ n, LinearMap.id_comp]
  refine ⟨bwd, fun f ↦ ?_⟩
  let g : ℕ → (M →ₗ[R] (ℕ →₀ M)) :=
    Nat.rec (fwd.comp (f.comp (Finsupp.lsingle 0)))
      (fun n gn ↦ fwd.comp (gn + f.comp (Finsupp.lsingle (n + 1))))
  let s : Module.End R (ℕ →₀ M) := Finsupp.lsum ℕ g
  have hs : ∀ n : ℕ, s.comp (Finsupp.lsingle n) = g n := fun n ↦ by simp [s]
  refine ⟨s, ?_⟩
  rw [innerDerivation_apply]
  change bwd.comp s - s.comp bwd = f
  apply Finsupp.lhom_ext'; intro n
  rw [LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  cases n with
  | zero =>
    rw [hs 0, hbwd_zero, LinearMap.comp_zero, sub_zero]
    change bwd.comp (fwd.comp (f.comp (Finsupp.lsingle 0))) = f.comp (Finsupp.lsingle 0)
    rw [← LinearMap.comp_assoc, hbwd_fwd, LinearMap.id_comp]
  | succ k =>
    rw [hs (k + 1), hbwd_succ k, hs k]
    change bwd.comp (fwd.comp (g k + f.comp (Finsupp.lsingle (k + 1)))) - g k =
      f.comp (Finsupp.lsingle (k + 1))
    rw [← LinearMap.comp_assoc, hbwd_fwd, LinearMap.id_comp, add_sub_cancel_left]

end EndMatrixEquiv

section InfiniteFree

variable {R F : Type*} [Ring R] [AddCommGroup F] [Module R F] [Module.Free R F]

/-- If `F` is a free `R`-module with infinite `ChooseBasisIndex R F`, then `F` is nontrivial. -/
theorem nontrivial_module_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) : Nontrivial F := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have : Module.Finite R F := ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
  have : Fintype (Module.Free.ChooseBasisIndex R F) := Module.Free.ChooseBasisIndex.fintype R F
  exact not_finite (Module.Free.ChooseBasisIndex R F)

/-- If `F` is a free `R`-module with infinite `ChooseBasisIndex R F`, then `R` is nontrivial. -/
theorem nontrivial_base_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) : Nontrivial R := by
  have : Nontrivial F := nontrivial_module_of_infinite hF
  rcases exists_ne (0 : F) with ⟨x, hx⟩
  exact ⟨⟨1, 0, fun h10 ↦ hx (by rw [← one_smul R x, h10, zero_smul])⟩⟩

/-- If `F` is a free `R`-module with infinite `ChooseBasisIndex R F`, then `Module.End R F` is
nontrivial. -/
theorem nontrivial_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) : Nontrivial (Module.End R F) := by
  have : Nontrivial F := nontrivial_module_of_infinite hF
  rcases exists_ne (0 : F) with ⟨x, hx⟩
  exact ⟨⟨LinearMap.id, 0, fun h ↦ hx (LinearMap.congr_fun h x)⟩⟩

/-- Any free `R`-module `F` of infinite rank is `R`-linearly isomorphic to `ℕ →₀ F`. -/
noncomputable def finsuppNatLinearEquiv
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) : (ℕ →₀ F) ≃ₗ[R] F := by
  let ι := Module.Free.ChooseBasisIndex R F
  let b : Module.Basis ι R F := Module.Free.chooseBasis R F
  have hcard : Cardinal.mk (ℕ × ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk ι)
  let e : ℕ × ι ≃ ι := Classical.choice (Cardinal.eq.mp hcard)
  exact (Finsupp.mapRange.linearEquiv b.repr).trans
    ((Finsupp.curryLinearEquiv R).symm.trans ((Finsupp.domLCongr e).trans b.repr.symm))

/-- Any free `R`-module `F` of infinite rank is `R`-linearly isomorphic to `Fin 3 → F`. -/
noncomputable def finThreePiLinearEquiv
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) : (Fin 3 → F) ≃ₗ[R] F := by
  let ι := Module.Free.ChooseBasisIndex R F
  let b : Module.Basis ι R F := Module.Free.chooseBasis R F
  have hcard : Cardinal.mk (Fin 3 × ι) = Cardinal.mk ι := by
    have hι : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
    rw [Cardinal.mk_prod, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero,
      Cardinal.mul_eq_max_of_aleph0_le_right (by norm_num) hι,
      max_eq_right ((Cardinal.natCast_le_aleph0 (n := 3)).trans hι)]
  let e : Fin 3 × ι ≃ ι := Classical.choice (Cardinal.eq.mp hcard)
  exact (Finsupp.linearEquivFunOnFinite R F (Fin 3)).symm.trans
    ((Finsupp.mapRange.linearEquiv b.repr).trans
      ((Finsupp.curryLinearEquiv R).symm.trans ((Finsupp.domLCongr e).trans b.repr.symm)))

/-- For any free `R`-module `F` of infinite rank over a unital associative ring `R`,
`Module.End R F` is isomorphic as a `Subring.center R`-algebra to
`Matrix (Fin 3) (Fin 3) (Module.End R F)`. -/
noncomputable def matrixThreeAlgEquiv
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) :
    Module.End R F ≃ₐ[Subring.center R] Matrix (Fin 3) (Fin 3) (Module.End R F) :=
  (LinearEquiv.conjAlgEquiv (Subring.center R) (finThreePiLinearEquiv hF).symm).trans
    (piAlgEquivMatrix (Fin 3))

-- Mesyan (2007), Proposition 12 (cited at line 345 of `main.tex`).
/-- **Mesyan's surjective inner derivation theorem**: for any free `R`-module `F` of infinite rank
over an arbitrary unital associative ring `R`, `Module.End R F` admits a surjective inner
derivation. -/
theorem exists_surjective_innerDerivation_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) :
    ∃ r : Module.End R F, Function.Surjective (innerDerivation r) :=
  (exists_surjective_innerDerivation_equiv_iff
    (LinearEquiv.conjAlgEquiv (Subring.center R) (finsuppNatLinearEquiv hF)).toRingEquiv).mpr
    exists_surjective_innerDerivation_finsupp_nat

private theorem exists_hasNilpotencyIndex_three_of_equiv_matrixThree {E : Type*} [Ring E]
    [Nontrivial E] (hSurj : ∃ r : E, Function.Surjective (innerDerivation r))
    (Φ : E ≃+* Matrix (Fin 3) (Fin 3) E) :
    ∃ S₁ S₂ S₃ : NonUnitalSubring E,
      HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ f : E, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, f = s₁ + s₂ + s₃ := by
  rcases exists_hasNilpotencyIndex_three_add_decomp hSurj with
    ⟨T₁, T₂, T₃, h₁, h₂, h₃, hSum⟩
  refine ⟨T₁.map (Φ.symm : Matrix (Fin 3) (Fin 3) E →ₙ+* E),
    T₂.map (Φ.symm : Matrix (Fin 3) (Fin 3) E →ₙ+* E),
    T₃.map (Φ.symm : Matrix (Fin 3) (Fin 3) E →ₙ+* E),
    (hasNilpotencyIndex_map_equiv_iff Φ.symm T₁ 3).mpr h₁,
    (hasNilpotencyIndex_map_equiv_iff Φ.symm T₂ 3).mpr h₂,
    (hasNilpotencyIndex_map_equiv_iff Φ.symm T₃ 3).mpr h₃, fun f ↦ ?_⟩
  rcases hSum (Φ f) with ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, hEq⟩
  refine ⟨Φ.symm t₁, ⟨t₁, ht₁, rfl⟩, Φ.symm t₂, ⟨t₂, ht₂, rfl⟩, Φ.symm t₃, ⟨t₃, ht₃, rfl⟩, ?_⟩
  rw [← map_add, ← map_add, ← hEq, Φ.symm_apply_apply]

private theorem exists_isBraceable_ternarySet_eq_univ_of_equiv_matrixThree {E : Type*} [Ring E]
    (hSurj : ∃ r : E, Function.Surjective (innerDerivation r))
    (Φ : E ≃+* Matrix (Fin 3) (Fin 3) E) :
    ∃ K L M : Subtruss E,
      K.IsBraceable ∧ L.IsBraceable ∧ M.IsBraceable ∧
        Truss.ternarySet (K : Set E) (L : Set E) (M : Set E) = Set.univ := by
  rcases exists_isBraceable_ternarySet_eq_univ hSurj with ⟨K₀, L₀, M₀, hK₀, hL₀, hM₀, hU⟩
  let e : TrussEquiv (Matrix (Fin 3) (Fin 3) E) E := PaperLib.RingEquiv.toTrussEquiv Φ.symm
  refine ⟨K₀.map e.toTrussHom, L₀.map e.toTrussHom, M₀.map e.toTrussHom,
    (Subtruss.isBraceable_map_equiv_iff e K₀).mpr hK₀,
    (Subtruss.isBraceable_map_equiv_iff e L₀).mpr hL₀,
    (Subtruss.isBraceable_map_equiv_iff e M₀).mpr hM₀, ?_⟩
  simp only [Subtruss.coe_map, TrussEquiv.coe_toTrussHom]
  exact (e.ternarySet_eq_univ_iff (K₀ : Set _) (L₀ : Set _) (M₀ : Set _)).mpr hU

-- Corresponds to `\label{cor:inf-rank}` part (a), first claim.
/-- If `F` is a free `R`-module of infinite rank over a unital associative ring `R`, then
`Module.End R F` is a sum of three nilpotent non-unital subrings of exact nilpotency index `3`. -/
theorem exists_hasNilpotencyIndex_three_add_decomp_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) :
    ∃ S₁ S₂ S₃ : NonUnitalSubring (Module.End R F),
      HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ f : Module.End R F, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, f = s₁ + s₂ + s₃ := by
  have : Nontrivial (Module.End R F) := nontrivial_of_infinite hF
  exact exists_hasNilpotencyIndex_three_of_equiv_matrixThree
    (exists_surjective_innerDerivation_of_infinite hF) (matrixThreeAlgEquiv hF).toRingEquiv

-- Corresponds to `\label{cor:inf-rank}` part (a), second claim.
/-- If `F` is a free `R`-module of infinite rank over a unital associative ring `R`, then there
exist three braceable subtrusses `K, L, M` of `Module.End R F` with `[K, L, M] = Set.univ`. -/
theorem exists_isBraceable_ternarySet_eq_univ_of_infinite
    (hF : Infinite (Module.Free.ChooseBasisIndex R F)) :
    ∃ K L M : Subtruss (Module.End R F),
      K.IsBraceable ∧ L.IsBraceable ∧ M.IsBraceable ∧
        Truss.ternarySet (K : Set (Module.End R F)) (L : Set (Module.End R F))
          (M : Set (Module.End R F)) = Set.univ :=
  exists_isBraceable_ternarySet_eq_univ_of_equiv_matrixThree
    (exists_surjective_innerDerivation_of_infinite hF) (matrixThreeAlgEquiv hF).toRingEquiv

end InfiniteFree

/-! ### 5. Maximal ideal of bounded-rank endomorphisms and simple quotient decompositions -/

section InfiniteVectorSpace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem aleph0_le_rank_of_not_finiteDimensional (hV : ¬ FiniteDimensional K V) :
    Cardinal.aleph0 ≤ Module.rank K V := by
  rw [← not_lt]
  exact fun hlt ↦ hV (Module.rank_lt_aleph0_iff.mp hlt)

/-- If a `K`-vector space `V` is not finite-dimensional, then `Module.Free.ChooseBasisIndex K V` is
infinite. -/
theorem infinite_chooseBasisIndex_of_not_finiteDimensional (hV : ¬ FiniteDimensional K V) :
    Infinite (Module.Free.ChooseBasisIndex K V) := by
  rw [← not_finite_iff_infinite]
  exact fun hfin ↦ hV (Module.Finite.of_basis (Module.Free.chooseBasis K V))

private theorem rank_sup_le_add (p q : Submodule K V) :
    Module.rank K ↥(p ⊔ q) ≤ Module.rank K p + Module.rank K q := by
  let φ : (p × q) →ₗ[K] ↥(p ⊔ q) :=
    LinearMap.codRestrict (p ⊔ q) (p.subtype.coprod q.subtype) fun x ↦
      Submodule.add_mem_sup x.1.2 x.2.2
  have hsurj : Function.Surjective φ := fun ⟨_, hz⟩ ↦ by
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact (LinearMap.rank_le_of_surjective φ hsurj).trans_eq rank_prod'

-- Corresponds to line 335: $I = \{f \in \mathrm{End}_F(V) \mid \dim(\mathrm{Im}(f)) < \dim(V)\}$.
/-- For an infinite-dimensional vector space `V` over a field `K`,
`Papers.arxiv_2209_03195.rankLtIdeal hV` is the two-sided ideal
$\{f \in \mathrm{End}_K(V) \mid \dim_K(\mathrm{Im}(f)) < \dim_K(V)\}$ of linear endomorphisms of
strictly smaller image rank than `V`. -/
def rankLtIdeal (hV : ¬ FiniteDimensional K V) : TwoSidedIdeal (Module.End K V) :=
  TwoSidedIdeal.mk'
    {f : Module.End K V | Module.rank K (LinearMap.range f) < Module.rank K V}
    (by
      change Module.rank K (LinearMap.range (0 : Module.End K V)) < Module.rank K V
      rw [LinearMap.range_zero, rank_bot]
      exact Cardinal.aleph0_pos.trans_le (aleph0_le_rank_of_not_finiteDimensional hV))
    (fun {f g} hf hg ↦ by
      have hsub : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
        rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
      exact ((Submodule.rank_mono hsub).trans (rank_sup_le_add _ _)).trans_lt
        (Cardinal.add_lt_of_lt (aleph0_le_rank_of_not_finiteDimensional hV) hf hg))
    (fun {f} hf ↦ by
      change Module.rank K (LinearMap.range (-f)) < Module.rank K V
      rwa [LinearMap.range_neg])
    (fun {r f} hf ↦ by
      change Module.rank K (LinearMap.range (r.comp f)) < Module.rank K V
      rw [LinearMap.range_comp]
      exact (rank_map_le r (LinearMap.range f)).trans_lt hf)
    (fun {f r} hf ↦ by
      change Module.rank K (LinearMap.range (f.comp r)) < Module.rank K V
      have hsub : LinearMap.range (f.comp r) ≤ LinearMap.range f := by
        rintro _ ⟨x, rfl⟩; exact ⟨r x, rfl⟩
      exact (Submodule.rank_mono hsub).trans_lt hf)

/-- Carrier set expansion of `Papers.arxiv_2209_03195.rankLtIdeal`. -/
theorem rankLtIdeal_def (hV : ¬ FiniteDimensional K V) :
    (rankLtIdeal hV : Set (Module.End K V)) =
      {f : Module.End K V | Module.rank K (LinearMap.range f) < Module.rank K V} := by
  ext f; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

@[simp, grind =]
theorem mem_rankLtIdeal_iff (hV : ¬ FiniteDimensional K V) {f : Module.End K V} :
    f ∈ rankLtIdeal hV ↔ Module.rank K (LinearMap.range f) < Module.rank K V :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- The identity endomorphism does not belong to `Papers.arxiv_2209_03195.rankLtIdeal hV`. -/
theorem one_notMem_rankLtIdeal (hV : ¬ FiniteDimensional K V) :
    (1 : Module.End K V) ∉ rankLtIdeal hV := by
  rw [mem_rankLtIdeal_iff, Module.End.one_eq_id, LinearMap.range_id, rank_top]
  exact lt_irrefl _

/-- `Papers.arxiv_2209_03195.rankLtIdeal hV` is a proper two-sided ideal of `Module.End K V`. -/
theorem rankLtIdeal_ne_top (hV : ¬ FiniteDimensional K V) : rankLtIdeal hV ≠ ⊤ :=
  fun htop ↦ one_notMem_rankLtIdeal hV (htop ▸ TwoSidedIdeal.mem_top _)

private theorem exists_mul_eq_one_of_notMem_rankLtIdeal {hV : ¬ FiniteDimensional K V}
    {f : Module.End K V} (hf : f ∉ rankLtIdeal hV) :
    ∃ L R : Module.End K V, L * f * R = 1 := by
  rw [mem_rankLtIdeal_iff, not_lt] at hf
  have hrank : Module.rank K (LinearMap.range f) = Module.rank K V :=
    le_antisymm (rank_range_le f) hf
  let e : LinearMap.range f ≃ₗ[K] V := Classical.choice (nonempty_linearEquiv_of_rank_eq hrank)
  rcases f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict with ⟨s, hs⟩
  rcases (LinearMap.range f).subtype.exists_leftInverse_of_injective
      (LinearMap.range f).ker_subtype with ⟨π, hπ⟩
  refine ⟨e.toLinearMap.comp π, s.comp e.symm.toLinearMap, ?_⟩
  change ((e.toLinearMap.comp π).comp f).comp (s.comp e.symm.toLinearMap) = LinearMap.id
  ext v
  have h1 : f.rangeRestrict (s (e.symm v)) = e.symm v := LinearMap.congr_fun hs (e.symm v)
  have h2 : π ((LinearMap.range f).subtype (e.symm v)) = e.symm v :=
    LinearMap.congr_fun hπ (e.symm v)
  calc
    e (π (f (s (e.symm v))))
      = e (π ((LinearMap.range f).subtype (f.rangeRestrict (s (e.symm v))))) := rfl
    _ = e (π ((LinearMap.range f).subtype (e.symm v))) := by rw [h1]
    _ = e (e.symm v) := by rw [h2]
    _ = v := e.apply_symm_apply v

/-- Every proper two-sided ideal of `Module.End K V` is contained in
`Papers.arxiv_2209_03195.rankLtIdeal hV`. -/
theorem le_rankLtIdeal_of_ne_top (hV : ¬ FiniteDimensional K V)
    {J : TwoSidedIdeal (Module.End K V)} (hJ : J ≠ ⊤) : J ≤ rankLtIdeal hV := by
  intro f hfJ
  by_contra hfI
  rcases exists_mul_eq_one_of_notMem_rankLtIdeal hfI with ⟨L, R, hLR⟩
  exact hJ (J.one_mem_iff.mp (hLR ▸ J.mul_mem_right (L * f) R (J.mul_mem_left L f hfJ)))

-- Corresponds to line 335: "$I$ is the maximal ideal of $\mathrm{End}_F(V)$".
/-- For an infinite-dimensional vector space `V` over a field `K`,
`Papers.arxiv_2209_03195.rankLtIdeal hV` is a maximal two-sided ideal of `Module.End K V`. -/
instance isMaximal_rankLtIdeal (hV : ¬ FiniteDimensional K V) :
    (rankLtIdeal hV).IsMaximal :=
  TwoSidedIdeal.isMaximal_iff.mpr
    ⟨rankLtIdeal_ne_top hV, fun _ hlt ↦
      by_contra fun hJ ↦ hlt.not_ge (le_rankLtIdeal_of_ne_top hV hJ)⟩

/-- `Papers.arxiv_2209_03195.rankLtIdeal hV` is the unique maximal two-sided ideal of
`Module.End K V`. -/
theorem isMaximal_iff_eq_rankLtIdeal (hV : ¬ FiniteDimensional K V)
    {M : TwoSidedIdeal (Module.End K V)} : M.IsMaximal ↔ M = rankLtIdeal hV :=
  ⟨fun hM ↦ hM.eq_of_le (rankLtIdeal_ne_top hV) (le_rankLtIdeal_of_ne_top hV hM.ne_top),
    fun h ↦ h ▸ isMaximal_rankLtIdeal hV⟩

-- Corresponds to line 335: "Therefore, the quotient ring $\mathrm{End}_F(V)/I$ is a simple ring."
/-- For an infinite-dimensional vector space `V` over a field `K`, the quotient ring
`Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV` is a simple ring. -/
theorem isSimpleRing_quotient_rankLtIdeal (hV : ¬ FiniteDimensional K V) :
    IsSimpleRing (Module.End K V ⧸ rankLtIdeal hV) :=
  let _ := isMaximal_rankLtIdeal hV
  inferInstance

private theorem mkRingHom_surjective {A : Type*} [Ring A] (I : TwoSidedIdeal A) :
    Function.Surjective (TwoSidedIdeal.Quotient.mkRingHom I) := by
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact TwoSidedIdeal.Quotient.mk_surjective I

/-- For an infinite-dimensional vector space `V` over a field `K`, the simple quotient ring
`Q = Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV` is ring-isomorphic to
`Matrix (Fin 3) (Fin 3) Q`. -/
noncomputable def quotientRankLtIdealEquivMatrixThree (hV : ¬ FiniteDimensional K V) :
    (Module.End K V ⧸ rankLtIdeal hV) ≃+*
      Matrix (Fin 3) (Fin 3) (Module.End K V ⧸ rankLtIdeal hV) := by
  let I := rankLtIdeal hV
  have hInf : Infinite (Module.Free.ChooseBasisIndex K V) :=
    infinite_chooseBasisIndex_of_not_finiteDimensional hV
  let Φ : Module.End K V ≃+* Matrix (Fin 3) (Fin 3) (Module.End K V) :=
    (matrixThreeAlgEquiv hInf).toRingEquiv
  let π : Module.End K V →+* Module.End K V ⧸ I := TwoSidedIdeal.Quotient.mkRingHom I
  let ψ : Module.End K V →+* Matrix (Fin 3) (Fin 3) (Module.End K V ⧸ I) :=
    (RingHom.mapMatrix π).comp Φ.toRingHom
  have hψ_surj : Function.Surjective ψ := fun A ↦ by
    choose B hB using fun i j ↦ mkRingHom_surjective I (A i j)
    refine ⟨Φ.symm (Matrix.of B), ?_⟩
    ext i j
    change π (Φ (Φ.symm (Matrix.of B)) i j) = A i j
    rw [Φ.apply_symm_apply, Matrix.of_apply, hB i j]
  have hcomap_max : ((I.matrix (Fin 3)).comap Φ.toRingHom.toNonUnitalRingHom).IsMaximal := by
    rw [TwoSidedIdeal.isMaximal_iff]
    let Φn := Φ.toRingHom.toNonUnitalRingHom
    let Φsn := Φ.symm.toRingHom.toNonUnitalRingHom
    have hM : (I.matrix (Fin 3)).IsMaximal :=
      (TwoSidedIdeal.matrix_isMaximal_iff (n := Fin 3)).mpr (isMaximal_rankLtIdeal hV)
    refine ⟨fun htop ↦ hM.ne_top ?_, fun J hlt ↦ ?_⟩
    · rw [← TwoSidedIdeal.one_mem_iff]
      have h1 : (1 : Module.End K V) ∈ (I.matrix (Fin 3)).comap Φn := htop ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_comap] at h1
      change Φ 1 ∈ I.matrix (Fin 3) at h1
      rwa [map_one] at h1
    · let W := J.comap Φsn
      have hle : I.matrix (Fin 3) ≤ W := fun A hA ↦ by
        rw [TwoSidedIdeal.mem_comap]
        apply hlt.le
        rw [TwoSidedIdeal.mem_comap]
        change Φ (Φ.symm A) ∈ I.matrix (Fin 3)
        rwa [Φ.apply_symm_apply]
      have hne : I.matrix (Fin 3) ≠ W := fun heq ↦ hlt.ne <| le_antisymm hlt.le fun x hx ↦ by
        have hxW : Φ x ∈ W := by
          rw [TwoSidedIdeal.mem_comap]
          change Φ.symm (Φ x) ∈ J
          rwa [Φ.symm_apply_apply]
        rw [← heq] at hxW
        rw [TwoSidedIdeal.mem_comap]
        exact hxW
      have hW_top : W = ⊤ := hM.isCoatom.2 W (lt_of_le_of_ne hle hne)
      rw [← TwoSidedIdeal.one_mem_iff]
      have h1 : (1 : Matrix (Fin 3) (Fin 3) (Module.End K V)) ∈ W :=
        hW_top ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_comap] at h1
      change Φ.symm 1 ∈ J at h1
      rwa [map_one] at h1
  have hcomap_eq : (I.matrix (Fin 3)).comap Φ.toRingHom.toNonUnitalRingHom = I :=
    (isMaximal_iff_eq_rankLtIdeal hV).mp hcomap_max
  have hπ : ∀ x : Module.End K V, π x = TwoSidedIdeal.Quotient.mk I x :=
    congr_fun (TwoSidedIdeal.Quotient.coe_mkRingHom I)
  have hker_eq : TwoSidedIdeal.ker ψ.toNonUnitalRingHom = I := by
    ext f
    rw [TwoSidedIdeal.mem_ker]
    refine Iff.trans ?_ (SetLike.ext_iff.mp hcomap_eq f)
    rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_matrix]
    refine ⟨fun hf i j ↦ ?_, fun hf ↦ ?_⟩
    · have hij : π (Φ f i j) = 0 := congr_fun (congr_fun hf i) j
      rw [hπ] at hij
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hij
    · ext i j
      change π (Φ f i j) = 0
      rw [hπ]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hf i j)
  exact (TwoSidedIdeal.quotEquivOfEq hker_eq.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective ψ.toNonUnitalRingHom hψ_surj)

-- Corresponds to `\label{cor:inf-rank}` part (b), first claim.
/-- For an infinite-dimensional vector space `V` over a field `K`, the simple quotient ring
`Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV` is a sum of three nilpotent non-unital
subrings of exact nilpotency index `3`. -/
theorem exists_hasNilpotencyIndex_three_add_decomp_quotient_rankLtIdeal
    (hV : ¬ FiniteDimensional K V) :
    ∃ S₁ S₂ S₃ : NonUnitalSubring (Module.End K V ⧸ rankLtIdeal hV),
      HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ q : Module.End K V ⧸ rankLtIdeal hV,
          ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, q = s₁ + s₂ + s₃ := by
  have : IsSimpleRing (Module.End K V ⧸ rankLtIdeal hV) := isSimpleRing_quotient_rankLtIdeal hV
  have hSurjQ : ∃ q : Module.End K V ⧸ rankLtIdeal hV,
      Function.Surjective (innerDerivation q) :=
    exists_surjective_innerDerivation_of_surjective (mkRingHom_surjective (rankLtIdeal hV))
      (exists_surjective_innerDerivation_of_infinite
        (infinite_chooseBasisIndex_of_not_finiteDimensional hV))
  exact exists_hasNilpotencyIndex_three_of_equiv_matrixThree hSurjQ
    (quotientRankLtIdealEquivMatrixThree hV)

-- Corresponds to `\label{cor:inf-rank}` part (b), second claim.
/-- For an infinite-dimensional vector space `V` over a field `K`, there exist three braceable
subtrusses `K_t, L_t, M_t` of `Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV` whose
pointwise ternary heap product `[K_t, L_t, M_t]` equals the entire simple quotient ring. -/
theorem exists_isBraceable_ternarySet_eq_univ_quotient_rankLtIdeal
    (hV : ¬ FiniteDimensional K V) :
    ∃ K_t L_t M_t : Subtruss (Module.End K V ⧸ rankLtIdeal hV),
      K_t.IsBraceable ∧ L_t.IsBraceable ∧ M_t.IsBraceable ∧
        Truss.ternarySet (K_t : Set (Module.End K V ⧸ rankLtIdeal hV))
          (L_t : Set (Module.End K V ⧸ rankLtIdeal hV))
          (M_t : Set (Module.End K V ⧸ rankLtIdeal hV)) = Set.univ := by
  have hSurjQ : ∃ q : Module.End K V ⧸ rankLtIdeal hV,
      Function.Surjective (innerDerivation q) :=
    exists_surjective_innerDerivation_of_surjective (mkRingHom_surjective (rankLtIdeal hV))
      (exists_surjective_innerDerivation_of_infinite
        (infinite_chooseBasisIndex_of_not_finiteDimensional hV))
  exact exists_isBraceable_ternarySet_eq_univ_of_equiv_matrixThree hSurjQ
    (quotientRankLtIdealEquivMatrixThree hV)

end InfiniteVectorSpace

/-! ### 6. Central cubic splitting-polynomial decompositions (Remark 3.7) -/

section CubicSplits

open Polynomial

variable {A : Type*} [CommRing A]

private theorem degree_C_mul_monic {c : A} (hc : c ≠ 0) {P : Polynomial A} (hP : P.Monic) :
    (C c * P).degree = (P.natDegree : WithBot ℕ) := by
  have hne : C c * P ≠ 0 := fun h0 ↦ hc <| by
    have hcoeff : (C c * P).coeff P.natDegree = 0 := by rw [h0, coeff_zero]
    rwa [coeff_C_mul, coeff_natDegree, hP.leadingCoeff, mul_one] at hcoeff
  have hnat : (C c * P).natDegree = P.natDegree :=
    le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hN, mul_zero])
      (le_natDegree_of_ne_zero <| by
        rw [coeff_C_mul, coeff_natDegree, hP.leadingCoeff, mul_one]; exact hc)
  rw [degree_eq_natDegree hne, hnat]

private theorem monic_and_natDegree_multiset_prod_X_sub_C [Nontrivial A] (m : Multiset A) :
    ((m.map (X - C ·)).prod).Monic ∧ ((m.map (X - C ·)).prod).natDegree = Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact ⟨(monic_X_sub_C a).mul ih.1,
      by rw [(monic_X_sub_C a).natDegree_mul ih.1, natDegree_X_sub_C, ih.2, add_comm]⟩

private theorem multiset_card_three {α : Type*} {m : Multiset α} (hm : Multiset.card m = 3) :
    ∃ s t u : α, m = s ::ₘ t ::ₘ {u} := by
  rcases m.empty_or_exists_mem with rfl | ⟨s, hs⟩
  · simp at hm
  obtain ⟨m₁, rfl⟩ := Multiset.exists_cons_of_mem hs
  rw [Multiset.card_cons] at hm
  rcases m₁.empty_or_exists_mem with rfl | ⟨t, ht⟩
  · simp at hm
  obtain ⟨m₂, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [Multiset.card_cons] at hm
  rcases Multiset.card_eq_one.mp (by omega : Multiset.card m₂ = 1) with ⟨u, rfl⟩
  exact ⟨s, t, u, rfl⟩

/-- Every splitting polynomial `q` of degree `3` over an arbitrary commutative ring `A` factors as
`C c * (X - C s) * (X - C t) * (X - C u)` with `c ≠ 0`. -/
theorem exists_eq_C_mul_cubic_of_splits_of_degree_eq_three {q : Polynomial A}
    (hsplit : q.Splits) (hdeg : q.degree = 3) :
    ∃ c s t u : A, c ≠ 0 ∧ q = C c * (X - C s) * (X - C t) * (X - C u) := by
  rcases splits_iff_exists_multiset.mp hsplit with ⟨m, hm⟩
  have hlc : q.leadingCoeff ≠ 0 := fun h0 ↦ by
    rw [leadingCoeff_eq_zero.mp h0, degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have : Nontrivial A := ⟨⟨q.leadingCoeff, 0, hlc⟩⟩
  obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_multiset_prod_X_sub_C m
  have hcard3 : Multiset.card m = 3 := by
    have hd : (C q.leadingCoeff * (m.map (X - C ·)).prod).degree = (Multiset.card m : WithBot ℕ) :=
      (degree_C_mul_monic hlc hP_monic).trans (congrArg _ hP_deg)
    rw [← hm, hdeg] at hd
    exact Nat.cast_injective (WithBot.coe_inj.mp hd.symm)
  rcases multiset_card_three hcard3 with ⟨s, t, u, rfl⟩
  refine ⟨q.leadingCoeff, s, t, u, hlc, ?_⟩
  calc
    q = C q.leadingCoeff * (Multiset.map (X - C ·) (s ::ₘ t ::ₘ {u})).prod := hm
    _ = C q.leadingCoeff * (X - C s) * (X - C t) * (X - C u) := by
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, mul_assoc]

/-- Every splitting polynomial `q` of `natDegree = 3` over an arbitrary commutative ring `A` factors
as `C c * (X - C s) * (X - C t) * (X - C u)` with `c ≠ 0`. -/
theorem exists_eq_C_mul_cubic_of_splits_of_natDegree_eq_three {q : Polynomial A}
    (hsplit : q.Splits) (hdeg : q.natDegree = 3) :
    ∃ c s t u : A, c ≠ 0 ∧ q = C c * (X - C s) * (X - C t) * (X - C u) := by
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  exact exists_eq_C_mul_cubic_of_splits_of_degree_eq_three hsplit
    (by rw [degree_eq_natDegree hq0, hdeg]; rfl)

end CubicSplits

section CenterHelpers

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem algebraMap_center_mem_center_end (c : Subring.center R) :
    algebraMap (Subring.center R) (Module.End R M) c ∈ Subring.center (Module.End R M) := by
  rw [Subring.mem_center_iff]
  intro g
  ext v
  change g (algebraMap (Subring.center R) (Module.End R M) c v) =
    algebraMap (Subring.center R) (Module.End R M) c (g v)
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
  exact g.map_smul (c : R) v

private theorem algebraMap_center_matrix_eq_scalar (c : Subring.center R) :
    algebraMap (Subring.center R) (Matrix (Fin 3) (Fin 3) (Module.End R M)) c =
      Matrix.scalar (Fin 3) (algebraMap (Subring.center R) (Module.End R M) c) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.algebraMap_matrix_apply]
  · simp [Matrix.algebraMap_matrix_apply, hij]

end CenterHelpers

section CubicSplittingDecomp

variable {R F : Type*} [Ring R] [AddCommGroup F] [Module R F] [Module.Free R F]

-- Corresponds to Remark 3.7 (lines 349–351 & lines 534–614 of `main.tex`).
/-- For any free `R`-module `F` of infinite rank over a unital associative ring `R` and any three
splitting polynomials `p 0, p 1, p 2` of degree `3` over `Subring.center R`, every endomorphism
`α : Module.End R F` decomposes as `α_decomp 0 + α_decomp 1 + α_decomp 2` with
`Polynomial.aeval (α_decomp i) (p i) = 0` for all `i : Fin 3`. -/
theorem exists_aeval_eq_zero_sum_of_splits_degree_three
    (hF : Infinite (Module.Free.ChooseBasisIndex R F))
    (p : Fin 3 → Polynomial (Subring.center R))
    (hp : ∀ i : Fin 3, (p i).Splits ∧ (p i).degree = 3)
    (α : Module.End R F) :
    ∃ α_decomp : Fin 3 → Module.End R F,
      α = α_decomp 0 + α_decomp 1 + α_decomp 2 ∧
        ∀ i : Fin 3, Polynomial.aeval (α_decomp i) (p i) = 0 := by
  choose c s t u _ hfac using fun i ↦
    exists_eq_C_mul_cubic_of_splits_of_degree_eq_three (hp i).1 (hp i).2
  let Φ := matrixThreeAlgEquiv hF
  rcases exists_surjective_innerDerivation_of_infinite hF with ⟨r₀, hr₀⟩
  let sE : Fin 3 → Module.End R F := fun i ↦ algebraMap (Subring.center R) (Module.End R F) (s i)
  let tE : Fin 3 → Module.End R F := fun i ↦ algebraMap (Subring.center R) (Module.End R F) (t i)
  let uE : Fin 3 → Module.End R F := fun i ↦ algebraMap (Subring.center R) (Module.End R F) (u i)
  have hcomm : IsCommutator ((Φ α).trace - ∑ k : Fin 3, (sE k + tE k + uE k)) :=
    isCommutator_of_surjective_innerDerivation hr₀ _
  rcases exists_cubic_annihilated_sum_of_trace (Φ α) sE tE uE
      (algebraMap_center_mem_center_end (s 0))
      (algebraMap_center_mem_center_end (t 0))
      (algebraMap_center_mem_center_end (u 0)) hcomm with
    ⟨B, hB_sum, hB_cubic⟩
  refine ⟨fun i ↦ Φ.symm (B i), ?_, fun i ↦ ?_⟩
  · rw [← map_add, ← map_add, ← hB_sum, Φ.symm_apply_apply]
  · have hBi : Polynomial.aeval (B i) (p i) = 0 := by
      rw [hfac i]
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        algebraMap_center_matrix_eq_scalar]
      have hzero := hB_cubic i
      dsimp only [sE, tE, uE] at hzero
      rw [mul_assoc (Matrix.scalar (Fin 3) _), mul_assoc (Matrix.scalar (Fin 3) _), hzero, mul_zero]
    change (Polynomial.aeval (Φ.symm.toAlgHom (B i))) (p i) = 0
    rw [Polynomial.aeval_algHom_apply Φ.symm.toAlgHom (B i) (p i), hBi, map_zero]

/-- `Polynomial.natDegree = 3` variant of
`Papers.arxiv_2209_03195.exists_aeval_eq_zero_sum_of_splits_degree_three` for splitting cubic
polynomials over `Subring.center R`. -/
theorem exists_aeval_eq_zero_sum_of_splits_natDegree_three
    (hF : Infinite (Module.Free.ChooseBasisIndex R F))
    (p : Fin 3 → Polynomial (Subring.center R))
    (hp : ∀ i : Fin 3, (p i).Splits ∧ (p i).natDegree = 3)
    (α : Module.End R F) :
    ∃ α_decomp : Fin 3 → Module.End R F,
      α = α_decomp 0 + α_decomp 1 + α_decomp 2 ∧
        ∀ i : Fin 3, Polynomial.aeval (α_decomp i) (p i) = 0 := by
  refine exists_aeval_eq_zero_sum_of_splits_degree_three hF p (fun i ↦ ⟨(hp i).1, ?_⟩) α
  have hne : p i ≠ 0 := fun h0 ↦ by
    have hd := (hp i).2; rw [h0, Polynomial.natDegree_zero] at hd; omega
  rw [Polynomial.degree_eq_natDegree hne, (hp i).2]; rfl

end CubicSplittingDecomp

/-! ### 7. Intended-domain non-vacuity witnesses -/

/-- Over any nontrivial unital associative ring `R`, `ℕ →₀ R` is not finitely generated. -/
theorem not_finite_finsupp_nat (R : Type*) [Ring R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ →₀ R) := by
  rintro ⟨⟨s, hs⟩⟩
  let N : ℕ := ∑ f ∈ s, (f.support.sup id + 1)
  have hN_zero : ∀ g ∈ Submodule.span R (s : Set (ℕ →₀ R)), g N = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      have hf_mem : f ∈ s := Finset.mem_coe.mp hf
      by_contra hne
      have hle_sup : N ≤ f.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      have hterm_le : f.support.sup id + 1 ≤ N :=
        Finset.single_le_sum (f := fun h : ℕ →₀ R ↦ h.support.sup id + 1)
          (fun _ _ ↦ Nat.zero_le _) hf_mem
      omega
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have h1 : (Finsupp.single N (1 : R)) N = 0 :=
    hN_zero (Finsupp.single N 1) (hs.symm ▸ Submodule.mem_top)
  simp at h1

/-- Over any nontrivial unital associative ring `R`, `Module.Free.ChooseBasisIndex R (ℕ →₀ R)` is
infinite. -/
theorem infinite_chooseBasisIndex_finsupp_nat (R : Type*) [Ring R] [Nontrivial R] :
    Infinite (Module.Free.ChooseBasisIndex R (ℕ →₀ R)) := by
  rw [← not_finite_iff_infinite]
  exact fun _ ↦
    not_finite_finsupp_nat R (Module.Finite.of_basis (Module.Free.chooseBasis R (ℕ →₀ R)))

section NonVacuity

/-- Intended-domain non-vacuity witness on the infinite-rank free module
`F = ℕ →₀ Matrix (Fin 2) (Fin 2) ℤ` over the non-commutative ring `R = Matrix (Fin 2) (Fin 2) ℤ`,
jointly instantiating Mesyan's surjective inner derivation, the nilpotency-index-`3` subring
decomposition, the braceable subtruss decomposition, and the three-term central cubic
splitting-polynomial decomposition. -/
theorem exists_noncomm_infinite_free_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    let F := ℕ →₀ R
    (∃ x y : R, x * y ≠ y * x) ∧
    Infinite (Module.Free.ChooseBasisIndex R F) ∧
    (∃ r : Module.End R F, Function.Surjective (innerDerivation r)) ∧
    (∃ S₁ S₂ S₃ : NonUnitalSubring (Module.End R F),
      HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
        ∀ f : Module.End R F, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, f = s₁ + s₂ + s₃) ∧
    (∃ K L M : Subtruss (Module.End R F),
      K.IsBraceable ∧ L.IsBraceable ∧ M.IsBraceable ∧
        Truss.ternarySet (K : Set (Module.End R F)) (L : Set (Module.End R F))
          (M : Set (Module.End R F)) = Set.univ) ∧
    ∃ p : Fin 3 → Polynomial (Subring.center R),
      (∀ i : Fin 3, (p i).Splits ∧ (p i).degree = 3) ∧
      ∀ α : Module.End R F,
        ∃ α_decomp : Fin 3 → Module.End R F,
          α = α_decomp 0 + α_decomp 1 + α_decomp 2 ∧
            ∀ i : Fin 3, Polynomial.aeval (α_decomp i) (p i) = 0 := by
  have hnoncomm : ∃ x y : Matrix (Fin 2) (Fin 2) ℤ, x * y ≠ y * x := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congr_fun (congr_fun h 0) 0
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h00
    simp at h00
  have h10_ne : (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have : Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) := ⟨⟨1, 0, h10_ne⟩⟩
  have hF : Infinite (Module.Free.ChooseBasisIndex (Matrix (Fin 2) (Fin 2) ℤ)
      (ℕ →₀ Matrix (Fin 2) (Fin 2) ℤ)) :=
    infinite_chooseBasisIndex_finsupp_nat (Matrix (Fin 2) (Fin 2) ℤ)
  have : Nontrivial (Subring.center (Matrix (Fin 2) (Fin 2) ℤ)) :=
    ⟨⟨1, 0, fun h ↦ h10_ne (congrArg Subtype.val h)⟩⟩
  let q : Polynomial (Subring.center (Matrix (Fin 2) (Fin 2) ℤ)) :=
    (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) *
      (Polynomial.X + Polynomial.C 1)
  have hq_splits : q.Splits :=
    ((Polynomial.Splits.X_sub_C 0).mul (Polynomial.Splits.X_sub_C 1)).mul
      (Polynomial.Splits.X_add_C 1)
  have hq_monic : q.Monic :=
    ((Polynomial.monic_X_sub_C 0).mul (Polynomial.monic_X_sub_C 1)).mul
      (Polynomial.monic_X_add_C 1)
  have hq_deg : q.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero]
    have h1 : ((Polynomial.X - Polynomial.C
        (0 : Subring.center (Matrix (Fin 2) (Fin 2) ℤ))) * (Polynomial.X - Polynomial.C 1)).Monic :=
      (Polynomial.monic_X_sub_C 0).mul (Polynomial.monic_X_sub_C 1)
    rw [h1.natDegree_mul (Polynomial.monic_X_add_C 1),
      (Polynomial.monic_X_sub_C 0).natDegree_mul (Polynomial.monic_X_sub_C 1),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
    rfl
  exact ⟨hnoncomm, hF,
    exists_surjective_innerDerivation_of_infinite hF,
    exists_hasNilpotencyIndex_three_add_decomp_of_infinite hF,
    exists_isBraceable_ternarySet_eq_univ_of_infinite hF,
    fun _ ↦ q, fun _ ↦ ⟨hq_splits, hq_deg⟩,
    exists_aeval_eq_zero_sum_of_splits_degree_three hF (fun _ ↦ q) (fun _ ↦ ⟨hq_splits, hq_deg⟩)⟩

/-- Intended-domain non-vacuity witness on `V = ℕ →₀ ℚ`, jointly instantiating
`¬ FiniteDimensional ℚ V`, maximality of `Papers.arxiv_2209_03195.rankLtIdeal hV`, simplicity of
`Module.End ℚ V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV`, and its nilpotency-index-`3` subring
and braceable subtruss decompositions. -/
theorem exists_simple_quotient_rat_witness :
    ∃ hV : ¬ FiniteDimensional ℚ (ℕ →₀ ℚ),
      (rankLtIdeal hV).IsMaximal ∧
      IsSimpleRing (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV) ∧
      (∃ S₁ S₂ S₃ : NonUnitalSubring (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV),
        HasNilpotencyIndex S₁ 3 ∧ HasNilpotencyIndex S₂ 3 ∧ HasNilpotencyIndex S₃ 3 ∧
          ∀ q : Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV,
            ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, q = s₁ + s₂ + s₃) ∧
      (∃ K_t L_t M_t : Subtruss (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV),
        K_t.IsBraceable ∧ L_t.IsBraceable ∧ M_t.IsBraceable ∧
          Truss.ternarySet (K_t : Set (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV))
            (L_t : Set (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV))
            (M_t : Set (Module.End ℚ (ℕ →₀ ℚ) ⧸ rankLtIdeal hV)) = Set.univ) := by
  have hV : ¬ FiniteDimensional ℚ (ℕ →₀ ℚ) := not_finite_finsupp_nat ℚ
  exact ⟨hV, isMaximal_rankLtIdeal hV, isSimpleRing_quotient_rankLtIdeal hV,
    exists_hasNilpotencyIndex_three_add_decomp_quotient_rankLtIdeal hV,
    exists_isBraceable_ternarySet_eq_univ_quotient_rankLtIdeal hV⟩

end NonVacuity

end Papers.arxiv_2209_03195
