module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_75.Defs
public import Papers.lipics_mfcs_2022_75.CohomologyAlgorithms
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Cohomological `k`-Consistency Solves All Affine CSPs (Section 5.1)

Formalization of Section 5.1 of Adam Ó Conghaile,
*Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main definitions

* `Papers.«lipics-mfcs-2022-75».AffineEquation`: an affine linear equation
  `∑ i, c i * x i = a` over a ring `B`.
* `Papers.«lipics-mfcs-2022-75».RingRepresentation` and
  `Papers.«lipics-mfcs-2022-75».HasRingRepresentation`: ring representations of relational
  structures (Section 5.1).
* `Papers.«lipics-mfcs-2022-75».xor3Language`: the finite relational signature of arity `3`
  with two ternary relations encoding `x + y + z = 0` and `x + y + z = 1` over `ZMod 2`.

## Main results

* `Papers.«lipics-mfcs-2022-75».cohomKConsistent_iff_hom_of_ringRepresentation_at`: sharp
  explicit-arity version of Theorem 8 (`1 ≤ k`, `HasArityLE L k`).
* `Papers.«lipics-mfcs-2022-75».cohomKConsistent_iff_hom_of_ringRepresentation` (Theorem 8):
  for any relational structure `B` over a finite signature with a ring representation, there exists
  `k` such that for all structures `A`, `A →_k^ℤ B ↔ A → B`.
* `Papers.«lipics-mfcs-2022-75».exists_ringRepresentation_kConsistent_not_cohomKConsistent`:
  strict separation of `→_3^ℤ` from `→_k` for every `k : ℕ` on an affine template (`ZMod 2`).
* `Papers.«lipics-mfcs-2022-75».theorem8_nonvacuous`: non-degenerate positive joint non-vacuity
  witness for Theorem 8.
-/

public section

universe u v w w'

open FirstOrder Language

namespace Papers.lipics_mfcs_2022_75

/-! ### Ring representations and Theorem 8 (Section 5.1) -/

/-- The affine linear equation `∑ i, c i * x i = a` over a ring `B`. -/
def AffineEquation {B : Type w'} [Ring B] {m : ℕ} (c : Fin m → B) (a : B) (x : Fin m → B) : Prop :=
  ∑ i : Fin m, c i * x i = a

/-- A ring representation of a relational `L`-structure `B` equips `B` with a ring structure
such that every relation `R^B ⊆ B^m` is an affine hyperplane
`{x | ∑ i, coeff R i * x i = rhs R}` (Section 5.1). -/
structure RingRepresentation (L : Language.{u, v}) (B : Type w') [L.Structure B] where
  /-- The underlying ring structure on `B`. -/
  ring : Ring B
  /-- Coefficients `b_i^R ∈ B` for each relation symbol `R` of arity `m`. -/
  coeff : ∀ {m : ℕ}, L.Relations m → Fin m → B
  /-- Right-hand side `a^R ∈ B` for each relation symbol `R`. -/
  rhs : ∀ {m : ℕ}, L.Relations m → B
  /-- Affine hyperplane characterization of every relation `R^B`. -/
  relMap_iff : ∀ {m : ℕ} (R : L.Relations m) (x : Fin m → B),
    Structure.RelMap R x ↔ @AffineEquation B ring m (coeff R) (rhs R) x

/-- Predicate asserting that `B` admits a ring representation (Section 5.1). -/
def HasRingRepresentation (L : Language.{u, v}) (B : Type w') [L.Structure B] : Prop :=
  Nonempty (RingRepresentation L B)

theorem hasRingRepresentation_iff {L : Language.{u, v}} {B : Type w'} [L.Structure B] :
    HasRingRepresentation L B ↔ Nonempty (RingRepresentation L B) := by rfl

private theorem zsmul_finset_sum {ι : Type*} {M : Type*} [AddCommGroup M] (t : Finset ι)
    (α : ℤ) (g : ι → M) : α • (∑ i ∈ t, g i) = ∑ i ∈ t, α • g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

private theorem finset_sum_zsmul {ι : Type*} {M : Type*} [AddCommGroup M] (t : Finset ι)
    (c : ι → ℤ) (b : M) : (∑ i ∈ t, c i • b) = (∑ i ∈ t, c i) • b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_zsmul]

private theorem hom_of_cohomKConsistent_of_ring {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.IsRelational] [L.Structure A] [L.Structure B] [Ring B] {k : ℕ}
    (coeff : ∀ {m : ℕ}, L.Relations m → Fin m → B)
    (rhs : ∀ {m : ℕ}, L.Relations m → B)
    (hrel : ∀ {m : ℕ} (R : L.Relations m) (x : Fin m → B),
      Structure.RelMap R x ↔ ∑ i : Fin m, coeff R i * x i = rhs R)
    (hk : 1 ≤ k) (hL : HasArityLE L k) (h : CohomKConsistent L k A B) :
    Nonempty (A →[L] B) := by
  rcases cohomKConsistent_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  have hbot : SubsetsLE.empty ≤ U₀ := SubsetsLE.bot_eq_empty ▸ bot_le
  let sε : PartialHom L A B SubsetsLE.empty.carrier :=
    (s₀ : PartialHom L A B U₀.carrier).restrict (SubsetsLE.le_iff.1 hbot)
  have hsε : sε ∈ S.sections SubsetsLE.empty := S.down_closed hbot hs₀
  rcases zExt_iff.1 (hS SubsetsLE.empty sε hsε).2 with ⟨_, r, hr⟩
  have hsum1 : ∀ U : SubsetsLE A k, (r.val U).sum (fun _ α ↦ α) = 1 :=
    r.sum_eq_one_of_single hr
  let f : A → B := fun a ↦
    (r.val (SubsetsLE.singleton a hk)).sum fun s α ↦
      α • (S.homVal s) ⟨a, SubsetsLE.mem_singleton a hk⟩
  have hf_eval : ∀ (U : SubsetsLE A k) (a : A) (ha : a ∈ U.carrier),
      f a = (r.val U).sum fun s α ↦ α • (S.homVal s) ⟨a, ha⟩ := by
    intro U a ha
    have hle : SubsetsLE.singleton a hk ≤ U := SubsetsLE.singleton_le_of_mem ha hk
    have h1 := r.sum_eval_restrict hle
      (fun s ↦ (S.homVal s) ⟨a, SubsetsLE.mem_singleton a hk⟩)
    refine h1.trans (Finsupp.sum_congr fun s _ ↦ ?_)
    rw [S.homVal_restrictMap hle s, PartialHom.restrict_apply]
  refine ⟨{
    toFun := f
    map_fun' := fun {n} fn _ ↦ (IsEmpty.false fn).elim
    map_rel' := fun {m} R x hx ↦ ?_ }⟩
  rw [hrel R (f ∘ x)]
  let U : SubsetsLE A k := SubsetsLE.ofTuple x (hL.le R)
  have hmem : ∀ i : Fin m, x i ∈ U.carrier := SubsetsLE.mem_ofTuple x (hL.le R)
  calc
    ∑ i : Fin m, coeff R i * f (x i)
      = ∑ i : Fin m, coeff R i *
          ((r.val U).sum fun s α ↦ α • (S.homVal s) ⟨x i, hmem i⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hf_eval U (x i) (hmem i)]
    _ = ∑ i : Fin m, (r.val U).sum fun s α ↦
          α • (coeff R i * (S.homVal s) ⟨x i, hmem i⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact mul_smul_comm ((r.val U) s) (coeff R i) ((S.homVal s) ⟨x i, hmem i⟩)
    _ = (r.val U).sum fun s α ↦
          α • (∑ i : Fin m, coeff R i * (S.homVal s) ⟨x i, hmem i⟩) := by
          simp_rw [Finsupp.sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact (zsmul_finset_sum _ _ _).symm
    _ = (r.val U).sum fun _ α ↦ α • rhs R := by
          refine Finsupp.sum_congr fun s _ ↦ ?_
          congr 1
          exact (hrel R _).1 ((S.homVal s).map_rel R (fun i ↦ ⟨x i, hmem i⟩) hx)
    _ = ((r.val U).sum fun _ α ↦ α) • rhs R := by
          rw [Finsupp.sum, Finsupp.sum]
          exact finset_sum_zsmul (r.val U).support (r.val U) (rhs R)
    _ = (1 : ℤ) • rhs R := by rw [hsum1 U]
    _ = rhs R := one_zsmul _

/-- Theorem 8 (explicit arity bound): if `L` is relational with maximum arity `≤ k`, `1 ≤ k`,
and `B` has a ring representation, then `A →_k^ℤ B ↔ A → B` for every `L`-structure `A`. -/
theorem cohomKConsistent_iff_hom_of_ringRepresentation_at {L : Language.{u, v}} {A : Type w}
    {B : Type w'} [L.IsRelational] [L.Structure A] [L.Structure B] {k : ℕ}
    (hk : 1 ≤ k) (hL : HasArityLE L k) (hB : HasRingRepresentation L B) :
    CohomKConsistent L k A B ↔ Nonempty (A →[L] B) := by
  constructor
  · intro h
    rcases hB with ⟨rep⟩
    exact @hom_of_cohomKConsistent_of_ring L A B _ _ _ rep.ring k rep.coeff rep.rhs
      rep.relMap_iff hk hL h
  · exact cohomKConsistent_of_hom

/-- Every language with finitely many relation symbols has a finite upper bound `k ≥ 1` on its
relation arities. -/
theorem exists_hasArityLE_of_finite (L : Language.{u, v}) [Finite (Σ n, L.Relations n)] :
    ∃ k : ℕ, 1 ≤ k ∧ HasArityLE L k := by
  have _ : Fintype (Σ n, L.Relations n) := Fintype.ofFinite _
  refine ⟨max 1 (Finset.univ.sup fun p : Σ n, L.Relations n ↦ p.1), le_max_left _ _, ?_⟩
  rw [hasArityLE_iff]
  intro n R
  exact (Finset.le_sup (f := fun p : Σ n, L.Relations n ↦ p.1) (Finset.mem_univ ⟨n, R⟩)).trans
    (le_max_right _ _)

/-- Theorem 8: For any relational structure `B` over a finite signature with a ring
representation, there exists `k` such that for all `L`-structures `A`,
`A →_k^ℤ B ↔ A → B`. -/
theorem cohomKConsistent_iff_hom_of_ringRepresentation {L : Language.{u, v}} {B : Type w'}
    [L.IsRelational] [Finite (Σ n, L.Relations n)] [L.Structure B]
    (hB : HasRingRepresentation L B) :
    ∃ k : ℕ, ∀ (A : Type w) [L.Structure A],
      CohomKConsistent L k A B ↔ Nonempty (A →[L] B) := by
  rcases exists_hasArityLE_of_finite L with ⟨k, hk, hL⟩
  exact ⟨k, fun A _ ↦ cohomKConsistent_iff_hom_of_ringRepresentation_at hk hL hB⟩

/-! ### Strict separation of `→_3^ℤ` from `→_k` over `ZMod 2` (Section 5.1) -/

/-- The finite relational signature of arity `3` with two ternary relations (`false` for
`x + y + z = 0` and `true` for `x + y + z = 1`). -/
@[expose]
def xor3Language : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 3 => Bool
    | _ => PEmpty

instance : xor3Language.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

theorem xor3Language_hasArityLE : HasArityLE xor3Language 3 := by
  rw [hasArityLE_iff]
  intro n R
  match n with
  | 3 => exact le_rfl
  | 0 | 1 | 2 | _ + 4 => exact PEmpty.elim R

instance : Finite (Σ n, xor3Language.Relations n) := by
  refine Finite.of_surjective (fun b : Bool ↦ (⟨3, b⟩ : Σ n, xor3Language.Relations n)) ?_
  rintro ⟨n, R⟩
  match n with
  | 3 => exact ⟨R, rfl⟩
  | 0 | 1 | 2 | _ + 4 => exact PEmpty.elim R

/-- The standard `3-XOR` template structure on `ZMod 2` over `xor3Language`. -/
instance xor3TargetStructure : xor3Language.Structure (ZMod 2) where
  funMap fn _ := PEmpty.elim fn
  RelMap {n} R x :=
    match n, R with
    | 3, false => x 0 + x 1 + x 2 = 0
    | 3, true => x 0 + x 1 + x 2 = 1
    | 0, R | 1, R | 2, R | _ + 4, R => PEmpty.elim R

theorem xor3Target_relMap_false (x : Fin 3 → ZMod 2) :
    Structure.RelMap (L := xor3Language) (n := 3) false x ↔ x 0 + x 1 + x 2 = 0 := by rfl

theorem xor3Target_relMap_true (x : Fin 3 → ZMod 2) :
    Structure.RelMap (L := xor3Language) (n := 3) true x ↔ x 0 + x 1 + x 2 = 1 := by rfl

/-- `ZMod 2` with its `3-XOR` relations admits a ring representation. -/
theorem xor3Target_hasRingRepresentation : HasRingRepresentation xor3Language (ZMod 2) := by
  refine ⟨{
    ring := inferInstance
    coeff := fun {m} _ _ ↦ (1 : ZMod 2)
    rhs := fun {m} R ↦
      match m, R with
      | 3, false => (0 : ZMod 2)
      | 3, true => (1 : ZMod 2)
      | 0, R | 1, R | 2, R | _ + 4, R => PEmpty.elim R
    relMap_iff := fun {m} R x ↦ ?_ }⟩
  match m, R with
  | 3, false =>
    rw [xor3Target_relMap_false]
    change (x 0 + x 1 + x 2 = 0) ↔ ∑ i : Fin 3, (1 : ZMod 2) * x i = 0
    simp [Fin.sum_univ_three]
  | 3, true =>
    rw [xor3Target_relMap_true]
    change (x 0 + x 1 + x 2 = 1) ↔ ∑ i : Fin 3, (1 : ZMod 2) * x i = 1
    simp [Fin.sum_univ_three]
  | 0, R | 1, R | 2, R | _ + 4, R => exact PEmpty.elim R

section SeparationConstruction

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h1 : a + b + b = 0 + b := congrArg (· + b) h
  simpa only [add_assoc, zmod2_add_self, add_zero, zero_add] using h1

private theorem sum_filter_le_succ {N : ℕ} (y : Fin N → ZMod 2) {t : ℕ} (ht : t + 1 < N) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ t + 1), y i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ t), y i) + y ⟨t + 1, ht⟩ := by
  have hset : Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ t + 1) =
      insert ⟨t + 1, ht⟩ (Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ t)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private theorem sum_filter_le_one {N : ℕ} (y : Fin N → ZMod 2) (h1 : 1 < N) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ 1), y i) =
      y ⟨0, by omega⟩ + y ⟨1, h1⟩ := by
  have hset : Finset.univ.filter (fun i : Fin N ↦ i.1 ≤ 1) = {⟨0, by omega⟩, ⟨1, h1⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]

private theorem sum_symm_offdiag_zmod2 {m : ℕ} (g : Fin m → Fin m → ZMod 2)
    (hsym : ∀ u w, g u w = g w u) (hdiag : ∀ v, g v v = 0) :
    (∑ v : Fin m, ∑ w : Fin m, g v w) = 0 := by
  have hsplit : ∀ v : Fin m,
      (∑ w : Fin m, g v w) =
        (∑ w ∈ Finset.univ.filter (fun w : Fin m ↦ v < w), g v w) +
          (∑ w ∈ Finset.univ.filter (fun w : Fin m ↦ w < v), g v w) := by
    intro v
    have hunion :
        (Finset.univ : Finset (Fin m)) =
          insert v (Finset.univ.filter (fun w : Fin m ↦ v < w) ∪
            Finset.univ.filter (fun w : Fin m ↦ w < v)) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy w v with hlt | rfl | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hgt)
    have hv_not : v ∉ Finset.univ.filter (fun w : Fin m ↦ v < w) ∪
        Finset.univ.filter (fun w : Fin m ↦ w < v) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (fun w : Fin m ↦ v < w))
        (Finset.univ.filter (fun w : Fin m ↦ w < v)) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert hv_not, hdiag v, zero_add, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ v : Fin m, ∑ w ∈ Finset.univ.filter (fun w : Fin m ↦ w < v), g v w) =
        ∑ v : Fin m, ∑ w ∈ Finset.univ.filter (fun w : Fin m ↦ v < w), g v w := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp [hsym]
  rw [hswap, zmod2_add_self]

/-- Undirected edge of the complete graph `K_{n+5}` represented canonically as an ordered pair
`u < w`. -/
private abbrev CompleteEdge (n : ℕ) : Type :=
  { p : Fin (n + 5) × Fin (n + 5) // p.1 < p.2 }

private def mkCompleteEdge {n : ℕ} (u w : Fin (n + 5)) (h : u ≠ w) : CompleteEdge n :=
  if hlt : u < w then ⟨(u, w), hlt⟩
  else ⟨(w, u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

private theorem mkCompleteEdge_symm {n : ℕ} (u w : Fin (n + 5)) (h : u ≠ w) :
    mkCompleteEdge u w h = mkCompleteEdge w u h.symm := by
  unfold mkCompleteEdge
  by_cases h1 : u < w
  · have h2 : ¬ w < u := not_lt_of_gt h1
    simp [h1, h2]
  · have h2 : w < u := lt_of_le_of_ne (le_of_not_gt h1) h.symm
    simp [h1, h2]

/-- Variables of the Tseitin `3-XOR` instance on `K_{n+5}`: edge variables and per-vertex
prefix-chain auxiliary variables. -/
private inductive Xor3Var (n : ℕ) : Type
  | edge (e : CompleteEdge n)
  | chain (v : Fin (n + 5)) (j : Fin (n + 1))
  deriving DecidableEq

private instance (n : ℕ) : Finite (Xor3Var n) := by
  refine Finite.of_equiv (CompleteEdge n ⊕ Fin (n + 5) × Fin (n + 1)) ?_
  exact
    { toFun := Sum.elim Xor3Var.edge (fun p ↦ Xor3Var.chain p.1 p.2)
      invFun := fun
        | .edge e => Sum.inl e
        | .chain v j => Sum.inr (v, j)
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private def incEdge {n : ℕ} (v : Fin (n + 5)) (i : Fin (n + 4)) : CompleteEdge n :=
  mkCompleteEdge v (v.succAbove i) (v.succAbove_ne i).symm

private def xor3VarSupp {n : ℕ} : Xor3Var n → Finset (Fin (n + 5))
  | .edge e => {e.1.1, e.1.2}
  | .chain v _ => {v}

private theorem card_xor3VarSupp_le_two {n : ℕ} (x : Xor3Var n) : (xor3VarSupp x).card ≤ 2 := by
  cases x with
  | edge e => exact Finset.card_le_two
  | chain v j => simp [xor3VarSupp]

private theorem mem_xor3VarSupp_incEdge {n : ℕ} (v : Fin (n + 5)) (i : Fin (n + 4)) :
    v ∈ xor3VarSupp (Xor3Var.edge (incEdge v i)) := by
  unfold incEdge mkCompleteEdge xor3VarSupp
  split_ifs <;> simp

/-- Predicate asserting that a triple `x : Fin 3 → Xor3Var n` is one of the Tseitin `3-XOR`
constraints of `K_{n+5}` with right-hand-side bit `b : Bool`. -/
private def Xor3Rel (n : ℕ) (b : Bool) (x : Fin 3 → Xor3Var n) : Prop :=
  match b with
  | false =>
      (∃ v : Fin (n + 5),
        x 0 = .edge (incEdge v ⟨0, by omega⟩) ∧
        x 1 = .edge (incEdge v ⟨1, by omega⟩) ∧
        x 2 = .chain v ⟨0, by omega⟩) ∨
      (∃ (v : Fin (n + 5)) (j : Fin n),
        x 0 = .chain v j.castSucc ∧
        x 1 = .edge (incEdge v ⟨j.1 + 2, by omega⟩) ∧
        x 2 = .chain v j.succ) ∨
      (∃ v : Fin (n + 5), v ≠ 0 ∧
        x 0 = .chain v (Fin.last n) ∧
        x 1 = .edge (incEdge v ⟨n + 2, by omega⟩) ∧
        x 2 = .edge (incEdge v ⟨n + 3, by omega⟩))
  | true =>
      x 0 = .chain 0 (Fin.last n) ∧
      x 1 = .edge (incEdge 0 ⟨n + 2, by omega⟩) ∧
      x 2 = .edge (incEdge 0 ⟨n + 3, by omega⟩)

private instance xor3InstanceStructure (n : ℕ) : xor3Language.Structure (Xor3Var n) where
  funMap fn _ := PEmpty.elim fn
  RelMap {m} R x :=
    match m, R with
    | 3, b => Xor3Rel n b x
    | 0, R | 1, R | 2, R | _ + 4, R => PEmpty.elim R

private theorem xor3Instance_no_hom (n : ℕ) :
    ¬ Nonempty (Xor3Var n →[xor3Language] ZMod 2) := by
  rintro ⟨f⟩
  have hvertex_sum : ∀ v : Fin (n + 5),
      (∑ i : Fin (n + 4), f (.edge (incEdge v i))) = if v = 0 then (1 : ZMod 2) else 0 := by
    intro v
    let y : Fin (n + 4) → ZMod 2 := fun i ↦ f (.edge (incEdge v i))
    have h0 : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + f (.chain v ⟨0, by omega⟩) = 0 := by
      let x : Fin 3 → Xor3Var n :=
        ![.edge (incEdge v ⟨0, by omega⟩), .edge (incEdge v ⟨1, by omega⟩), .chain v ⟨0, by omega⟩]
      have hx : Structure.RelMap (L := xor3Language) (n := 3) false x :=
        Or.inl ⟨v, rfl, rfl, rfl⟩
      simpa [xor3Target_relMap_false, x, y] using f.map_rel (n := 3) false x hx
    have hstep : ∀ j : Fin n,
        f (.chain v j.castSucc) + y ⟨j.1 + 2, by omega⟩ + f (.chain v j.succ) = 0 := by
      intro j
      let x : Fin 3 → Xor3Var n :=
        ![.chain v j.castSucc, .edge (incEdge v ⟨j.1 + 2, by omega⟩), .chain v j.succ]
      have hx : Structure.RelMap (L := xor3Language) (n := 3) false x :=
        Or.inr (Or.inl ⟨v, j, rfl, rfl, rfl⟩)
      simpa [xor3Target_relMap_false, x, y] using f.map_rel (n := 3) false x hx
    have hprefix : ∀ r : ℕ, (hr : r ≤ n) →
        f (.chain v ⟨r, by omega⟩) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ r + 1), y i := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [sum_filter_le_one y (by omega)]
        exact (zmod2_eq_of_add_eq_zero h0).symm
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hst := hstep ⟨r, by omega⟩
        have hst' : f (.chain v ⟨r, by omega⟩) + y ⟨r + 2, by omega⟩ +
            f (.chain v ⟨r + 1, by omega⟩) = 0 := hst
        have hEq := (zmod2_eq_of_add_eq_zero hst').symm
        rw [hEq, hprev, ← sum_filter_le_succ y (t := r + 1) (by omega)]
    have hlast : f (.chain v (Fin.last n)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ n + 1), y i :=
      hprefix n le_rfl
    have htotal : (∑ i : Fin (n + 4), y i) =
        f (.chain v (Fin.last n)) + y ⟨n + 2, by omega⟩ + y ⟨n + 3, by omega⟩ := by
      have hall : (Finset.univ : Finset (Fin (n + 4))) =
          Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ n + 3) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        omega
      rw [hall, sum_filter_le_succ y (by omega), sum_filter_le_succ y (by omega), ← hlast]
    rw [htotal]
    by_cases hv : v = 0
    · subst hv
      let x : Fin 3 → Xor3Var n :=
        ![.chain 0 (Fin.last n), .edge (incEdge 0 ⟨n + 2, by omega⟩),
          .edge (incEdge 0 ⟨n + 3, by omega⟩)]
      have hx : Structure.RelMap (L := xor3Language) (n := 3) true x := ⟨rfl, rfl, rfl⟩
      simpa [xor3Target_relMap_true, x, y] using f.map_rel (n := 3) true x hx
    · let x : Fin 3 → Xor3Var n :=
        ![.chain v (Fin.last n), .edge (incEdge v ⟨n + 2, by omega⟩),
          .edge (incEdge v ⟨n + 3, by omega⟩)]
      have hx : Structure.RelMap (L := xor3Language) (n := 3) false x :=
        Or.inr (Or.inr ⟨v, hv, rfl, rfl, rfl⟩)
      simpa [xor3Target_relMap_false, x, y, hv] using f.map_rel (n := 3) false x hx
  let g : Fin (n + 5) → Fin (n + 5) → ZMod 2 := fun u w ↦
    if h : u = w then 0 else f (.edge (mkCompleteEdge u w h))
  have hsym : ∀ u w, g u w = g w u := by
    intro u w
    by_cases h1 : u = w
    · subst h1
      rfl
    · have h2 : w ≠ u := Ne.symm h1
      simp [g, h1, h2, mkCompleteEdge_symm u w h1]
  have hdiag : ∀ v, g v v = 0 := fun v ↦ by simp [g]
  have hsum_zero : (∑ v : Fin (n + 5), ∑ i : Fin (n + 4), f (.edge (incEdge v i))) = 0 := by
    have hrow : ∀ v : Fin (n + 5),
        (∑ i : Fin (n + 4), f (.edge (incEdge v i))) = ∑ w : Fin (n + 5), g v w := by
      intro v
      rw [Fin.sum_univ_succAbove (g v) v, hdiag v, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : v ≠ v.succAbove i := (v.succAbove_ne i).symm
      simp [g, hne, incEdge]
    simp_rw [hrow]
    exact sum_symm_offdiag_zmod2 g hsym hdiag
  have hsum_one : (∑ v : Fin (n + 5), ∑ i : Fin (n + 4), f (.edge (incEdge v i))) = 1 := by
    simp_rw [hvertex_sum]
    simp
  have h01 : (0 : ZMod 2) = 1 := hsum_zero.symm.trans hsum_one
  exact absurd h01 (by decide)

/-- Build a full assignment `Xor3Var n → ZMod 2` from an edge labeling `η : CompleteEdge n → ZMod 2`
by setting each chain variable to the corresponding prefix sum of incident edges. -/
private def assignmentOfEdges {n : ℕ} (η : CompleteEdge n → ZMod 2) : Xor3Var n → ZMod 2
  | .edge e => η e
  | .chain v j =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ j.1 + 1), η (incEdge v i)

/-- Condition that an edge labeling `η` has vertex sums equal to `1` at `0` and `u*` (canceling
to `0` everywhere when `u* = 0`). -/
private def EdgeDefectAt {n : ℕ} (uStar : Fin (n + 5)) (η : CompleteEdge n → ZMod 2) : Prop :=
  ∀ v : Fin (n + 5),
    (∑ i : Fin (n + 4), η (incEdge v i)) =
      (if v = 0 then (1 : ZMod 2) else 0) + (if v = uStar then (1 : ZMod 2) else 0)

private theorem assignmentOfEdges_partialHom {n : ℕ} {U : Set (Xor3Var n)}
    {uStar : Fin (n + 5)} {η : CompleteEdge n → ZMod 2}
    (hdef : EdgeDefectAt uStar η)
    (hfree : ∀ x ∈ U, uStar ∉ xor3VarSupp x) :
    ∀ {m : ℕ} (R : xor3Language.Relations m) (x : Fin m → U),
      Structure.RelMap R (fun i ↦ (x i : Xor3Var n)) →
      Structure.RelMap R (fun i ↦ assignmentOfEdges η (x i)) := by
  intro m R x hx
  match m, R with
  | 0, R | 1, R | 2, R | _ + 4, R => exact PEmpty.elim R
  | 3, false =>
    change assignmentOfEdges η (x 0) + assignmentOfEdges η (x 1) +
      assignmentOfEdges η (x 2) = 0
    rcases hx with ⟨v, h0, h1, h2⟩ | ⟨v, j, h0, h1, h2⟩ | ⟨v, hv0, h0, h1, h2⟩
    · dsimp only at h0 h1 h2
      rw [h0, h1, h2]
      dsimp only [assignmentOfEdges]
      rw [sum_filter_le_one (fun i ↦ η (incEdge v i)) (by omega)]
      exact zmod2_add_self _
    · dsimp only at h0 h1 h2
      rw [h0, h1, h2]
      dsimp only [assignmentOfEdges]
      have hsucc : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ j.succ.1 + 1),
            η (incEdge v i)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ j.castSucc.1 + 1),
            η (incEdge v i)) + η (incEdge v ⟨j.1 + 2, by omega⟩) := by
        simpa [Fin.val_succ, Fin.val_castSucc] using
          sum_filter_le_succ (fun i ↦ η (incEdge v i)) (t := j.1 + 1) (by omega)
      rw [hsucc, zmod2_add_self]
    · dsimp only at h0 h1 h2
      have hvu : v ≠ uStar := by
        intro heq
        have hmem : v ∈ xor3VarSupp (x 0).1 := by
          rw [h0]
          simp [xor3VarSupp]
        exact hfree (x 0).1 (x 0).2 (heq ▸ hmem)
      rw [h0, h1, h2]
      dsimp only [assignmentOfEdges]
      have htot : (∑ i : Fin (n + 4), η (incEdge v i)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ (Fin.last n).1 + 1),
            η (incEdge v i)) + η (incEdge v ⟨n + 2, by omega⟩) +
            η (incEdge v ⟨n + 3, by omega⟩) := by
        have hall : (Finset.univ : Finset (Fin (n + 4))) =
            Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ n + 3) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
          omega
        conv_lhs =>
          rw [hall, sum_filter_le_succ (fun i ↦ η (incEdge v i)) (by omega),
            sum_filter_le_succ (fun i ↦ η (incEdge v i)) (by omega)]
        rfl
      rw [← htot, hdef v]
      simp [hv0, hvu]
  | 3, true =>
    change assignmentOfEdges η (x 0) + assignmentOfEdges η (x 1) +
      assignmentOfEdges η (x 2) = 1
    rcases hx with ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    have h0u : (0 : Fin (n + 5)) ≠ uStar := by
      intro heq
      have hmem : (0 : Fin (n + 5)) ∈ xor3VarSupp (x 0).1 := by
        rw [h0]
        simp [xor3VarSupp]
      exact hfree (x 0).1 (x 0).2 (heq ▸ hmem)
    rw [h0, h1, h2]
    dsimp only [assignmentOfEdges]
    have htot : (∑ i : Fin (n + 4), η (incEdge 0 i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ (Fin.last n).1 + 1),
          η (incEdge 0 i)) + η (incEdge 0 ⟨n + 2, by omega⟩) +
          η (incEdge 0 ⟨n + 3, by omega⟩) := by
      have hall : (Finset.univ : Finset (Fin (n + 4))) =
          Finset.univ.filter (fun i : Fin (n + 4) ↦ i.1 ≤ n + 3) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        omega
      conv_lhs =>
        rw [hall, sum_filter_le_succ (fun i ↦ η (incEdge 0 i)) (by omega),
          sum_filter_le_succ (fun i ↦ η (incEdge 0 i)) (by omega)]
      rfl
    rw [← htot, hdef 0]
    simp [h0u]

private theorem xor3Instance_kConsistent (k : ℕ) :
    KConsistent xor3Language k (Xor3Var (2 * k)) (ZMod 2) := by
  let n := 2 * k
  let S : Subpresheaf (localHomPresheaf xor3Language (Xor3Var n) (ZMod 2) k) :=
    { sections := fun U ↦
        { s | ∃ (uStar : Fin (n + 5)) (η : CompleteEdge n → ZMod 2),
            EdgeDefectAt uStar η ∧
            (∀ x ∈ U.carrier, uStar ∉ xor3VarSupp x) ∧
            ∀ x : U.carrier, PartialHom.toFun s x = assignmentOfEdges η x.1 }
      down_closed := fun {U' U} h {s} hs ↦ by
        rcases hs with ⟨uStar, η, hdef, hfree, heq⟩
        let s₀ : PartialHom xor3Language (Xor3Var n) (ZMod 2) U.carrier := s
        refine ⟨uStar, η, hdef, fun x hx ↦ hfree x (SubsetsLE.le_iff.1 h hx), fun x ↦ ?_⟩
        change (s₀.restrict (SubsetsLE.le_iff.1 h)) x = assignmentOfEdges η x.1
        exact (PartialHom.restrict_apply (SubsetsLE.le_iff.1 h) s₀ x).trans
          (heq ⟨x.1, SubsetsLE.le_iff.1 h x.2⟩) }
  refine kConsistent_iff.2 ⟨S, ?_, ?_⟩
  · -- Non-emptiness at `∅` via `uStar = 0`, `η = 0`
    have hdef0 : EdgeDefectAt (n := n) 0 (fun _ ↦ 0) := by
      intro v
      simp only [Finset.sum_const_zero]
      split_ifs <;> simp [zmod2_add_self]
    let s0 : PartialHom xor3Language (Xor3Var n) (ZMod 2)
        (SubsetsLE.empty : SubsetsLE (Xor3Var n) k).carrier :=
      { toFun := fun x ↦ assignmentOfEdges (fun _ ↦ 0) x.1
        map_rel' := assignmentOfEdges_partialHom hdef0 fun _ hx ↦
          (SubsetsLE.not_mem_empty hx).elim }
    refine Subpresheaf.nonempty_iff.2 ⟨SubsetsLE.empty, s0, 0, fun _ ↦ 0, hdef0,
      fun _ hx ↦ (SubsetsLE.not_mem_empty hx).elim, fun _ ↦ rfl⟩
  · intro U s hs
    let s₀ : PartialHom xor3Language (Xor3Var n) (ZMod 2) U.carrier := s
    rcases hs with ⟨uStar, η, hdef, hfree, heq⟩
    change Forth S s₀
    rw [forth_iff]
    intro hU a
    let U' := U.insert a hU
    by_cases hu : ∀ x ∈ U'.carrier, uStar ∉ xor3VarSupp x
    · let s' : PartialHom xor3Language (Xor3Var n) (ZMod 2) U'.carrier :=
        { toFun := fun x ↦ assignmentOfEdges η x.1
          map_rel' := assignmentOfEdges_partialHom hdef hu }
      refine ⟨s', ⟨uStar, η, hdef, hu, fun _ ↦ rfl⟩, ?_⟩
      apply DFunLike.ext
      intro x
      rw [PartialHom.restrict_apply]
      exact (heq x).symm
    · -- Pick a fresh vertex `wStar ∉ ⋃_{x ∈ U'} supp(x)` using `|supp(U')| ≤ 2 * k < 2 * k + 5`
      let Ufin : Finset (Xor3Var n) := U'.finite.toFinset
      let used : Finset (Fin (n + 5)) := Ufin.biUnion xor3VarSupp
      have hcard_used : used.card < Fintype.card (Fin (n + 5)) := by
        have hUcard : Ufin.card = U'.carrier.ncard := by
          rw [← Set.ncard_coe_finset Ufin]
          congr 1
          ext x
          simp [Ufin]
        have h1 : used.card ≤ ∑ x ∈ Ufin, (xor3VarSupp x).card := Finset.card_biUnion_le
        have h2 : (∑ x ∈ Ufin, (xor3VarSupp x).card) ≤ ∑ _ ∈ Ufin, 2 :=
          Finset.sum_le_sum fun x _ ↦ card_xor3VarSupp_le_two x
        have h3 : used.card ≤ 2 * k := by
          calc
            used.card ≤ ∑ _ ∈ Ufin, 2 := h1.trans h2
            _ = Ufin.card * 2 := by simp
            _ = U'.carrier.ncard * 2 := by rw [hUcard]
            _ ≤ k * 2 := Nat.mul_le_mul_right 2 U'.ncard_le
            _ = 2 * k := Nat.mul_comm k 2
        rw [Fintype.card_fin]
        omega
      have hex : ∃ wStar : Fin (n + 5), wStar ∉ used := by
        by_contra hnot
        push Not at hnot
        have hsub : (Finset.univ : Finset (Fin (n + 5))) ⊆ used := fun w _ ↦ hnot w
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        exact absurd hcard_used (not_lt.2 hle)
      rcases hex with ⟨wStar, hw_not⟩
      have hw_free : ∀ x ∈ U'.carrier, wStar ∉ xor3VarSupp x := by
        intro x hx hmem
        exact hw_not (Finset.mem_biUnion.2 ⟨x, U'.finite.mem_toFinset.2 hx, hmem⟩)
      have hne : uStar ≠ wStar := by
        intro heq_uw
        apply hu
        rw [heq_uw]
        exact hw_free
      -- Flip the single edge `{uStar, wStar}` to transport the defect from `uStar` to `wStar`
      let eFlip : CompleteEdge n := mkCompleteEdge uStar wStar hne
      let η' : CompleteEdge n → ZMod 2 := fun e ↦ η e + if e = eFlip then 1 else 0
      have hdef' : EdgeDefectAt wStar η' := by
        intro v
        have hsum_add : (∑ i : Fin (n + 4), η' (incEdge v i)) =
            (∑ i : Fin (n + 4), η (incEdge v i)) +
              ∑ i : Fin (n + 4), (if incEdge v i = eFlip then (1 : ZMod 2) else 0) :=
          Finset.sum_add_distrib
        rw [hsum_add, hdef v]
        have hflip_sum :
            (∑ i : Fin (n + 4), (if incEdge v i = eFlip then (1 : ZMod 2) else 0)) =
              (if v = uStar then (1 : ZMod 2) else 0) +
                (if v = wStar then (1 : ZMod 2) else 0) := by
          have hinj : Function.Injective (incEdge v) := by
            intro i₁ i₂ hinc
            have hmem1 : v.succAbove i₁ ∈ xor3VarSupp (.edge (incEdge v i₁)) := by
              unfold incEdge mkCompleteEdge xor3VarSupp
              split_ifs <;> simp
            rw [hinc] at hmem1
            have hmem1' : v.succAbove i₁ = v ∨ v.succAbove i₁ = v.succAbove i₂ := by
              unfold incEdge mkCompleteEdge xor3VarSupp at hmem1
              split_ifs at hmem1 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
              · exact hmem1
              · exact hmem1.symm
            rcases hmem1' with hbad | heq_s
            · exact (v.succAbove_ne i₁ hbad).elim
            · exact v.succAbove_right_injective heq_s
          by_cases hvu : v = uStar
          · subst v
            rcases Fin.exists_succAbove_eq hne.symm with ⟨i₀, hi₀⟩
            have hi₀_eq : incEdge uStar i₀ = eFlip := by
              unfold incEdge eFlip
              simp [hi₀]
            have huniq : ∀ i : Fin (n + 4), incEdge uStar i = eFlip ↔ i = i₀ := fun i ↦
              ⟨fun h ↦ hinj (h.trans hi₀_eq.symm), fun h ↦ h ▸ hi₀_eq⟩
            simp_rw [huniq]
            simp [hne]
          · by_cases hvw : v = wStar
            · subst v
              rcases Fin.exists_succAbove_eq hne with ⟨i₀, hi₀⟩
              have hi₀_eq : incEdge wStar i₀ = eFlip := by
                unfold incEdge eFlip
                simp [hi₀, mkCompleteEdge_symm wStar uStar hne.symm]
              have huniq : ∀ i : Fin (n + 4), incEdge wStar i = eFlip ↔ i = i₀ := fun i ↦
                ⟨fun h ↦ hinj (h.trans hi₀_eq.symm), fun h ↦ h ▸ hi₀_eq⟩
              simp_rw [huniq]
              simp [hne.symm]
            · have hnone : ∀ i : Fin (n + 4), incEdge v i ≠ eFlip := by
                intro i hinc
                have hv_in : v ∈ xor3VarSupp (.edge eFlip) :=
                  hinc ▸ mem_xor3VarSupp_incEdge v i
                unfold eFlip mkCompleteEdge xor3VarSupp at hv_in
                split_ifs at hv_in <;>
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                · exact hv_in.elim hvu hvw
                · exact hv_in.elim hvw hvu
              simp [hnone, hvu, hvw]
        rw [hflip_sum]
        have hc : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := fun x y z ↦ by
          rw [add_assoc, ← add_assoc y y z, zmod2_add_self, zero_add]
        exact hc _ _ _
      let s' : PartialHom xor3Language (Xor3Var n) (ZMod 2) U'.carrier :=
        { toFun := fun x ↦ assignmentOfEdges η' x.1
          map_rel' := assignmentOfEdges_partialHom hdef' hw_free }
      refine ⟨s', ⟨wStar, η', hdef', hw_free, fun _ ↦ rfl⟩, ?_⟩
      apply DFunLike.ext
      intro x
      rw [PartialHom.restrict_apply]
      change assignmentOfEdges η' x.1 = s.toFun x
      rw [heq x]
      have hxU' : x.1 ∈ U'.carrier := U.le_insert a hU x.2
      have hxu : uStar ∉ xor3VarSupp x.1 := hfree x.1 x.2
      have hxw : wStar ∉ xor3VarSupp x.1 := hw_free x.1 hxU'
      cases hx_eq : x.1 with
      | edge e =>
        have hne_e : e ≠ eFlip := by
          intro hEq
          apply hxu
          rw [hx_eq, hEq]
          unfold eFlip mkCompleteEdge xor3VarSupp
          split_ifs <;> simp
        simp [assignmentOfEdges, η', hne_e]
      | chain v j =>
        have hvu : v ≠ uStar := by
          intro hEq
          apply hxu
          rw [hx_eq, hEq]
          simp [xor3VarSupp]
        have hvw : v ≠ wStar := by
          intro hEq
          apply hxw
          rw [hx_eq, hEq]
          simp [xor3VarSupp]
        have hne_inc : ∀ i : Fin (n + 4), incEdge v i ≠ eFlip := by
          intro i hEq
          have hv_in : v ∈ xor3VarSupp (.edge eFlip) := hEq ▸ mem_xor3VarSupp_incEdge v i
          unfold eFlip mkCompleteEdge xor3VarSupp at hv_in
          split_ifs at hv_in <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          · exact hv_in.elim hvu hvw
          · exact hv_in.elim hvw hvu
        change assignmentOfEdges η' (.chain v j) = assignmentOfEdges η (.chain v j)
        dsimp only [assignmentOfEdges, η']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hne_inc i]

end SeparationConstruction

/-- Strict separation of cohomological `3`-consistency from `k`-consistency (Section 5.1):
over the arity-`3` signature `xor3Language`, `ZMod 2` admits a ring representation, and for every
`k : ℕ` there exists a finite structure `A_k` such that `A_k →_k ZMod 2`,
`¬ (A_k →_3^ℤ ZMod 2)`, and `¬ (A_k → ZMod 2)`. -/
theorem exists_ringRepresentation_kConsistent_not_cohomKConsistent (k : ℕ) :
    ∃ (A : Type) (_ : Finite A) (_ : xor3Language.Structure A),
      KConsistent xor3Language k A (ZMod 2) ∧
      ¬ CohomKConsistent xor3Language 3 A (ZMod 2) ∧
      ¬ Nonempty (A →[xor3Language] ZMod 2) := by
  refine ⟨Xor3Var (2 * k), inferInstance, xor3InstanceStructure (2 * k),
    xor3Instance_kConsistent k, ?_, xor3Instance_no_hom (2 * k)⟩
  intro hcohom
  exact xor3Instance_no_hom (2 * k)
    ((cohomKConsistent_iff_hom_of_ringRepresentation_at (by decide : 1 ≤ 3)
      xor3Language_hasArityLE xor3Target_hasRingRepresentation).1 hcohom)

/-- Positive non-degenerate joint non-vacuity witness for Theorem 8: on the `3`-element structure
`Fin 3` with a single `x + y + z = 1` constraint, `ZMod 2` has a ring representation and satisfies
both `CohomKConsistent xor3Language 3` and `Nonempty (Fin 3 →[xor3Language] ZMod 2)`. -/
theorem theorem8_nonvacuous :
    ∃ (A : Type) (_ : Finite A) (_ : xor3Language.Structure A),
      2 ≤ Nat.card A ∧
      HasArityLE xor3Language 3 ∧
      HasRingRepresentation xor3Language (ZMod 2) ∧
      CohomKConsistent xor3Language 3 A (ZMod 2) ∧
      Nonempty (A →[xor3Language] ZMod 2) := by
  let strA : xor3Language.Structure (Fin 3) :=
    { funMap := fun fn _ ↦ PEmpty.elim fn
      RelMap := fun {n} R x ↦
        match n, R with
        | 3, true => x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2
        | 3, false => False
        | 0, R | 1, R | 2, R | _ + 4, R => PEmpty.elim R }
  let f : @FirstOrder.Language.Hom xor3Language (Fin 3) (ZMod 2) strA xor3TargetStructure :=
    { toFun := fun i ↦ if i = 0 then 1 else 0
      map_fun' := fun {n} fn _ ↦ PEmpty.elim fn
      map_rel' := fun {n} R x hx ↦ by
        match n, R with
        | 3, true =>
          rcases hx with ⟨h0, h1, h2⟩
          rw [xor3Target_relMap_true]
          simp only [Function.comp_apply, h0, h1, h2]
          decide
        | 3, false => exact False.elim hx
        | 0, R | 1, R | 2, R | _ + 4, R => exact PEmpty.elim R }
  refine ⟨Fin 3, inferInstance, strA, by simp, xor3Language_hasArityLE,
    xor3Target_hasRingRepresentation, ?_, ⟨f⟩⟩
  exact @cohomKConsistent_of_hom xor3Language (Fin 3) (ZMod 2) strA xor3TargetStructure 3 ⟨f⟩

attribute [nolint defsWithUnderscore]
  AffineEquation HasRingRepresentation RingRepresentation.coeff RingRepresentation.rhs
  RingRepresentation.ring xor3Language xor3TargetStructure

end Papers.lipics_mfcs_2022_75
