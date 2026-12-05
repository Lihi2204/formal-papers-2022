module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.lipics_itcs_2022_48.Hypergraph

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tensors, Subrank, and Slice Rank

This module formalizes `k`-tensors over a field `K`, tensor restriction `f' ≤ f`, subrank
`Q(f)`, asymptotic subrank `Q̃(f)`, tensor rank `R(f)`, slice rank `SR(f)`, asymptotic slice rank
`SR̃(f)`, Tao's bound `Q(f) ≤ SR(f)` and `Q̃(f) ≤ SR̃(f)`, Example 32, and a clean bridge to
`Cslib.Tensor` for `k = 3`, corresponding to Section 3.1 of *Larger Corner-Free Sets from
Combinatorial Degenerations* (LIPIcs ITCS 2022, 48).

## Main definitions

- `KTensor`, `KTensor.tprod`, `KTensor.tpow`, `KTensor.support`, `KTensor.unitTensor`:
  `k`-way arrays over `K`, tensor product, tensor power, support, and unit tensor `⟨r⟩`.
- `KTensor.IsRestriction`: `f' ≤ f` via linear maps on the `k` tensor legs.
- `KTensor.subrank`, `KTensor.asympSubrank`: `Q(f)` and `Q̃(f)`.
- `KTensor.tensorRank`: tensor rank `R(f)`.
- `KTensor.IsSliceRankOne`, `KTensor.sliceRank`, `KTensor.asympSliceRank`: slice rank `SR(f)` and
  asymptotic slice rank `SR̃(f)`.

## Main results

- `KTensor.example32_restriction`: Example 32 (`e_0 ⊗ (e_0 ⊗ e_0 + e_1 ⊗ e_1) ≤ e_0^{\otimes 3} +
  e_1^{\otimes 3}`).
- `KTensor.tendsto_asympSubrank`: Fekete convergence `Q(f^{⊗ n})^{1/n} → Q̃(f)`.
- `KTensor.sliceRank_unitTensor_ge`: for `k ≥ 2` and any field `K`, `r ≤ SR(⟨r⟩)`.
- `KTensor.subrank_le_sliceRank`, `KTensor.asympSubrank_le_asympSliceRank`: `Q(f) ≤ SR(f)` and
  `Q̃(f) ≤ SR̃(f)`.
-/

namespace Papers.lipics_itcs_2022_48

open Filter Topology Finset

/-- A `k`-tensor over `K` with index types `I : Fin k → Type*`, represented by its entries in
the standard basis. -/
public abbrev KTensor (K : Type*) {k : ℕ} (I : Fin k → Type*) : Type _ :=
  (∀ i : Fin k, I i) → K

namespace KTensor

section BasicOps

variable {K : Type*} {k : ℕ} {I J L : Fin k → Type*}

/-- The support of a `k`-tensor `f`: all `k`-tuples where `f` is nonzero. -/
@[expose] public def support [Zero K] (f : KTensor K I) : Set (∀ i : Fin k, I i) :=
  {x | f x ≠ 0}

/-- The tensor product `f ⊗ g` on product index types `I i × J i`. -/
@[expose] public def tprod [Mul K] (f : KTensor K I) (g : KTensor K J) :
    KTensor K (fun i => I i × J i) :=
  fun x => f (fun i => (x i).1) * g (fun i => (x i).2)

/-- The `n`-th tensor power `f^{⊗ n}` on function index types `Fin n → I i`. -/
@[expose] public def tpow [CommMonoid K] (f : KTensor K I) (n : ℕ) :
    KTensor K (fun i => Fin n → I i) :=
  fun x => ∏ t : Fin n, f (fun i => x i t)

public lemma tpow_apply [CommMonoid K] (f : KTensor K I) (n : ℕ) (x : ∀ i : Fin k, Fin n → I i) :
    f.tpow n x = ∏ t : Fin n, f (fun i => x i t) := rfl

/-- The unit tensor `⟨r⟩ = ∑_{a : Fin r} e_a^{⊗ k}` of size `r`. -/
@[expose] public noncomputable def unitTensor (K : Type*) [Zero K] [One K] (k r : ℕ) :
    KTensor K (fun _ : Fin k => Fin r) := fun x => by
  classical
  exact if ∃ a : Fin r, x = (fun _ => a) then 1 else 0

@[simp] public lemma unitTensor_apply_const [Zero K] [One K] (k r : ℕ) (a : Fin r) :
    unitTensor K k r (fun _ => a) = 1 := by
  classical
  simp only [unitTensor]
  split_ifs with h
  · rfl
  · exact absurd ⟨a, rfl⟩ h

public lemma unitTensor_apply_eq_zero_of_not_const [Zero K] [One K] (k r : ℕ) {x : Fin k → Fin r}
    (hx : ¬ ∃ a : Fin r, x = (fun _ => a)) : unitTensor K k r x = 0 := by
  classical
  simp only [unitTensor]
  exact ite_eq_right_iff.mpr fun h => absurd h hx

public lemma unitTensor_apply_eq_one_iff [Zero K] [One K] [NeZero (1 : K)] (k r : ℕ)
    (x : Fin k → Fin r) :
    unitTensor K k r x = 1 ↔ ∃ a : Fin r, x = (fun _ => a) := by
  classical
  simp only [unitTensor]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0.symm (NeZero.ne 1), fun h' => absurd h' h⟩

public lemma unitTensor_apply_eq_zero_iff [Zero K] [One K] [NeZero (1 : K)] (k r : ℕ)
    (x : Fin k → Fin r) :
    unitTensor K k r x = 0 ↔ ¬ ∃ a : Fin r, x = (fun _ => a) := by
  classical
  simp only [unitTensor]
  split_ifs with h
  · exact ⟨fun h1 => absurd h1 (NeZero.ne 1), fun hn => absurd h hn⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- Reindexing a `k`-tensor along equivalences on each leg. -/
@[expose] public def reindex (e : ∀ i : Fin k, I i ≃ J i) (f : KTensor K I) : KTensor K J :=
  fun x => f (fun i => (e i).symm (x i))

/-- Restriction of a `k`-tensor `f` by matrices `A i : Matrix (J i) (I i) K`:
`(restrict A f)_x = ∑_y (∏_i A_i(x_i, y_i)) * f_y`. -/
@[expose] public def restrict [CommSemiring K] [∀ i, Fintype (I i)]
    (A : ∀ i : Fin k, Matrix (J i) (I i) K) (f : KTensor K I) : KTensor K J :=
  fun x => ∑ y : (∀ i : Fin k, I i), (∏ i : Fin k, A i (x i) (y i)) * f y

public lemma restrict_apply [CommSemiring K] [∀ i, Fintype (I i)]
    (A : ∀ i : Fin k, Matrix (J i) (I i) K) (f : KTensor K I) (x : ∀ i : Fin k, J i) :
    restrict A f x = ∑ y : (∀ i : Fin k, I i), (∏ i : Fin k, A i (x i) (y i)) * f y := rfl

/-- Tensor restriction `f' ≤ f`: `f'` is obtained from `f` by applying linear maps on each of
the `k` legs. -/
@[expose] public def IsRestriction [CommSemiring K] [∀ i, Fintype (I i)]
    (f' : KTensor K J) (f : KTensor K I) : Prop :=
  ∃ A : ∀ i : Fin k, Matrix (J i) (I i) K, f' = restrict A f

public lemma restrict_sum [CommSemiring K] [∀ i, Fintype (I i)]
    (A : ∀ i : Fin k, Matrix (J i) (I i) K) {ι : Type*} (s : Finset ι)
    (f : ι → KTensor K I) :
    restrict A (fun x => ∑ m ∈ s, f m x) = fun x => ∑ m ∈ s, restrict A (f m) x := by
  funext x
  simp only [restrict, Finset.mul_sum]
  exact Finset.sum_comm

public lemma IsRestriction.refl [CommSemiring K] [∀ i, Fintype (I i)]
    (f : KTensor K I) : IsRestriction f f := by
  classical
  refine ⟨fun i => (1 : Matrix (I i) (I i) K), ?_⟩
  funext x
  simp only [restrict, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hyx (funext h).symm
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod : (∏ i : Fin k, if x i = y i then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

public lemma IsRestriction.of_reindex [CommSemiring K] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, I i ≃ J i) (f : KTensor K I) :
    IsRestriction (reindex e f) f := by
  classical
  refine ⟨fun i => Matrix.of fun j a => if (e i).symm j = a then 1 else 0, ?_⟩
  funext x
  simp only [reindex, restrict, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => (e i).symm (x i))]
  · simp
  · intro y _ hy
    have hex : ∃ i : Fin k, (e i).symm (x i) ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod : (∏ i : Fin k, if (e i).symm (x i) = y i then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

public lemma IsRestriction.trans [CommSemiring K]
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {f'' : KTensor K L} {f' : KTensor K J} {f : KTensor K I}
    (h1 : IsRestriction f'' f') (h2 : IsRestriction f' f) : IsRestriction f'' f := by
  obtain ⟨B, rfl⟩ := h1
  obtain ⟨A, rfl⟩ := h2
  refine ⟨fun i => B i * A i, ?_⟩
  funext x
  simp only [restrict, Matrix.mul_apply]
  calc ∑ y : ∀ i : Fin k, J i, (∏ i, B i (x i) (y i)) *
          ∑ z : ∀ i : Fin k, I i, (∏ i, A i (y i) (z i)) * f z
      = ∑ y : ∀ i : Fin k, J i, ∑ z : ∀ i : Fin k, I i,
          (∏ i, B i (x i) (y i) * A i (y i) (z i)) * f z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ z : ∀ i : Fin k, I i, ∑ y : ∀ i : Fin k, J i,
          (∏ i, B i (x i) (y i) * A i (y i) (z i)) * f z := Finset.sum_comm
    _ = ∑ z : ∀ i : Fin k, I i,
          (∏ i : Fin k, ∑ a : J i, B i (x i) a * A i a (z i)) * f z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        exact (Fintype.prod_sum (fun i a => B i (x i) a * A i a (z i))).symm

public lemma IsRestriction.tprod [CommSemiring K]
    {I' J' : Fin k → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {f' : KTensor K I'} {f : KTensor K I} {g' : KTensor K J'} {g : KTensor K J}
    (hf : IsRestriction f' f) (hg : IsRestriction g' g) :
    IsRestriction (tprod f' g') (tprod f g) := by
  obtain ⟨A, rfl⟩ := hf
  obtain ⟨B, rfl⟩ := hg
  refine ⟨fun i => Matrix.of fun x' y => A i x'.1 y.1 * B i x'.2 y.2, ?_⟩
  funext x
  unfold KTensor.tprod KTensor.restrict
  simp only [Matrix.of_apply]
  let e : (∀ i : Fin k, I i × J i) ≃ (∀ i : Fin k, I i) × (∀ i : Fin k, J i) :=
    ⟨fun w => (fun i => (w i).1, fun i => (w i).2), fun p i => (p.1 i, p.2 i),
      fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
  trans ∑ y₁ : ∀ i : Fin k, I i, ∑ y₂ : ∀ i : Fin k, J i,
      ((∏ i, A i (x i).1 (y₁ i)) * f y₁) * ((∏ i, B i (x i).2 (y₂ i)) * g y₂)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.mul_sum _ _ _
  · rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
    simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
    ring

public lemma tprod_tpow_isRestriction_tpow_add [CommSemiring K] [∀ i, Fintype (I i)]
    (f : KTensor K I) (m n : ℕ) :
    IsRestriction ((f.tpow m).tprod (f.tpow n)) (f.tpow (m + n)) := by
  let e : ∀ i : Fin k, (Fin (m + n) → I i) ≃ ((Fin m → I i) × (Fin n → I i)) := fun i =>
    { toFun := fun g => (fun a => g (Fin.castAdd n a), fun b => g (Fin.natAdd m b))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun g => by
        ext t
        refine Fin.addCases (fun a => by simp) (fun b => by simp) t
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext t <;> simp }
  have hre : (f.tpow m).tprod (f.tpow n) = reindex e (f.tpow (m + n)) := by
    funext x
    simp only [reindex, tprod, tpow, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      congr 1
      ext i
      simp [e]
    · refine Finset.prod_congr rfl fun b _ => ?_
      congr 1
      ext i
      simp [e]
  conv_lhs => rw [hre]
  exact IsRestriction.of_reindex e _

public lemma tpow_one_isRestriction [CommSemiring K] [∀ i, Fintype (I i)]
    (f : KTensor K I) : IsRestriction (f.tpow 1) f := by
  let e : ∀ i : Fin k, I i ≃ (Fin 1 → I i) := fun i =>
    (Equiv.funUnique (Fin 1) (I i)).symm
  have hre : f.tpow 1 = reindex e f := by
    funext x
    simp only [reindex, tpow, Fintype.prod_unique, Fin.default_eq_zero]
    rfl
  conv_lhs => rw [hre]
  exact IsRestriction.of_reindex e f

public lemma isRestriction_tpow_one [CommSemiring K] [∀ i, Fintype (I i)]
    (f : KTensor K I) : IsRestriction f (f.tpow 1) := by
  let e : ∀ i : Fin k, (Fin 1 → I i) ≃ I i := fun i =>
    Equiv.funUnique (Fin 1) (I i)
  have hre : f = reindex e (f.tpow 1) := by
    funext x
    simp only [reindex, tpow, Fintype.prod_unique, Fin.default_eq_zero]
    rfl
  conv_lhs => rw [hre]
  exact IsRestriction.of_reindex e (f.tpow 1)

public lemma unitTensor_mul_isRestriction_tprod [CommSemiring K] (k r s : ℕ) :
    IsRestriction (unitTensor K k (r * s))
      (tprod (unitTensor K k r) (unitTensor K k s)) := by
  classical
  let e : (Fin r × Fin s) ≃ Fin (r * s) := finProdFinEquiv
  have hre : unitTensor K k (r * s) =
      reindex (fun _ => e) (tprod (unitTensor K k r) (unitTensor K k s)) := by
    funext x
    simp only [reindex, tprod]
    by_cases hx : ∃ a : Fin (r * s), x = (fun _ => a)
    · obtain ⟨a, rfl⟩ := hx
      rw [unitTensor_apply_const]
      change _ = unitTensor K k r (fun _ => (e.symm a).1) *
        unitTensor K k s (fun _ => (e.symm a).2)
      rw [unitTensor_apply_const, unitTensor_apply_const, mul_one]
    · have h0 : unitTensor K k (r * s) x = 0 := by
        unfold unitTensor
        simp only [ite_eq_right_iff]
        exact fun h => absurd h hx
      rw [h0]
      by_cases h1 : ∃ b : Fin r, (fun i => (e.symm (x i)).1) = (fun _ => b)
      · obtain ⟨b, hb⟩ := h1
        have h2 : ¬ ∃ c : Fin s, (fun i => (e.symm (x i)).2) = (fun _ => c) := by
          rintro ⟨c, hc⟩
          apply hx
          refine ⟨e (b, c), funext fun i => ?_⟩
          have hb' := congrFun hb i
          have hc' := congrFun hc i
          exact e.symm_apply_eq.mp (Prod.ext hb' hc')
        have hs0 : unitTensor K k s (fun i => (e.symm (x i)).2) = 0 := by
          unfold unitTensor
          simp only [ite_eq_right_iff]
          exact fun h => absurd h h2
        rw [hs0, mul_zero]
      · have hr0 : unitTensor K k r (fun i => (e.symm (x i)).1) = 0 := by
          unfold unitTensor
          simp only [ite_eq_right_iff]
          exact fun h => absurd h h1
        rw [hr0, zero_mul]
  rw [hre]
  exact IsRestriction.of_reindex _ _

/-- **Example 32**: For `f = e_0^{\otimes 3} + e_1^{\otimes 3}` and
`f' = e_0 \otimes (e_0 \otimes e_0 + e_1 \otimes e_1)`, we have `f' ≤ f`. -/
public theorem example32_restriction (K : Type*) [CommSemiring K] :
    let f : KTensor K (fun _ : Fin 3 => Fin 2) := unitTensor K 3 2
    let f' : KTensor K (fun _ : Fin 3 => Fin 2) :=
      fun x => if x 0 = 0 ∧ x 1 = x 2 then 1 else 0
    IsRestriction f' f := by
  intro f f'
  refine ⟨fun i => Matrix.of fun a b =>
    if i = 0 then (if a = 0 then 1 else 0) else (if a = b then 1 else 0), ?_⟩
  funext x
  dsimp only [f, f', restrict]
  simp only [Matrix.of_apply]
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun y => (y 0, y 1, y 2), fun t => ![t.1, t.2.1, t.2.2],
      fun y => by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  generalize hx0 : x 0 = a0
  generalize hx1 : x 1 = a1
  generalize hx2 : x 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [unitTensor, funext_iff, Fin.forall_fin_succ]

end BasicOps

section SliceRank

variable {K : Type*} [Field K] {k : ℕ} {I J : Fin k → Type*}

/-- A `k`-tensor has slice rank one if it factors as `u(x_j) * v((x_i)_{i ≠ j})` for some
coordinate `j : Fin k`. -/
@[expose] public def IsSliceRankOne (f : KTensor K I) : Prop :=
  ∃ (j : Fin k) (u : I j → K) (v : (∀ i : {i : Fin k // i ≠ j}, I i.1) → K),
    ∀ x, f x = u (x j) * v (fun i => x i.1)

/-- The slice rank `SR(f)` of a `k`-tensor `f`: the smallest `r` such that `f` is a sum of `r`
slice-rank-one tensors. -/
@[expose] public noncomputable def sliceRank (f : KTensor K I) : ℕ :=
  sInf {r : ℕ | ∃ (s : Fin r → KTensor K I),
    (∀ m, IsSliceRankOne (s m)) ∧ f = fun x => ∑ m, s m x}

/-- Asymptotic slice rank `SR̃(f) = limsup_{n → ∞} SR(f^{⊗ n})^{1/n}`. -/
@[expose] public noncomputable def asympSliceRank (f : KTensor K I) : ℝ :=
  Filter.limsup (fun n : ℕ => ((f.tpow (n + 1)).sliceRank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop

private def splitLegEquiv (I : Fin k → Type*) (j : Fin k) :
    (∀ i : Fin k, I i) ≃ I j × (∀ i : {i : Fin k // i ≠ j}, I i.1) where
  toFun y := (y j, fun i => y i.1)
  invFun p i := if h : i = j then cast (congrArg I h.symm) p.1 else p.2 ⟨i, h⟩
  left_inv y := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])

public lemma IsSliceRankOne.restrict [∀ i, Fintype (I i)]
    (A : ∀ i : Fin k, Matrix (J i) (I i) K) {f : KTensor K I} (hf : IsSliceRankOne f) :
    IsSliceRankOne (restrict A f) := by
  classical
  obtain ⟨j, u, v, hv⟩ := hf
  refine ⟨j, fun xj => ∑ b : I j, A j xj b * u b,
    fun z => ∑ w : (∀ i : {i : Fin k // i ≠ j}, I i.1),
      (∏ i : {i : Fin k // i ≠ j}, A i.1 (z i) (w i)) * v w, fun x => ?_⟩
  dsimp only [restrict]
  have he : ∀ y : ∀ i : Fin k, I i,
      (∏ i : Fin k, A i (x i) (y i)) * f y =
        (A j (x j) (y j) * u (y j)) *
          ((∏ i : {i : Fin k // i ≠ j}, A i.1 (x i.1) (y i.1)) * v (fun i => y i.1)) := by
    intro y
    rw [hv y, ← Finset.mul_prod_erase Finset.univ (fun i => A i (x i) (y i)) (Finset.mem_univ j)]
    have hprod : (∏ i ∈ Finset.univ.erase j, A i (x i) (y i)) =
        ∏ i : {i : Fin k // i ≠ j}, A i.1 (x i.1) (y i.1) := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun _ => by simp)) _ _ fun _ => rfl
    rw [hprod]
    ring
  trans ∑ y : ∀ i : Fin k, I i,
      (A j (x j) (y j) * u (y j)) *
        ((∏ i : {i : Fin k // i ≠ j}, A i.1 (x i.1) (y i.1)) * v (fun i => y i.1))
  · exact Finset.sum_congr rfl fun y _ => he y
  · rw [← (splitLegEquiv I j).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hhead : (splitLegEquiv I j).symm (b, w) j = b := by simp [splitLegEquiv]
    have htail : (fun i : {i : Fin k // i ≠ j} => (splitLegEquiv I j).symm (b, w) i.1) = w := by
      ext ⟨i, hi⟩
      simp [splitLegEquiv, hi]
    rw [hhead, htail]
    congr 2
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    simp [splitLegEquiv, hi]

private def replaceCoord {I : Fin k → Type*} (j : Fin k)
    (a : I j) (z : ∀ i : {i : Fin k // i ≠ j}, I i.1) : ∀ i : Fin k, I i :=
  fun i => if h : i = j then cast (congrArg I h.symm) a else z ⟨i, h⟩

public lemma sliceRank_le_card [∀ i, Fintype (I i)] (f : KTensor K I) (j : Fin k) :
    f.sliceRank ≤ Fintype.card (I j) := by
  classical
  let e : Fin (Fintype.card (I j)) ≃ I j := (Fintype.equivFin (I j)).symm
  let s : Fin (Fintype.card (I j)) → KTensor K I := fun m x =>
    (if x j = e m then (1 : K) else 0) *
      f (replaceCoord j (e m) (fun i => x i.1))
  refine Nat.sInf_le ⟨s, fun m => ?_, funext fun x => ?_⟩
  · refine ⟨j, fun a => if a = e m then 1 else 0,
      fun z => f (replaceCoord j (e m) z), fun x => rfl⟩
  · symm
    have hcomp : (∑ m : Fin (Fintype.card (I j)), s m x) =
        ∑ a : I j, (if x j = a then (1 : K) else 0) *
          f (replaceCoord j a (fun i => x i.1)) :=
      Equiv.sum_comp e fun a => (if x j = a then (1 : K) else 0) *
        f (replaceCoord j a (fun i => x i.1))
    rw [hcomp, Finset.sum_eq_single (x j)]
    · simp only [ite_true, one_mul]
      congr 1
      ext i
      simp only [replaceCoord]
      split_ifs with h
      · subst h; rfl
      · rfl
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ (x j)) h

public lemma sliceRank_nonempty_of_one_le [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (f : KTensor K I) :
    {r : ℕ | ∃ (s : Fin r → KTensor K I),
      (∀ m, IsSliceRankOne (s m)) ∧ f = fun x => ∑ m, s m x}.Nonempty := by
  classical
  let j0 : Fin k := ⟨0, hk⟩
  let _ := Fintype.ofFinite (I j0)
  let e : Fin (Fintype.card (I j0)) ≃ I j0 := (Fintype.equivFin (I j0)).symm
  let s : Fin (Fintype.card (I j0)) → KTensor K I := fun m x =>
    (if x j0 = e m then (1 : K) else 0) *
      f (replaceCoord j0 (e m) (fun i => x i.1))
  refine ⟨Fintype.card (I j0), s, fun m => ?_, funext fun x => ?_⟩
  · refine ⟨j0, fun a => if a = e m then 1 else 0,
      fun z => f (replaceCoord j0 (e m) z), fun x => rfl⟩
  · symm
    have hcomp : (∑ m : Fin (Fintype.card (I j0)), s m x) =
        ∑ a : I j0, (if x j0 = a then (1 : K) else 0) *
          f (replaceCoord j0 a (fun i => x i.1)) :=
      Equiv.sum_comp e fun a => (if x j0 = a then (1 : K) else 0) *
        f (replaceCoord j0 a (fun i => x i.1))
    rw [hcomp, Finset.sum_eq_single (x j0)]
    · simp only [ite_true, one_mul]
      congr 1
      ext i
      simp only [replaceCoord]
      split_ifs with h
      · subst h; rfl
      · rfl
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ (x j0)) h

public lemma sliceRank_le_of_isRestriction [∀ i, Fintype (I i)]
    {f' : KTensor K J} {f : KTensor K I} (h : IsRestriction f' f) :
    f'.sliceRank ≤ f.sliceRank := by
  classical
  by_cases hk : 1 ≤ k
  · obtain ⟨s, hs1, hsf⟩ := Nat.sInf_mem (sliceRank_nonempty_of_one_le hk f)
    obtain ⟨A, rfl⟩ := h
    refine Nat.sInf_le ⟨fun m => restrict A (s m), fun m => (hs1 m).restrict A, ?_⟩
    conv_lhs => rw [hsf]
    exact restrict_sum A Finset.univ s
  · have hk0 : k = 0 := by omega
    subst hk0
    by_cases hf0 : f' = fun _ => 0
    · have hle : f'.sliceRank ≤ 0 :=
        Nat.sInf_le ⟨Fin.elim0, fun m => Fin.elim0 m, funext fun x => by simp [hf0]⟩
      omega
    · have hne : {r : ℕ | ∃ (s : Fin r → KTensor K J),
          (∀ m, IsSliceRankOne (s m)) ∧ f' = fun x => ∑ m, s m x} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨s, hs1, hsf'⟩
        rcases r with _ | r
        · apply hf0
          funext x
          simpa using congrFun hsf' x
        · obtain ⟨j, -⟩ := hs1 0
          exact Fin.elim0 j
      have hsr : f'.sliceRank = 0 := by rw [sliceRank, hne, Nat.sInf_empty]
      rw [hsr]
      exact Nat.zero_le _

private def diagTensor (K : Type*) [Zero K] (k r : ℕ) (c : Fin r → K) :
    KTensor K (fun _ : Fin (k + 2) => Fin r) :=
  fun x => if ∀ i : Fin (k + 2), x i = x 0 then c (x 0) else 0

private def contractAux {k r : ℕ} {j' : Fin (k + 2)}
    (x₀ : Fin r) (z : {i : Fin (k + 2) // i ≠ j'} → Fin r)
    (i : {i : Fin (k + 3) // i ≠ j'.succ}) : Fin r :=
  Fin.cases (motive := fun t => t ≠ j'.succ → Fin r)
    (fun _ => x₀) (fun i' hi' => z ⟨i', fun h => hi' (congrArg Fin.succ h)⟩) i.1 i.2

private lemma diagTensor_sliceRank_ge :
    ∀ (k r : ℕ) (c : Fin r → K), (∀ a : Fin r, c a ≠ 0) →
      r ≤ (diagTensor K k r c).sliceRank := by
  intro k
  induction k with
  | zero =>
    intro r c hc
    let M : ℕ := (diagTensor K 0 r c).sliceRank
    have hne := sliceRank_nonempty_of_one_le (by omega) (diagTensor K 0 r c)
    obtain ⟨s, hs1, hsf⟩ := Nat.sInf_mem hne
    change Fin M → KTensor K (fun _ : Fin 2 => Fin r) at s
    change ∀ m : Fin M, IsSliceRankOne (s m) at hs1
    change diagTensor K 0 r c = fun x => ∑ m : Fin M, s m x at hsf
    choose j u v hsv using hs1
    let a : Fin M → Fin r → K := fun m t =>
      if j m = 0 then u m t else v m (fun _ => t)
    let b : Fin M → Fin r → K := fun m t =>
      if j m = 0 then v m (fun _ => t) else u m t
    have hmul : ∀ (m : Fin M) (x₀ x₁ : Fin r),
        s m ![x₀, x₁] = a m x₀ * b m x₁ := by
      intro m x₀ x₁
      rw [hsv m]
      by_cases hjm : j m = 0
      · simp only [a, b, hjm, ite_true, Matrix.cons_val_zero]
        congr 1
        congr 1
        ext ⟨i, hi⟩
        fin_cases i
        · exact absurd hjm.symm hi
        · rfl
      · have hjm1 : j m = 1 := by omega
        simp only [a, b, hjm, ite_false]
        have hu_eq : u m (![x₀, x₁] (j m)) = u m x₁ := by simp [hjm1]
        have hv_eq : v m (fun i => ![x₀, x₁] i.1) = v m (fun _ => x₀) := by
          have hfun : (fun i : {i : Fin 2 // i ≠ j m} => ![x₀, x₁] i.1) = fun _ => x₀ := by
            ext ⟨i, hi⟩
            fin_cases i
            · rfl
            · exact (hi hjm1.symm).elim
          rw [hfun]
        rw [hu_eq, hv_eq, mul_comm]
    let L₁ : (Fin r → K) →ₗ[K] (Fin M → K) :=
      { toFun := fun w m => ∑ x₁ : Fin r, b m x₁ * w x₁
        map_add' := fun w₁ w₂ => by
          ext m; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun t w => by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    let L₂ : (Fin M → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun z x₀ => (c x₀)⁻¹ * ∑ m, a m x₀ * z m
        map_add' := fun z₁ z₂ => by
          ext x₀
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun t z => by
          ext x₀
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    have hcomp : ∀ w : Fin r → K, L₂ (L₁ w) = w := by
      intro w
      ext x₀
      simp only [L₂, L₁, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∑ m : Fin M, a m x₀ * ∑ x₁ : Fin r, b m x₁ * w x₁ =
          ∑ x₁ : Fin r, (∑ m : Fin M, a m x₀ * b m x₁) * w x₁ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum]
      have hdiag : ∀ x₁ : Fin r, (∑ m : Fin M, a m x₀ * b m x₁) =
          if x₁ = x₀ then c x₀ else 0 := by
        intro x₁
        have hpt := congrFun hsf ![x₀, x₁]
        simp_rw [← hmul]
        rw [← hpt]
        by_cases hx10 : x₁ = x₀
        · have hL : diagTensor K 0 r c ![x₀, x₁] = c x₀ := by
            simp only [diagTensor]
            split_ifs
            · rfl
            · exact absurd (fun i => by fin_cases i <;> simp [hx10]) ‹_›
          rw [hL, ite_eq_left_iff.mpr fun h => absurd hx10 h]
        · have hL : diagTensor K 0 r c ![x₀, x₁] = 0 := by
            simp only [diagTensor]
            split_ifs
            · exact absurd (‹∀ i : Fin 2, ![x₀, x₁] i = ![x₀, x₁] 0› 1) hx10
            · rfl
          rw [hL, ite_eq_right_iff.mpr fun h => absurd h hx10]
      simp_rw [hdiag, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [hc x₀]
    have hinj : Function.Injective L₁ := fun w₁ w₂ h => by
      have := congrArg L₂ h
      rwa [hcomp, hcomp] at this
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fin_fun] using hfin
  | succ k ih =>
    intro r c hc
    classical
    let M : ℕ := (diagTensor K (k + 1) r c).sliceRank
    have hne := sliceRank_nonempty_of_one_le (by omega) (diagTensor K (k + 1) r c)
    obtain ⟨s, hs1, hsf⟩ := Nat.sInf_mem hne
    change Fin M → KTensor K (fun _ : Fin (k + 3) => Fin r) at s
    change ∀ m : Fin M, IsSliceRankOne (s m) at hs1
    change diagTensor K (k + 1) r c = fun x => ∑ m : Fin M, s m x at hsf
    choose j u v hsv using hs1
    let M₀ : Finset (Fin M) := Finset.univ.filter fun m : Fin M => j m = 0
    let L : (Fin r → K) →ₗ[K] (M₀ → K) :=
      { toFun := fun w m => ∑ x₀ : Fin r, u m.1 x₀ * w x₀
        map_add' := fun w₁ w₂ => by
          ext m; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun t w => by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    let W := LinearMap.ker L
    have hrk : Module.finrank K (LinearMap.range L) + Module.finrank K W = r := by
      simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank K (LinearMap.range L) ≤ M₀.card := by
      have hsub := Submodule.finrank_le (LinearMap.range L)
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hsub
    let suppFin : Finset (Finset (Fin r)) :=
      Finset.univ.filter fun S : Finset (Fin r) =>
        ∃ w ∈ W, ∀ i : Fin r, i ∈ S ↔ w i ≠ 0
    have hsupp_ne : suppFin.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, W.zero_mem, ?_⟩⟩
      intro i; simp
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image suppFin Finset.card hsupp_ne
    obtain ⟨w₀, hw₀_mem, hw₀_supp⟩ := (Finset.mem_filter.mp hS_mem).2
    let res : W →ₗ[K] (S → K) :=
      { toFun := fun w i => w.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective res := by
      rw [injective_iff_map_eq_zero]
      intro ⟨w, hwW⟩ hres0
      ext i
      by_contra hwi
      have hiS : i ∉ S := fun hiS =>
        hwi (congrFun hres0 ⟨i, hiS⟩)
      let T := Finset.univ.filter fun a : Fin r => (w₀ + w) a ≠ 0
      have hT_mem : T ∈ suppFin := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₀ + w, W.add_mem hw₀_mem hwW, ?_⟩
        intro a; simp [T]
      have hsubST : insert i S ⊆ T := by
        intro a ha
        simp only [Finset.mem_insert] at ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
        rcases ha with h_eq | haS
        · subst h_eq
          have hw0i : w₀ a = 0 := by
            by_contra h
            exact hiS ((hw₀_supp a).mpr h)
          rw [hw0i, zero_add]
          exact hwi
        · have hwa : w a = 0 := congrFun hres0 ⟨a, haS⟩
          rw [hwa, add_zero]
          exact (hw₀_supp a).mp haS
      have hlt : S.card < T.card := by
        have h1 : S.card < (insert i S).card := by
          rw [Finset.card_insert_of_notMem hiS]; omega
        exact h1.trans_le (Finset.card_le_card hsubST)
      exact (lt_of_lt_of_le hlt (hS_max T hT_mem)).false
    have hWle : Module.finrank K W ≤ S.card := by
      have := LinearMap.finrank_le_finrank_of_injective hres_inj
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let c' : Fin S.card → K := fun a => w₀ (eS a).1 * c (eS a).1
    have hc' : ∀ a : Fin S.card, c' a ≠ 0 := fun a =>
      mul_ne_zero ((hw₀_supp (eS a).1).mp (eS a).2) (hc (eS a).1)
    let Mrest : Finset (Fin M) := Finset.univ \ M₀
    let eM : Fin Mrest.card ≃ Mrest := (Fintype.equivFinOfCardEq (Fintype.card_coe Mrest)).symm
    let mkCons := fun (x₀ : Fin r) (y : Fin (k + 2) → Fin S.card) =>
      Fin.cons (α := fun _ : Fin (k + 3) => Fin r) x₀ fun i => (eS (y i)).1
    let s' : Fin Mrest.card → KTensor K (fun _ : Fin (k + 2) => Fin S.card) :=
      fun t y => ∑ x₀ : Fin r, w₀ x₀ * s (eM t).1 (mkCons x₀ y)
    have hs'1 : ∀ t : Fin Mrest.card, IsSliceRankOne (s' t) := by
      intro t
      let m := (eM t).1
      have hm_ne : j m ≠ 0 := by
        have hm := (eM t).2
        simp only [Mrest, Finset.mem_sdiff, Finset.mem_univ, M₀, Finset.mem_filter,
          true_and] at hm
        exact hm
      obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hm_ne
      refine ⟨j', fun a => u m (eS a).1,
        fun z => ∑ x₀ : Fin r, w₀ x₀ *
          v m (fun i => contractAux (j' := j') x₀ (fun p => (eS (z p)).1)
            ⟨i.1, hj'.symm ▸ i.2⟩),
        fun y => ?_⟩
      simp only [s']
      have hterm : ∀ x₀ : Fin r,
          w₀ x₀ * s m (mkCons x₀ y) =
            u m (eS (y j')).1 * (w₀ x₀ *
              v m (fun i => contractAux (j' := j') x₀ (fun p => (eS (y p.1)).1)
                ⟨i.1, hj'.symm ▸ i.2⟩)) := by
        intro x₀
        rw [hsv m]
        have hhead : (mkCons x₀ y) (j m) = (eS (y j')).1 := by
          simp only [mkCons, ← hj', Fin.cons_succ]
        have htail : (fun i : {i : Fin (k + 3) // i ≠ j m} => (mkCons x₀ y) i.1) =
            fun i : {i : Fin (k + 3) // i ≠ j m} =>
              contractAux (j' := j') x₀ (fun p => (eS (y p.1)).1)
                ⟨i.1, hj'.symm ▸ i.2⟩ := by
          ext ⟨i, hi⟩
          revert hi
          refine Fin.cases ?_ ?_ i
          · intro _; rfl
          · intro i' _; rfl
        rw [hhead, htail]
        ring
      trans ∑ x₀ : Fin r, u m (eS (y j')).1 * (w₀ x₀ *
          v m (fun i => contractAux (j' := j') x₀ (fun p => (eS (y p.1)).1)
            ⟨i.1, hj'.symm ▸ i.2⟩))
      · exact Finset.sum_congr rfl fun x₀ _ => hterm x₀
      · rw [← Finset.mul_sum]
    have hsum_eq : diagTensor K k S.card c' = fun y => ∑ t : Fin Mrest.card, s' t y := by
      funext y
      have hdiag_lhs : diagTensor K k S.card c' y =
          ∑ x₀ : Fin r, w₀ x₀ * diagTensor K (k + 1) r c (mkCons x₀ y) := by
        let y₀ := (eS (y 0)).1
        rw [Finset.sum_eq_single y₀]
        · by_cases hconst : ∀ i : Fin (k + 2), y i = y 0
          · have hcons : ∀ i : Fin (k + 3), (mkCons y₀ y) i = y₀ := by
              intro i
              refine Fin.cases rfl (fun i' => ?_) i
              simp [mkCons, hconst i', y₀]
            have hL1 : diagTensor K k S.card c' y = c' (y 0) := by
              simp only [diagTensor]
              split_ifs
              · rfl
              · exact absurd hconst ‹_›
            have hR1 : diagTensor K (k + 1) r c (mkCons y₀ y) = c y₀ := by
              simp only [diagTensor]
              split_ifs
              · simp [mkCons]
              · exact absurd (fun i => by rw [hcons i, hcons 0]) ‹_›
            rw [hL1, hR1]
          · have hnot : ¬ ∀ i : Fin (k + 3), (mkCons y₀ y) i = (mkCons y₀ y) 0 := by
              intro hall
              apply hconst
              intro i
              have hi := hall i.succ
              simp only [mkCons, Fin.cons_zero, Fin.cons_succ] at hi
              exact eS.injective (Subtype.ext hi)
            have hL0 : diagTensor K k S.card c' y = 0 := by
              simp only [diagTensor]
              split_ifs
              · exact absurd ‹_› hconst
              · rfl
            have hR0 : diagTensor K (k + 1) r c (mkCons y₀ y) = 0 := by
              simp only [diagTensor]
              split_ifs
              · exact absurd ‹_› hnot
              · rfl
            rw [hL0, hR0, mul_zero]
        · intro x₀ _ hx₀
          have hnot : ¬ ∀ i : Fin (k + 3), (mkCons x₀ y) i = (mkCons x₀ y) 0 := by
            intro hall
            apply hx₀
            have h0 := hall (Fin.succ 0)
            simp only [mkCons, Fin.cons_zero, Fin.cons_succ] at h0
            exact h0.symm
          have hR0 : diagTensor K (k + 1) r c (mkCons x₀ y) = 0 := by
            simp only [diagTensor]
            split_ifs
            · exact absurd ‹_› hnot
            · rfl
          rw [hR0, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ y₀) h
      rw [hdiag_lhs]
      simp_rw [hsf, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sdiff (Finset.subset_univ M₀)]
      have hM0_zero : ∑ m ∈ M₀, ∑ x₀ : Fin r, w₀ x₀ * s m (mkCons x₀ y) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm0 : j m = 0 := (Finset.mem_filter.mp hm).2
        let d₀ : Fin r := (eS (y 0)).1
        have htail_indep : ∀ x₀ : Fin r,
            (fun i : {i : Fin (k + 3) // i ≠ j m} => (mkCons x₀ y) i.1) =
            (fun i : {i : Fin (k + 3) // i ≠ j m} =>
              Fin.cases (motive := fun _ => Fin r) d₀
                (fun i' => (eS (y i')).1) i.1) := by
          intro x₀
          ext ⟨i, hi⟩
          revert hi
          refine Fin.cases ?_ ?_ i
          · intro hi; exact (hi hm0.symm).elim
          · intro i' _; rfl
        have hw₀ : ∑ x₀ : Fin r, u m x₀ * w₀ x₀ = 0 := by
          have := congrFun (LinearMap.mem_ker.mp hw₀_mem) ⟨m, hm⟩
          simpa [L] using this
        have hterm0 : ∀ x₀ : Fin r, w₀ x₀ * s m (mkCons x₀ y) =
            (u m x₀ * w₀ x₀) *
              v m (fun i : {i : Fin (k + 3) // i ≠ j m} =>
                Fin.cases (motive := fun _ => Fin r) d₀
                  (fun i' => (eS (y i')).1) i.1) := by
          intro x₀
          rw [hsv m, htail_indep x₀]
          have h0 : (mkCons x₀ y) (j m) = x₀ := by
            simp only [mkCons, hm0, Fin.cons_zero]
          rw [h0]
          ring
        simp_rw [hterm0, ← Finset.sum_mul, hw₀, zero_mul]
      rw [hM0_zero, add_zero]
      change ∑ m ∈ Mrest, ∑ x₀ : Fin r, w₀ x₀ * s m (mkCons x₀ y) =
        ∑ t : Fin Mrest.card, s' t y
      rw [← Finset.sum_coe_sort Mrest]
      exact (Equiv.sum_comp eM
        (fun m : Mrest => ∑ x₀ : Fin r, w₀ x₀ * s m.1 (mkCons x₀ y))).symm
    have hSR_S : S.card ≤ (diagTensor K k S.card c').sliceRank := ih S.card c' hc'
    have hSR_le : (diagTensor K k S.card c').sliceRank ≤ Mrest.card :=
      Nat.sInf_le ⟨s', hs'1, hsum_eq⟩
    have hMrest_card : Mrest.card = M - M₀.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M₀), Finset.card_univ, Fintype.card_fin]
    have hM0_le : M₀.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ M₀
    omega

/-- **Tao's slice-rank normalization lemma**: For `k ≥ 2` and any field `K`,
`r ≤ SR(⟨r⟩)`. -/
public theorem sliceRank_unitTensor_ge {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    r ≤ (unitTensor K k r).sliceRank := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : unitTensor K (m + 2) r = diagTensor K m r (fun _ => 1) := by
    classical
    funext x
    simp only [unitTensor, diagTensor]
    split_ifs with h1 h2 h2
    · rfl
    · obtain ⟨a, rfl⟩ := h1
      exfalso; exact h2 (fun _ => rfl)
    · exfalso; exact h1 ⟨x 0, funext h2⟩
    · rfl
  rw [hu]
  exact diagTensor_sliceRank_ge m r (fun _ => 1) (fun _ => one_ne_zero)

end SliceRank

section SubrankAndRank

variable {K : Type*} [Field K] {k : ℕ} {I J : Fin k → Type*}

/-- **Definition (Section 3.1, Strassen)**: The subrank of a `k`-tensor `f`:
`Q(f) = sup {r : ⟨r⟩ ≤ f}`. -/
@[expose] public noncomputable def subrank [∀ i, Fintype (I i)] (f : KTensor K I) : ℕ :=
  sSup {r : ℕ | IsRestriction (unitTensor K k r) f}

/-- **Definition (Section 3.1, Strassen)**: The tensor rank of a `k`-tensor `f`:
`R(f) = inf {r : f ≤ ⟨r⟩}`. -/
@[expose] public noncomputable def tensorRank (f : KTensor K I) : ℕ :=
  sInf {r : ℕ | IsRestriction f (unitTensor K k r)}

public lemma subrank_le_sliceRank (hk : 2 ≤ k) [∀ i, Fintype (I i)] (f : KTensor K I) :
    f.subrank ≤ f.sliceRank := by
  by_cases hne : {r : ℕ | IsRestriction (unitTensor K k r) f}.Nonempty
  · refine csSup_le hne ?_
    intro r hr
    exact (sliceRank_unitTensor_ge (K := K) hk r).trans (sliceRank_le_of_isRestriction hr)
  · simp only [Set.not_nonempty_iff_eq_empty] at hne
    rw [subrank, hne, csSup_empty]
    exact Nat.zero_le _

public lemma subrank_le_card (hk : 2 ≤ k) [∀ i, Fintype (I i)] (f : KTensor K I) (j : Fin k) :
    f.subrank ≤ Fintype.card (I j) :=
  (subrank_le_sliceRank hk f).trans (sliceRank_le_card f j)

public lemma isRestriction_unitTensor_of_le (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    {f : KTensor K I} {r : ℕ} (hr : IsRestriction (unitTensor K k r) f) :
    r ≤ f.subrank := by
  refine le_csSup ?_ hr
  refine ⟨Fintype.card (I ⟨0, by omega⟩), fun s hs => ?_⟩
  exact (sliceRank_unitTensor_ge (K := K) hk s).trans
    ((sliceRank_le_of_isRestriction hs).trans (sliceRank_le_card f ⟨0, by omega⟩))

public lemma zero_isRestriction_unitTensor (hk : 1 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) : IsRestriction (unitTensor K k 0) f := by
  refine ⟨fun _ => Matrix.of fun a _ => Fin.elim0 a, ?_⟩
  funext x
  exact Fin.elim0 (x ⟨0, hk⟩)

public lemma one_le_subrank_of_ne_zero (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    {f : KTensor K I} (hf : f ≠ fun _ => 0) : 1 ≤ f.subrank := by
  classical
  have hex : ∃ x : ∀ i : Fin k, I i, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨y, hy⟩ := hex
  have h1 : IsRestriction (unitTensor K k 1) f := by
    let j0 : Fin k := ⟨0, by omega⟩
    refine ⟨fun i => Matrix.of fun _ a =>
      if a = y i then (if i = j0 then (f y)⁻¹ else 1) else 0, ?_⟩
    funext x
    have hx : x = fun _ => (0 : Fin 1) := by funext i; exact Fin.eq_zero (x i)
    rw [hx, unitTensor_apply_const]
    simp only [restrict, Matrix.of_apply]
    rw [Finset.sum_eq_single y]
    · have hprod :
          (∏ i : Fin k, if y i = y i then (if i = j0 then (f y)⁻¹ else (1 : K)) else 0) =
            (f y)⁻¹ := by
        simp only [ite_true, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hprod, inv_mul_cancel₀ hy]
    · intro z _ hzy
      have hex' : ∃ i : Fin k, z i ≠ y i := by
        by_contra h
        push Not at h
        exact hzy (funext h)
      obtain ⟨i₀, hi₀⟩ := hex'
      have hprod :
          (∏ i : Fin k, if z i = y i then (if i = j0 then (f y)⁻¹ else (1 : K)) else 0) =
            0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ y) h
  exact isRestriction_unitTensor_of_le hk h1

public lemma isRestriction_unitTensor_subrank (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) : IsRestriction (unitTensor K k f.subrank) f := by
  have hne : {r : ℕ | IsRestriction (unitTensor K k r) f}.Nonempty :=
    ⟨0, zero_isRestriction_unitTensor (by omega) f⟩
  have hbdd : BddAbove {r : ℕ | IsRestriction (unitTensor K k r) f} :=
    ⟨Fintype.card (I ⟨0, by omega⟩), fun s hs =>
      (sliceRank_unitTensor_ge (K := K) hk s).trans
        ((sliceRank_le_of_isRestriction hs).trans (sliceRank_le_card f ⟨0, by omega⟩))⟩
  exact Nat.sSup_mem hne hbdd

public lemma subrank_le_of_isRestriction (hk : 2 ≤ k)
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {f' : KTensor K J} {f : KTensor K I} (h : IsRestriction f' f) :
    f'.subrank ≤ f.subrank :=
  isRestriction_unitTensor_of_le hk ((isRestriction_unitTensor_subrank hk f').trans h)

public lemma subrank_mul_le_tprod (hk : 2 ≤ k)
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (f : KTensor K I) (g : KTensor K J) :
    f.subrank * g.subrank ≤ (f.tprod g).subrank := by
  have hrf := isRestriction_unitTensor_subrank hk f
  have hrg := isRestriction_unitTensor_subrank hk g
  exact isRestriction_unitTensor_of_le hk
    ((unitTensor_mul_isRestriction_tprod k f.subrank g.subrank).trans (hrf.tprod hrg))

public lemma subrank_tpow_add (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) (m n : ℕ) :
    (f.tpow m).subrank * (f.tpow n).subrank ≤ (f.tpow (m + n)).subrank := by
  have h1 := subrank_mul_le_tprod hk (f.tpow m) (f.tpow n)
  have h2 := subrank_le_of_isRestriction hk (tprod_tpow_isRestriction_tpow_add f m n)
  exact h1.trans h2

/-- **Definition (Section 3.1, Strassen)**: Asymptotic subrank of a `k`-tensor `f`:
`Q̃(f) = sup_{n ≥ 1} Q(f^{⊗ n})^{1/n}`. -/
@[expose] public noncomputable def asympSubrank [∀ i, Fintype (I i)] (f : KTensor K I) : ℝ :=
  ⨆ n : ℕ, ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)

public lemma rpow_subrank_tpow_le_card (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) (j : Fin k) (n : ℕ) :
    ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ Fintype.card (I j) := by
  have hle : (f.tpow (n + 1)).subrank ≤ (Fintype.card (I j)) ^ (n + 1) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using subrank_le_card hk (f.tpow (n + 1)) j
  have hleR : ((f.tpow (n + 1)).subrank : ℝ) ≤ (Fintype.card (I j) : ℝ) ^ (n + 1) := by
    exact_mod_cast hle
  calc ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
      ≤ ((Fintype.card (I j) : ℝ) ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by gcongr
    _ = Fintype.card (I j) :=
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.add_one_ne_zero n)

public lemma bddAbove_range_rpow_subrank (hk : 2 ≤ k) [∀ i, Fintype (I i)] (f : KTensor K I) :
    BddAbove (Set.range fun n : ℕ =>
      ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) := by
  refine ⟨Fintype.card (I ⟨0, by omega⟩), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact rpow_subrank_tpow_le_card hk f ⟨0, by omega⟩ n

public lemma rpow_subrank_tpow_le_asympSubrank (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) {n : ℕ} (hn : 1 ≤ n) :
    ((f.tpow n).subrank : ℝ) ^ ((n : ℝ)⁻¹) ≤ f.asympSubrank := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact le_ciSup (bddAbove_range_rpow_subrank hk f) m

public lemma subrank_le_asympSubrank (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) : (f.subrank : ℝ) ≤ f.asympSubrank := by
  classical
  have h1 : f.subrank ≤ (f.tpow 1).subrank :=
    subrank_le_of_isRestriction hk (isRestriction_tpow_one f)
  have h1R : (f.subrank : ℝ) ≤ ((f.tpow 1).subrank : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr h1
  exact h1R.trans (rpow_subrank_tpow_le_asympSubrank hk f le_rfl)

public lemma asympSubrank_eq_zero_of_eq_zero (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    {f : KTensor K I} (hf : f = fun _ => 0) : f.asympSubrank = 0 := by
  have hsub0 : ∀ n : ℕ, (f.tpow (n + 1)).subrank = 0 := by
    intro n
    have ht0 : f.tpow (n + 1) = fun _ => 0 := by
      funext x
      simp [tpow, hf, zero_pow (Nat.succ_ne_zero n)]
    have h0 : (f.tpow (n + 1)).sliceRank = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Fin.elim0, fun m => Fin.elim0 m, ?_⟩)
      funext x
      simp [ht0]
    exact Nat.le_zero.mp ((subrank_le_sliceRank hk _).trans h0.le)
  have hzero : ∀ n : ℕ, ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) = 0 := fun n => by
    rw [hsub0 n, Nat.cast_zero, Real.zero_rpow (by positivity)]
  dsimp only [asympSubrank]
  simp_rw [hzero]
  simp

/-- **Fekete's lemma for asymptotic subrank**:
`Q(f^{⊗ n})^{1/n} → Q̃(f)` as `n → ∞`. -/
public theorem tendsto_asympSubrank (hk : 2 ≤ k) [∀ i, Fintype (I i)]
    (f : KTensor K I) :
    Tendsto (fun n : ℕ => ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 f.asympSubrank) := by
  classical
  by_cases hf : f = fun _ => 0
  · rw [asympSubrank_eq_zero_of_eq_zero hk hf]
    refine tendsto_const_nhds.congr fun n => ?_
    have ht0 : f.tpow (n + 1) = fun _ => 0 := by
      funext x; simp [tpow, hf, zero_pow (Nat.succ_ne_zero n)]
    have h0 : (f.tpow (n + 1)).subrank = 0 := by
      have hsr : (f.tpow (n + 1)).sliceRank = 0 := by
        refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Fin.elim0, fun m => Fin.elim0 m, ?_⟩)
        funext x; simp [ht0]
      exact Nat.le_zero.mp ((subrank_le_sliceRank hk _).trans hsr.le)
    rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity)]
  · have hpos_n : ∀ n : ℕ, 1 ≤ (f.tpow n).subrank := by
      intro n
      apply one_le_subrank_of_ne_zero hk
      have hex : ∃ x : ∀ i : Fin k, I i, f x ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (funext h)
      obtain ⟨y, hy⟩ := hex
      intro h0
      have hval := congrFun h0 (fun i _ => y i)
      simp only [tpow, Finset.prod_const, Finset.card_fin] at hval
      exact hy (by_contra fun hne => pow_ne_zero n hne hval)
    set a : ℕ → ℝ := fun n => ((f.tpow n).subrank : ℝ) with ha
    have hapos : ∀ n, 0 < a n := fun n => Nat.cast_pos.2 (hpos_n n)
    set u : ℕ → ℝ := fun n => (a n)⁻¹ with hu
    have hsub : Submultiplicative u := fun m n => by
      simpa only [hu, ← mul_inv] using inv_anti₀ (mul_pos (hapos m) (hapos n))
        (by simpa only [ha, Nat.cast_mul] using
          (Nat.cast_le (α := ℝ)).2 (subrank_tpow_add hk f m n))
    have hunn : ∀ n, 0 ≤ u n := fun n => (inv_pos.2 (hapos n)).le
    let j0 : Fin k := ⟨0, by omega⟩
    have hcard_pos : 0 < Fintype.card (I j0) := by
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
      apply hf
      funext x
      exact (IsEmpty.false (x j0)).elim
    have hcardR : (0 : ℝ) < Fintype.card (I j0) := Nat.cast_pos.2 hcard_pos
    have hlow : (Fintype.card (I j0) : ℝ)⁻¹ ≤ hsub.lim := by
      change _ ≤ sInf _
      refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
      have hle_n : (f.tpow n).subrank ≤ (Fintype.card (I j0)) ^ n := by
        simpa [Fintype.card_fun, Fintype.card_fin] using subrank_le_card hk (f.tpow n) j0
      have h1 : (Fintype.card (I j0) : ℝ)⁻¹ ^ n ≤ u n := by
        simpa only [hu, ha, inv_pow, Nat.cast_pow] using inv_anti₀ (hapos n)
          (Nat.cast_le.2 hle_n)
      calc (Fintype.card (I j0) : ℝ)⁻¹ = ((Fintype.card (I j0) : ℝ)⁻¹ ^ n) ^ (n : ℝ)⁻¹ :=
            (Real.pow_rpow_inv_natCast (by positivity) hn0).symm
        _ ≤ u n ^ (n : ℝ)⁻¹ := by gcongr
    have hLpos : 0 < hsub.lim := lt_of_lt_of_le (by positivity) hlow
    have hT : Tendsto (fun n => a n ^ (n : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) := by
      refine ((hsub.tendsto_lim hunn).inv₀ hLpos.ne').congr fun n => ?_
      simp only [hu, Real.inv_rpow (hapos n).le, inv_inv]
    have hT' : Tendsto (fun n : ℕ => a (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) :=
      (tendsto_add_atTop_iff_nat 1).2 hT
    have hS : f.asympSubrank = hsub.lim⁻¹ := by
      refine le_antisymm (ciSup_le fun n => ?_) (le_of_tendsto' hT' fun n => ?_)
      · simpa only [hu, Real.inv_rpow (Nat.cast_nonneg _), inv_inv, ha] using
          inv_anti₀ hLpos (hsub.lim_le_rpow hunn (Nat.add_one_ne_zero n))
      · exact rpow_subrank_tpow_le_asympSubrank hk f (Nat.succ_pos n)
    rw [hS]
    exact hT'

/-- **Section 3.1**: For `k ≥ 2` and any field `K`, asymptotic subrank is bounded above by
asymptotic slice rank: `Q̃(f) ≤ SR̃(f)`. -/
public theorem asympSubrank_le_asympSliceRank (hk : 2 ≤ k)
    [∀ i, Fintype (I i)] (f : KTensor K I) :
    f.asympSubrank ≤ f.asympSliceRank := by
  rw [asympSliceRank, Filter.limsup_eq]
  have hlim := tendsto_asympSubrank hk f
  have hbdd : {a : ℝ | ∀ᶠ n : ℕ in atTop,
      ((f.tpow (n + 1)).sliceRank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ a}.Nonempty := by
    refine ⟨Fintype.card (I ⟨0, by omega⟩), Eventually.of_forall fun n => ?_⟩
    have hle : (f.tpow (n + 1)).sliceRank ≤ (Fintype.card (I ⟨0, by omega⟩)) ^ (n + 1) := by
      simpa [Fintype.card_fun, Fintype.card_fin] using
        sliceRank_le_card (f.tpow (n + 1)) ⟨0, by omega⟩
    have hleR : ((f.tpow (n + 1)).sliceRank : ℝ) ≤
        (Fintype.card (I ⟨0, by omega⟩) : ℝ) ^ (n + 1) := by exact_mod_cast hle
    calc ((f.tpow (n + 1)).sliceRank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
        ≤ ((Fintype.card (I ⟨0, by omega⟩) : ℝ) ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by gcongr
      _ = Fintype.card (I ⟨0, by omega⟩) :=
          Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.add_one_ne_zero n)
  refine le_csInf hbdd fun a ha => ?_
  refine le_of_tendsto hlim ?_
  filter_upwards [ha] with n hn
  have hsr : ((f.tpow (n + 1)).subrank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤
      ((f.tpow (n + 1)).sliceRank : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
    gcongr
    exact subrank_le_sliceRank hk (f.tpow (n + 1))
  exact hsr.trans hn

end SubrankAndRank

section CslibBridge

variable {K : Type*}

/-- Pack three leg coordinates into a `Fin 3`-indexed dependent tuple. -/
@[expose] public def mkTuple3 {I : Fin 3 → Type*} (x : I 0) (y : I 1) (z : I 2) :
    ∀ i : Fin 3, I i :=
  Fin.cons (α := I) x (Fin.cons (α := fun j => I j.succ) y
    (Fin.cons (α := fun j => I j.succ.succ) z finZeroElim))

@[simp] public lemma mkTuple3_zero {I : Fin 3 → Type*} (x : I 0) (y : I 1) (z : I 2) :
    mkTuple3 x y z 0 = x := rfl

@[simp] public lemma mkTuple3_one {I : Fin 3 → Type*} (x : I 0) (y : I 1) (z : I 2) :
    mkTuple3 x y z 1 = y := rfl

@[simp] public lemma mkTuple3_two {I : Fin 3 → Type*} (x : I 0) (y : I 1) (z : I 2) :
    mkTuple3 x y z 2 = z := rfl

public lemma mkTuple3_eta {I : Fin 3 → Type*} (v : ∀ i : Fin 3, I i) :
    mkTuple3 (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

/-- View a `3`-leg `KTensor K I` as a `Cslib.Tensor K (I 0) (I 1) (I 2)`. -/
@[expose] public def toCslibTensor {I : Fin 3 → Type*} (f : KTensor K I) :
    Cslib.Tensor K (I 0) (I 1) (I 2) :=
  fun x y z => f (mkTuple3 x y z)

/-- View a `Cslib.Tensor K (I 0) (I 1) (I 2)` as a `3`-leg `KTensor K I`. -/
@[expose] public def ofCslibTensor {I : Fin 3 → Type*} (T : Cslib.Tensor K (I 0) (I 1) (I 2)) :
    KTensor K I :=
  fun v => T (v 0) (v 1) (v 2)

@[simp] public lemma toCslibTensor_ofCslibTensor {I : Fin 3 → Type*}
    (T : Cslib.Tensor K (I 0) (I 1) (I 2)) :
    toCslibTensor (ofCslibTensor T) = T := rfl

@[simp] public lemma ofCslibTensor_toCslibTensor {I : Fin 3 → Type*} (f : KTensor K I) :
    ofCslibTensor (toCslibTensor f) = f := by
  funext v
  simp only [ofCslibTensor, toCslibTensor, mkTuple3_eta]

public lemma unitTensor_toCslibTensor [Zero K] [One K] (r : ℕ) :
    toCslibTensor (unitTensor K 3 r) =
      (Cslib.Tensor.unit r : Cslib.Tensor K (Fin r) (Fin r) (Fin r)) := by
  classical
  funext x y z
  simp only [toCslibTensor, unitTensor, Cslib.Tensor.unit_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    obtain ⟨a, ha⟩ := h1
    apply h2
    have h0 : x = a := by simpa using congrFun ha 0
    have h1' : y = a := by simpa using congrFun ha 1
    have h2' : z = a := by simpa using congrFun ha 2
    exact ⟨h0.trans h1'.symm, h1'.trans h2'.symm⟩
  · exfalso
    apply h1
    refine ⟨x, ?_⟩
    ext i
    fin_cases i <;> simp [h2.1, h2.2]
  · rfl

public lemma toCslibTensor_isRestriction_iff [CommSemiring K] {I J : Fin 3 → Type*}
    [∀ i, Fintype (I i)] (f' : KTensor K J) (f : KTensor K I) :
    IsRestriction f' f ↔ Cslib.Tensor.IsRestriction (toCslibTensor f') (toCslibTensor f) := by
  let e : (∀ i : Fin 3, I i) ≃ I 0 × I 1 × I 2 :=
    ⟨fun v => (v 0, v 1, v 2), fun t => mkTuple3 t.1 t.2.1 t.2.2,
      fun v => mkTuple3_eta v, fun ⟨_, _, _⟩ => rfl⟩
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨Matrix.transpose (A 0), Matrix.transpose (A 1), A 2, ?_⟩
    funext x y z
    have hx := congrFun hA (mkTuple3 x y z)
    simp only [toCslibTensor, hx, restrict, Cslib.Tensor.restrict, Fin.prod_univ_three,
      Matrix.transpose_apply]
    let g₁ : I 0 × I 1 × I 2 → K := fun t => A 0 x t.1 * A 1 y t.2.1 * A 2 z t.2.2 *
      f (mkTuple3 t.1 t.2.1 t.2.2)
    let g₂ : (∀ i : Fin 3, I i) → K := fun v =>
      A 0 (mkTuple3 x y z 0) (v 0) * A 1 (mkTuple3 x y z 1) (v 1) *
        A 2 (mkTuple3 x y z 2) (v 2) * f v
    have h1 : (∑ a : I 0, ∑ b : I 1, ∑ c : I 2, A 0 x a * A 1 y b * A 2 z c *
        f (mkTuple3 a b c)) = ∑ t : I 0 × I 1 × I 2, g₁ t := by
      exact (Finset.sum_congr rfl fun a _ =>
        (Fintype.sum_prod_type (fun p : I 1 × I 2 => g₁ (a, p))).symm).trans
        (Fintype.sum_prod_type g₁).symm
    have h2 : ∑ t : I 0 × I 1 × I 2, g₁ t = ∑ v : (∀ i : Fin 3, I i), g₂ v :=
      Fintype.sum_equiv e.symm g₁ g₂ fun ⟨a, b, c⟩ => by
        simp only [g₁, g₂, e, Equiv.coe_fn_symm_mk, mkTuple3_zero, mkTuple3_one, mkTuple3_two]
    exact h1.trans h2
  · rintro ⟨α, β, γ, hγ⟩
    let A : ∀ i : Fin 3, Matrix (J i) (I i) K :=
      Fin.cases (motive := fun i => Matrix (J i) (I i) K) (Matrix.transpose α)
        (Fin.cases (motive := fun j => Matrix (J j.succ) (I j.succ) K) (Matrix.transpose β)
          (Fin.cases (motive := fun j => Matrix (J j.succ.succ) (I j.succ.succ) K) γ
            finZeroElim))
    have hA0 : A 0 = Matrix.transpose α := rfl
    have hA1 : A 1 = Matrix.transpose β := rfl
    have hA2 : A 2 = γ := rfl
    refine ⟨A, ?_⟩
    funext v
    have hv : v = mkTuple3 (v 0) (v 1) (v 2) := (mkTuple3_eta v).symm
    have hpt := congrFun (congrFun (congrFun hγ (v 0)) (v 1)) (v 2)
    simp only [toCslibTensor, Cslib.Tensor.restrict, restrict, Fin.prod_univ_three] at hpt ⊢
    rw [hv, ← hpt]
    let g₁ : I 0 × I 1 × I 2 → K := fun t => α t.1 (v 0) * β t.2.1 (v 1) * γ (v 2) t.2.2 *
      f (mkTuple3 t.1 t.2.1 t.2.2)
    let g₂ : (∀ i : Fin 3, I i) → K := fun w =>
      A 0 (mkTuple3 (v 0) (v 1) (v 2) 0) (w 0) *
        A 1 (mkTuple3 (v 0) (v 1) (v 2) 1) (w 1) *
        A 2 (mkTuple3 (v 0) (v 1) (v 2) 2) (w 2) * f w
    have h1 : (∑ a : I 0, ∑ b : I 1, ∑ c : I 2, α a (v 0) * β b (v 1) * γ (v 2) c *
        f (mkTuple3 a b c)) = ∑ t : I 0 × I 1 × I 2, g₁ t := by
      exact (Finset.sum_congr rfl fun a _ =>
        (Fintype.sum_prod_type (fun p : I 1 × I 2 => g₁ (a, p))).symm).trans
        (Fintype.sum_prod_type g₁).symm
    have h2 : ∑ t : I 0 × I 1 × I 2, g₁ t = ∑ w : (∀ i : Fin 3, I i), g₂ w :=
      Fintype.sum_equiv e.symm g₁ g₂ fun ⟨a, b, c⟩ => by
        simp only [g₁, g₂, hA0, hA1, hA2, e, Equiv.coe_fn_symm_mk, Matrix.transpose_apply,
          mkTuple3_zero, mkTuple3_one, mkTuple3_two]
    exact h1.trans h2

end CslibBridge

end KTensor

end Papers.lipics_itcs_2022_48

