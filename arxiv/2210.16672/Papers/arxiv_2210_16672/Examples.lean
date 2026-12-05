module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, "Tight Heffter arrays from
   finite fields", arXiv:2210.16672, https://arxiv.org/abs/2210.16672. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16672.MainResults
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Examples and Non-Vacuity Witnesses

Formalizes all four worked examples and concrete parameter instances from Marco Buratti,
*"Tight Heffter arrays from finite fields"* (`arXiv:2210.16672`):

- **Example 1.2** (, `main.tex:130-137, 181`): the explicit rank-one $H(3,3)$ over
  $\mathbb{Z}_{19}$ (`example19Matrix`) and its multiplier group $\{1, 7, 11\}$
  (`example_1_2_isRankOneHeffterArray`).
- **Example 1.3** (, `main.tex:139-147, 182`): the explicit rank-one $H(3,4)$ over
  $\mathbb{F}_{25} = \mathbb{F}_5[x]/(x^2 + x + 2)$ (`example25Matrix`), its multiplier group
  $\{1, 3g + 1, 2g + 3\}$, and instantiation on `AdjoinRoot (X ^ 2 + X + C 2 : Polynomial (ZMod 5))`
  (`example_1_3_over_field`, `example_1_3_adjoinRoot`).
- **Remark & Example 3.3** (`main.tex:316-317, 322-333`): the elementary abelian non-prime
  $H(9,19)$ over $\mathbb{F}_{7^3}$ (`remark_3_2_H9_19_over_F343`), the explicit perfect globally
  simple rank-one $H(3,5)$ over $\mathbb{F}_{31}$ (`example31Matrix`), its multiplier group $C^2$,
  and the cyclic row/column shift induced by multiplication by `9`.
- **Example 6.2** (`main.tex:525-544`): the explicit agreeable rank-one $H(6,15)$ over
  $\mathbb{F}_{181}$ (`example181Matrix`) constructed from $r = 2$, $m_1 = 3$, $n_1 = 5$
  (`example_6_2_isRankOneHeffterArray`).
-/

public section

namespace Papers.arxiv_2210_16672

open Finset Polynomial
open scoped Pointwise

/-! ### Shared Finite-Verification Helpers -/

section Helpers

/-- A finite cyclic generator criterion: if `Nat.card G = N` and `r ^ (N / p) ≠ 1` for every prime
`p ∣ N`, then `Subgroup.zpowers r = ⊤`. -/
private lemma zpowers_eq_top_of_prime_div_pow_ne_one {G : Type*} [Group G] [Finite G] {N : ℕ}
    (hN : Nat.card G = N) (r : G)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ N → r ^ (N / p) ≠ 1) :
    Subgroup.zpowers r = ⊤ := by
  have hord_dvd : orderOf r ∣ N := hN ▸ orderOf_dvd_natCard r
  have hord_eq : orderOf r = N := by
    rcases hord_dvd with ⟨d, hd⟩
    have hd1 : d = 1 := by
      by_contra hdne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne
      rcases hpd with ⟨k, rfl⟩
      have hpN : p ∣ N := ⟨orderOf r * k, by linarith⟩
      have hdiv : N / p = orderOf r * k := by
        have hmul : p * (orderOf r * k) = N := by linarith
        rw [← hmul, Nat.mul_div_cancel_left _ hp.pos]
      have h1 : r ^ (N / p) = 1 := by
        rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
      exact hpow p hp hpN h1
    rw [hd1, mul_one] at hd
    exact hd.symm
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hord_eq, hN]

/-- Stabilizer membership on the image of an injective finite enumeration `x : Fin k → G`. -/
private lemma mem_stabilizer_image_iff {G : Type*} [Group G] [DecidableEq G] {k : ℕ}
    {x : Fin k → G} (hx_inj : Function.Injective x) (s : G) :
    s ∈ MulAction.stabilizer G ((Finset.univ.image x : Finset G) : Set G) ↔
      ∀ i : Fin k, ∃ j : Fin k, s * x i = x j := by
  constructor
  · intro hs i
    have hmem : s * x i ∈ ((Finset.univ.image x : Finset G) : Set G) := by
      have h1 : s * x i ∈ s • ((Finset.univ.image x : Finset G) : Set G) :=
        ⟨x i, Finset.mem_coe.mpr (Finset.mem_image_of_mem x (mem_univ i)), rfl⟩
      rwa [hs] at h1
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  · intro h
    change s • ((Finset.univ.image x : Finset G) : Set G) = _
    have hsub : Finset.univ.image (fun i ↦ s * x i) ⊆ Finset.univ.image x := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      rcases h i with ⟨j, hj⟩
      exact hj ▸ Finset.mem_image_of_mem x (mem_univ j)
    have hsinj : Function.Injective (fun i ↦ s * x i) :=
      fun _ _ heq ↦ hx_inj (mul_left_cancel heq)
    have hcard : #(Finset.univ.image (fun i ↦ s * x i)) = #(Finset.univ.image x) := by
      rw [Finset.card_image_of_injective _ hsinj, Finset.card_image_of_injective _ hx_inj]
    have heq_fin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    ext w
    simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have : s * x i ∈ Finset.univ.image x :=
        heq_fin ▸ Finset.mem_image_of_mem (fun t ↦ s * x t) (mem_univ i)
      rcases Finset.mem_image.mp this with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have : x j ∈ Finset.univ.image (fun i ↦ s * x i) :=
        heq_fin.symm ▸ Finset.mem_image_of_mem x (mem_univ j)
      rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
      exact ⟨x i, ⟨i, rfl⟩, hi⟩

/-- A rank-one outer product `[x_i * y_j]` over a finite field `Fq` is a rank-one Heffter array
with factors `X, Y` whenever `x, y` are injective enumerations of `X, Y`, `X` and `Y` are
zero-sum, and the entry set is a half-set of `Fq`. -/
private lemma rankOneHeffterArray_of_outer_enum {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} (hq : Fintype.card Fq = 2 * m * n + 1)
    {x : Fin m → Fqˣ} {y : Fin n → Fqˣ} (hx_inj : Function.Injective x)
    (hy_inj : Function.Injective y) (hA : ∀ i j, A i j = (x i : Fq) * (y j : Fq))
    (hX_sum : ∑ i : Fin m, (x i : Fq) = 0) (hY_sum : ∑ j : Fin n, (y j : Fq) = 0)
    (hV_half : BlockDesign.IsGroupHalfSet (matrixEntries A)) :
    IsRankOneHeffterArray A ∧
      IsFactorsOf A (Finset.univ.image x) (Finset.univ.image y) := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmeq : m = 0 := by omega
    subst hmeq
    have hcard : Fintype.card Fq = 1 := by simpa using hq
    exact absurd hcard (ne_of_gt Fintype.one_lt_card)
  have hn_pos : 0 < n := by
    by_contra hn0
    have hneq : n = 0 := by omega
    subst hneq
    have hcard : Fintype.card Fq = 1 := by simpa using hq
    exact absurd hcard (ne_of_gt Fintype.one_lt_card)
  have htight : IsTightHeffterArray A := by
    refine isTightHeffterArray_iff.mpr ⟨hq, hV_half, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [hA i, ← Finset.mul_sum, hY_sum, mul_zero]
    · have hcol : ∑ i : Fin m, A i j = (∑ i : Fin m, (x i : Fq)) * (y j : Fq) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ hA i j
      rw [hcol, hX_sum, zero_mul]
  have hrank : IsRankOneMatrix A := by
    rw [isRankOneMatrix_iff_outerProduct]
    refine ⟨fun i ↦ (x i : Fq), fun j ↦ (y j : Fq), ?_, ?_, hA⟩
    · intro hx0
      exact (x ⟨0, hm_pos⟩).ne_zero (congr_fun hx0 ⟨0, hm_pos⟩)
    · intro hy0
      exact (y ⟨0, hn_pos⟩).ne_zero (congr_fun hy0 ⟨0, hn_pos⟩)
  let ex : Fin m ≃ (Finset.univ.image x) :=
    Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (mem_univ i)⟩)
      ⟨fun _ _ h ↦ hx_inj (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let ey : Fin n ≃ (Finset.univ.image y) :=
    Equiv.ofBijective (fun j ↦ ⟨y j, Finset.mem_image_of_mem y (mem_univ j)⟩)
      ⟨fun _ _ h ↦ hy_inj (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩⟩
  exact ⟨isRankOneHeffterArray_iff.mpr ⟨htight, hrank⟩, isFactorsOf_iff.mpr ⟨ex, ey, hA⟩⟩

end Helpers

/-! ### Example 1.2 (, `main.tex:130-137, 181`) -/

section Example19

local instance instFactPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The $3 \times 3$ matrix over $\mathbb{Z}_{19}$ from **Example 1.2** (,
`main.tex:130-137`). -/
def example19Matrix : Matrix (Fin 3) (Fin 3) (ZMod 19) :=
  ![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]]

/-- Entry unfolding for `example19Matrix`. -/
lemma example19Matrix_def :
    example19Matrix = ![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] := by
  rfl

private lemma ex19_outer :
    ∀ (i j : Fin 3),
      (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] : Matrix (Fin 3) (Fin 3) (ZMod 19)) i j =
        (![1, 7, -8] : Fin 3 → ZMod 19) i * (![1, 3, -4] : Fin 3 → ZMod 19) j := by
  decide

private lemma ex19_halfSet :
    (¬ ∃ i j : Fin 3,
        (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] :
          Matrix (Fin 3) (Fin 3) (ZMod 19)) i j = 0) ∧
    (∀ a : ZMod 19,
      (∃ i j : Fin 3,
        (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] :
          Matrix (Fin 3) (Fin 3) (ZMod 19)) i j = a) →
      ¬ ∃ i j : Fin 3,
        (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] :
          Matrix (Fin 3) (Fin 3) (ZMod 19)) i j = -a) ∧
    (∀ a : ZMod 19, a ≠ 0 →
      (∃ i j : Fin 3,
        (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] :
          Matrix (Fin 3) (Fin 3) (ZMod 19)) i j = a) ∨
      (∃ i j : Fin 3,
        (![![1, 3, -4], ![7, 2, -9], ![-8, -5, -6]] :
          Matrix (Fin 3) (Fin 3) (ZMod 19)) i j = -a)) := by
  decide

private lemma ex19_stabX (a : ZMod 19) :
    (∀ i : Fin 3, ∃ j : Fin 3,
      a * (![1, 7, -8] : Fin 3 → ZMod 19) i = (![1, 7, -8] : Fin 3 → ZMod 19) j) ↔
      a = 1 ∨ a = 7 ∨ a = 11 := by
  revert a; decide

private lemma ex19_stabY (a : ZMod 19) :
    (∀ i : Fin 3, ∃ j : Fin 3,
      a * (![1, 3, -4] : Fin 3 → ZMod 19) i = (![1, 3, -4] : Fin 3 → ZMod 19) j) ↔
      a = 1 := by
  revert a; decide

/-- **Example 1.2** (, `main.tex:130-137, 181`): `example19Matrix` is a rank-one
$H(3,3)$ over $\mathbb{Z}_{19}$ whose multiplier group is $\{1, 7, 11\}$. -/
theorem example_1_2_isRankOneHeffterArray :
    IsRankOneHeffterArray example19Matrix ∧
      ∀ u : (ZMod 19)ˣ, u ∈ multiplierSubgroup example19Matrix ↔
        (u : ZMod 19) = 1 ∨ (u : ZMod 19) = 7 ∨ (u : ZMod 19) = 11 := by
  have hx_ne : ∀ i : Fin 3, (![1, 7, -8] : Fin 3 → ZMod 19) i ≠ 0 := by decide
  have hy_ne : ∀ j : Fin 3, (![1, 3, -4] : Fin 3 → ZMod 19) j ≠ 0 := by decide
  let x : Fin 3 → (ZMod 19)ˣ := fun i ↦ Units.mk0 (![1, 7, -8] i) (hx_ne i)
  let y : Fin 3 → (ZMod 19)ˣ := fun j ↦ Units.mk0 (![1, 3, -4] j) (hy_ne j)
  have hx_inj : Function.Injective x := by
    intro i₁ i₂ h
    have hv : (![1, 7, -8] : Fin 3 → ZMod 19) i₁ = ![1, 7, -8] i₂ := congr_arg Units.val h
    exact (by decide : ∀ a b : Fin 3,
      (![1, 7, -8] : Fin 3 → ZMod 19) a = ![1, 7, -8] b → a = b) i₁ i₂ hv
  have hy_inj : Function.Injective y := by
    intro j₁ j₂ h
    have hv : (![1, 3, -4] : Fin 3 → ZMod 19) j₁ = ![1, 3, -4] j₂ := congr_arg Units.val h
    exact (by decide : ∀ a b : Fin 3,
      (![1, 3, -4] : Fin 3 → ZMod 19) a = ![1, 3, -4] b → a = b) j₁ j₂ hv
  have hA : ∀ i j, example19Matrix i j = (x i : ZMod 19) * (y j : ZMod 19) := fun i j ↦ by
    rw [example19Matrix_def]
    exact ex19_outer i j
  have hV_half : BlockDesign.IsGroupHalfSet (matrixEntries example19Matrix) := by
    rw [BlockDesign.isGroupHalfSet_iff]
    simp_rw [mem_matrixEntries_iff, example19Matrix_def]
    exact ex19_halfSet
  have hX_sum : ∑ i : Fin 3, (x i : ZMod 19) = 0 := by
    change ∑ i : Fin 3, (![1, 7, -8] : Fin 3 → ZMod 19) i = 0; decide
  have hY_sum : ∑ j : Fin 3, (y j : ZMod 19) = 0 := by
    change ∑ j : Fin 3, (![1, 3, -4] : Fin 3 → ZMod 19) j = 0; decide
  have ⟨hRO, hfac⟩ := rankOneHeffterArray_of_outer_enum (by decide) hx_inj hy_inj hA
    hX_sum hY_sum hV_half
  have hmult := (proposition_4_1_multipliers hRO hfac).2.1
  have hS : ∀ s : (ZMod 19)ˣ,
      s ∈ MulAction.stabilizer (ZMod 19)ˣ ((Finset.univ.image x : Finset (ZMod 19)ˣ) :
        Set (ZMod 19)ˣ) ↔ (s : ZMod 19) = 1 ∨ (s : ZMod 19) = 7 ∨ (s : ZMod 19) = 11 := by
    intro s
    rw [mem_stabilizer_image_iff hx_inj]
    have hval : (∀ i : Fin 3, ∃ j : Fin 3, s * x i = x j) ↔
        ∀ i : Fin 3, ∃ j : Fin 3, (s : ZMod 19) * (![1, 7, -8] i) = ![1, 7, -8] j := by
      refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
      exact ⟨fun h ↦ by simpa [x, Units.val_mul] using congr_arg Units.val h,
        fun h ↦ Units.ext (by simpa [x, Units.val_mul] using h)⟩
    exact hval.trans (ex19_stabX (s : ZMod 19))
  have hT : ∀ t : (ZMod 19)ˣ,
      t ∈ MulAction.stabilizer (ZMod 19)ˣ ((Finset.univ.image y : Finset (ZMod 19)ˣ) :
        Set (ZMod 19)ˣ) ↔ (t : ZMod 19) = 1 := by
    intro t
    rw [mem_stabilizer_image_iff hy_inj]
    have hval : (∀ i : Fin 3, ∃ j : Fin 3, t * y i = y j) ↔
        ∀ i : Fin 3, ∃ j : Fin 3, (t : ZMod 19) * (![1, 3, -4] i) = ![1, 3, -4] j := by
      refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
      exact ⟨fun h ↦ by simpa [y, Units.val_mul] using congr_arg Units.val h,
        fun h ↦ Units.ext (by simpa [y, Units.val_mul] using h)⟩
    exact hval.trans (ex19_stabY (t : ZMod 19))
  refine ⟨hRO, fun u ↦ ?_⟩
  change u ∈ (multiplierSubgroup example19Matrix : Set (ZMod 19)ˣ) ↔ _
  rw [hmult]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    have ht1 : t = 1 := Units.ext ((hT t).mp ht)
    dsimp only
    rw [ht1, mul_one]
    exact (hS s).mp hs
  · intro hu
    exact ⟨u, (hS u).mpr hu, 1, (hT 1).mpr rfl, mul_one u⟩

end Example19

/-! ### Example 1.3 (, `main.tex:139-147, 182`) -/

section Example25

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The primitive polynomial $x^2 + x + 2 \in \mathbb{F}_5[x]$ from **Example 1.3**
(`main.tex:140`). -/
noncomputable def example25Poly : Polynomial (ZMod 5) :=
  X ^ 2 + X + C 2

/-- `example25Poly` is monic. -/
lemma example25Poly_monic : example25Poly.Monic := by
  rw [example25Poly]
  have h1 : (X + C (2 : ZMod 5)).degree < (X ^ 2 : Polynomial (ZMod 5)).degree := by
    compute_degree!
  rw [add_assoc]
  exact (monic_X_pow 2).add_of_left h1

/-- `example25Poly` has `natDegree = 2`. -/
lemma example25Poly_natDegree : example25Poly.natDegree = 2 := by
  rw [example25Poly]
  compute_degree!

/-- `example25Poly` is irreducible over $\mathbb{F}_5$ (`main.tex:140`). -/
theorem example25Poly_irreducible : Irreducible example25Poly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [example25Poly_natDegree]
    decide
  · intro a
    rw [Polynomial.IsRoot.def, example25Poly]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    revert a
    decide

/-- The $3 \times 4$ matrix over $\mathbb{F}_{25}$ from **Example 1.3** (,
`main.tex:139-147`) parameterized by a root `g` of $x^2 + x + 2 = 0$. -/
def example25Matrix {Fq : Type*} [Ring Fq] (g : Fq) : Matrix (Fin 3) (Fin 4) Fq :=
  ![![1, g, g + 4, 3 * g],
    ![3 * g + 1, 3 * g + 4, 3, 4 * g + 2],
    ![2 * g + 3, g + 1, 4 * g + 3, 3 * g + 3]]

/-- Entry unfolding for `example25Matrix`. -/
lemma example25Matrix_def {Fq : Type*} [Ring Fq] (g : Fq) :
    example25Matrix g =
      ![![1, g, g + 4, 3 * g],
        ![3 * g + 1, 3 * g + 4, 3, 4 * g + 2],
        ![2 * g + 3, g + 1, 4 * g + 3, 3 * g + 3]] := by
  rfl

/-- Coordinate multiplication on `ZMod 5 × ZMod 5` for $\mathbb{F}_5[g]/(g^2 + g + 2)$. -/
private def f25Mul (p q : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (p.1 * q.1 - 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

private def f25Xp : Fin 3 → ZMod 5 × ZMod 5 := ![(1, 0), (1, 3), (3, 2)]
private def f25Yp : Fin 4 → ZMod 5 × ZMod 5 := ![(1, 0), (0, 1), (4, 1), (0, 3)]

private def f25Mat : Matrix (Fin 3) (Fin 4) (ZMod 5 × ZMod 5) :=
  ![![(1, 0), (0, 1), (4, 1), (0, 3)],
    ![(1, 3), (4, 3), (3, 0), (2, 4)],
    ![(3, 2), (1, 1), (3, 4), (3, 3)]]

private lemma f25_mat_outer :
    ∀ (i : Fin 3) (j : Fin 4), f25Mat i j = f25Mul (f25Xp i) (f25Yp j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma f25_g_pows :
    Nat.iterate (f25Mul (0, 1)) 12 (1, 0) ≠ (1, 0) ∧
      Nat.iterate (f25Mul (0, 1)) 8 (1, 0) ≠ (1, 0) := by
  decide

private lemma f25_halfSet :
    (¬ ∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = (0, 0)) ∧
    (∀ p : ZMod 5 × ZMod 5,
      (∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = p) →
      ¬ ∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = -p) ∧
    (∀ p : ZMod 5 × ZMod 5, p ≠ (0, 0) →
      (∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = p) ∨
      (∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = -p)) := by
  decide

private lemma f25_stabX (p : ZMod 5 × ZMod 5) :
    (∀ i : Fin 3, ∃ j : Fin 3, f25Mul p (f25Xp i) = f25Xp j) ↔
      p = (1, 0) ∨ p = (1, 3) ∨ p = (3, 2) := by
  revert p; decide

private lemma f25_stabY (p : ZMod 5 × ZMod 5) :
    (∀ i : Fin 4, ∃ j : Fin 4, f25Mul p (f25Yp i) = f25Yp j) ↔ p = (1, 0) := by
  revert p; decide

/-- **Example 1.3** (, `main.tex:139-147, 182`): for any finite field `Fq` of order
`25` and any root `g : Fq` of $g^2 + g + 2 = 0$:
1. `g` is a primitive element of $\mathbb{F}_{25}^*$;
2. `example25Matrix g` is a rank-one $H(3,4)$ over `Fq`;
3. its multiplier group is $\{1, 3g + 1, 2g + 3\}$. -/
theorem example_1_3_over_field {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq = 25) {g : Fq} (hg : g ^ 2 + g + 2 = 0) :
    (∃ hg0 : g ≠ 0, Subgroup.zpowers (Units.mk0 g hg0) = ⊤) ∧
      IsRankOneHeffterArray (example25Matrix g) ∧
      ∀ u : Fqˣ, u ∈ multiplierSubgroup (example25Matrix g) ↔
        (u : Fq) = 1 ∨ (u : Fq) = 3 * g + 1 ∨ (u : Fq) = 2 * g + 3 := by
  have hchar : ringChar Fq = 5 := by
    have h25 : ((25 : ℕ) : Fq) = 0 := by
      have hcard0 : (Fintype.card Fq : Fq) = 0 := by
        rw [← nsmul_one]
        exact card_nsmul_eq_zero
      rwa [hq] at hcard0
    have hdvd25 : ringChar Fq ∣ 5 ^ 2 := (ringChar.spec Fq 25).mp h25
    have hne0 : ringChar Fq ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd25
      omega
    have hp : (ringChar Fq).Prime :=
      (CharP.char_is_prime_or_zero Fq (ringChar Fq)).resolve_right hne0
    have hdvd5 : ringChar Fq ∣ 5 := hp.dvd_of_dvd_pow hdvd25
    exact ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd5).resolve_left hp.ne_one
  have : CharP Fq 5 := hchar ▸ ringChar.charP Fq
  let cast5 : ZMod 5 →+* Fq := ZMod.castHom (dvd_refl 5) Fq
  have hcast5_inj : Function.Injective cast5 := RingHom.injective cast5
  let φ : ZMod 5 × ZMod 5 → Fq := fun p ↦ cast5 p.1 + cast5 p.2 * g
  have hφ_zero : φ (0, 0) = 0 := by simp [φ]
  have hφ_neg : ∀ p, φ (-p) = -φ p := by
    intro p
    simp only [φ, Prod.fst_neg, Prod.snd_neg, map_neg, neg_mul]
    ring
  have hφ_mul : ∀ p q, φ (f25Mul p q) = φ p * φ q := by
    intro p q
    have hg2 : g ^ 2 + g + 2 = 0 := hg
    simp only [φ, f25Mul, map_sub, map_add, map_mul, map_ofNat]
    linear_combination -(cast5 p.2 * cast5 q.2) * hg2
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hdiff : cast5 (p.1 - q.1) + cast5 (p.2 - q.2) * g = 0 := by
      simp only [map_sub, sub_mul]
      linear_combination hpq
    by_cases h2 : p.2 - q.2 = 0
    · have hp2 : p.2 = q.2 := sub_eq_zero.mp h2
      rw [h2, map_zero, zero_mul, add_zero] at hdiff
      have h1 : p.1 - q.1 = 0 := hcast5_inj (hdiff.trans (map_zero cast5).symm)
      exact Prod.ext (sub_eq_zero.mp h1) hp2
    · exfalso
      let a : ZMod 5 := -(p.1 - q.1) * (p.2 - q.2)⁻¹
      have hg_eq : g = cast5 a := by
        have hne : cast5 (p.2 - q.2) ≠ 0 := fun h ↦
          h2 (hcast5_inj (h.trans (map_zero cast5).symm))
        apply mul_left_cancel₀ hne
        simp only [a, map_mul, map_neg, map_inv₀]
        have hmul_inv : cast5 (p.2 - q.2) * (cast5 (p.2 - q.2))⁻¹ = 1 := mul_inv_cancel₀ hne
        linear_combination hdiff + cast5 (p.1 - q.1) * hmul_inv
      have hroot : cast5 (a ^ 2 + a + 2) = 0 := by
        simpa [hg_eq, map_add, map_pow, map_ofNat] using hg
      have ha0 : a ^ 2 + a + 2 = 0 := hcast5_inj (hroot.trans (map_zero cast5).symm)
      exact (by decide : ∀ t : ZMod 5, t ^ 2 + t + 2 ≠ 0) a ha0
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [hq]; decide⟩
  let e : (ZMod 5 × ZMod 5) ≃ Fq := Equiv.ofBijective φ hφ_bij
  have he_apply : ∀ p, e p = cast5 p.1 + cast5 p.2 * g := fun _ ↦ rfl
  have hg0 : g ≠ 0 := by
    intro h0
    have : e (0, 1) = e (0, 0) := by simp [he_apply, h0]
    exact absurd (e.injective this) (by decide)
  have hprim : Subgroup.zpowers (Units.mk0 g hg0) = ⊤ := by
    have hpow : ∀ k : ℕ,
        ((Units.mk0 g hg0 ^ k : Fqˣ) : Fq) = e (Nat.iterate (f25Mul (0, 1)) k (1, 0)) := by
      intro k
      induction k with
      | zero => simp [he_apply]
      | succ k ih =>
        rw [pow_succ', Units.val_mul, ih, Function.iterate_succ_apply']
        have hg_eq : (Units.mk0 g hg0 : Fq) = e (0, 1) := by simp [he_apply]
        rw [hg_eq]
        exact (hφ_mul (0, 1) _).symm
    have hcard24 : Nat.card Fqˣ = 24 := by rw [natCard_units_eq, hq]
    apply zpowers_eq_top_of_prime_div_pow_ne_one hcard24 (Units.mk0 g hg0)
    intro p hp hp24 h1
    have hp_cases : p = 2 ∨ p = 3 := by
      have h24 : 24 = 2 ^ 3 * 3 := by norm_num
      rw [h24] at hp24
      rcases hp.dvd_mul.mp hp24 with h2 | h3
      · exact Or.inl (((by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p
          (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
      · exact Or.inr (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left
          hp.ne_one)
    rcases hp_cases with rfl | rfl
    · have hval : e (Nat.iterate (f25Mul (0, 1)) 12 (1, 0)) = e (1, 0) := by
        rw [← hpow 12, h1]; simp [he_apply]
      exact f25_g_pows.1 (e.injective hval)
    · have hval : e (Nat.iterate (f25Mul (0, 1)) 8 (1, 0)) = e (1, 0) := by
        rw [← hpow 8, h1]; simp [he_apply]
      exact f25_g_pows.2 (e.injective hval)
  have hx_ne : ∀ i : Fin 3, e (f25Xp i) ≠ 0 := fun i h0 ↦
    (by decide : ∀ t : Fin 3, f25Xp t ≠ (0, 0)) i (e.injective (h0.trans hφ_zero.symm))
  have hy_ne : ∀ j : Fin 4, e (f25Yp j) ≠ 0 := fun j h0 ↦
    (by decide : ∀ t : Fin 4, f25Yp t ≠ (0, 0)) j (e.injective (h0.trans hφ_zero.symm))
  let x : Fin 3 → Fqˣ := fun i ↦ Units.mk0 (e (f25Xp i)) (hx_ne i)
  let y : Fin 4 → Fqˣ := fun j ↦ Units.mk0 (e (f25Yp j)) (hy_ne j)
  have hx_inj : Function.Injective x := fun i₁ i₂ h ↦
    (by decide : ∀ a b : Fin 3, f25Xp a = f25Xp b → a = b) i₁ i₂
      (e.injective (congr_arg Units.val h))
  have hy_inj : Function.Injective y := fun j₁ j₂ h ↦
    (by decide : ∀ a b : Fin 4, f25Yp a = f25Yp b → a = b) j₁ j₂
      (e.injective (congr_arg Units.val h))
  have hA : ∀ i j, example25Matrix g i j = (x i : Fq) * (y j : Fq) := by
    intro i j
    have hmul : (x i : Fq) * (y j : Fq) = e (f25Mul (f25Xp i) (f25Yp j)) :=
      (hφ_mul (f25Xp i) (f25Yp j)).symm
    rw [hmul, ← f25_mat_outer i j]
    fin_cases i <;> fin_cases j <;>
      simp [example25Matrix_def, f25Mat, he_apply, map_ofNat] <;> ring
  have hX_sum : ∑ i : Fin 3, (x i : Fq) = 0 := by
    simp only [Fin.sum_univ_three, x, Units.val_mk0, he_apply, f25Xp]
    calc
      (cast5 1 + cast5 0 * g) + (cast5 1 + cast5 3 * g) + (cast5 3 + cast5 2 * g)
          = cast5 (1 + 1 + 3) + cast5 (0 + 3 + 2) * g := by simp only [map_add]; ring
      _ = 0 := by
        have h1 : (1 + 1 + 3 : ZMod 5) = 0 := by decide
        have h2 : (0 + 3 + 2 : ZMod 5) = 0 := by decide
        rw [h1, h2, map_zero, zero_mul, add_zero]
  have hY_sum : ∑ j : Fin 4, (y j : Fq) = 0 := by
    simp only [Fin.sum_univ_four, y, Units.val_mk0, he_apply, f25Yp]
    calc
      (cast5 1 + cast5 0 * g) + (cast5 0 + cast5 1 * g) +
          (cast5 4 + cast5 1 * g) + (cast5 0 + cast5 3 * g)
          = cast5 (1 + 0 + 4 + 0) + cast5 (0 + 1 + 1 + 3) * g := by simp only [map_add]; ring
      _ = 0 := by
        have h1 : (1 + 0 + 4 + 0 : ZMod 5) = 0 := by decide
        have h2 : (0 + 1 + 1 + 3 : ZMod 5) = 0 := by decide
        rw [h1, h2, map_zero, zero_mul, add_zero]
  have hmem_iff : ∀ p : ZMod 5 × ZMod 5,
      e p ∈ matrixEntries (example25Matrix g) ↔
        ∃ (i : Fin 3) (j : Fin 4), f25Mul (f25Xp i) (f25Yp j) = p := by
    intro p
    rw [mem_matrixEntries_iff]
    constructor
    · rintro ⟨i, j, hij⟩
      refine ⟨i, j, e.injective ?_⟩
      have : e (f25Mul (f25Xp i) (f25Yp j)) = (x i : Fq) * (y j : Fq) :=
        hφ_mul (f25Xp i) (f25Yp j)
      rw [this, ← hA i j, hij]
    · rintro ⟨i, j, rfl⟩
      exact ⟨i, j, (hA i j).trans (hφ_mul (f25Xp i) (f25Yp j)).symm⟩
  have hV_half : BlockDesign.IsGroupHalfSet (matrixEntries (example25Matrix g)) := by
    rw [BlockDesign.isGroupHalfSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hφ_zero]
      change ¬ e (0, 0) ∈ matrixEntries (example25Matrix g)
      rw [hmem_iff]
      exact f25_halfSet.1
    · intro z hz
      obtain ⟨p, rfl⟩ := e.surjective z
      rw [hmem_iff] at hz
      have hneg_eq : -e p = e (-p) := (hφ_neg p).symm
      rw [hneg_eq, hmem_iff]
      exact f25_halfSet.2.1 p hz
    · intro z hz
      obtain ⟨p, rfl⟩ := e.surjective z
      have hp0 : p ≠ (0, 0) := fun h ↦ hz (by rw [h]; exact hφ_zero)
      have hneg_eq : -e p = e (-p) := (hφ_neg p).symm
      rw [hneg_eq, hmem_iff, hmem_iff]
      exact f25_halfSet.2.2 p hp0
  have ⟨hRO, hfac⟩ := rankOneHeffterArray_of_outer_enum hq hx_inj hy_inj hA hX_sum hY_sum hV_half
  have hmult := (proposition_4_1_multipliers hRO hfac).2.1
  have hS : ∀ s : Fqˣ,
      s ∈ MulAction.stabilizer Fqˣ ((Finset.univ.image x : Finset Fqˣ) : Set Fqˣ) ↔
        (s : Fq) = 1 ∨ (s : Fq) = 3 * g + 1 ∨ (s : Fq) = 2 * g + 3 := by
    intro s
    obtain ⟨p, hp⟩ := e.surjective (s : Fq)
    rw [mem_stabilizer_image_iff hx_inj]
    have hval : (∀ i : Fin 3, ∃ j : Fin 3, s * x i = x j) ↔
        ∀ i : Fin 3, ∃ j : Fin 3, f25Mul p (f25Xp i) = f25Xp j := by
      refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
      constructor
      · intro hij
        apply e.injective
        calc
          e (f25Mul p (f25Xp i)) = e p * e (f25Xp i) := hφ_mul p (f25Xp i)
          _ = ((s * x i : Fqˣ) : Fq) := by rw [hp, Units.val_mul]; rfl
          _ = e (f25Xp j) := by rw [hij]; rfl
      · intro hij
        apply Units.ext
        calc
          ((s * x i : Fqˣ) : Fq) = e p * e (f25Xp i) := by rw [Units.val_mul, hp]; rfl
          _ = e (f25Mul p (f25Xp i)) := (hφ_mul p (f25Xp i)).symm
          _ = e (f25Xp j) := congr_arg e hij
    rw [hval, f25_stabX, ← hp]
    have h1 : e (1, 0) = (1 : Fq) := by simp [he_apply]
    have h2 : e (1, 3) = 3 * g + 1 := by simp [he_apply, map_ofNat]; ring
    have h3 : e (3, 2) = 2 * g + 3 := by simp [he_apply, map_ofNat]; ring
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (h | h | h)
      · exact Or.inl (e.injective (h.trans h1.symm))
      · exact Or.inr (Or.inl (e.injective (h.trans h2.symm)))
      · exact Or.inr (Or.inr (e.injective (h.trans h3.symm)))
  have hT : ∀ t : Fqˣ,
      t ∈ MulAction.stabilizer Fqˣ ((Finset.univ.image y : Finset Fqˣ) : Set Fqˣ) ↔
        (t : Fq) = 1 := by
    intro t
    obtain ⟨p, hp⟩ := e.surjective (t : Fq)
    rw [mem_stabilizer_image_iff hy_inj]
    have hval : (∀ i : Fin 4, ∃ j : Fin 4, t * y i = y j) ↔
        ∀ i : Fin 4, ∃ j : Fin 4, f25Mul p (f25Yp i) = f25Yp j := by
      refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
      constructor
      · intro hij
        apply e.injective
        calc
          e (f25Mul p (f25Yp i)) = e p * e (f25Yp i) := hφ_mul p (f25Yp i)
          _ = ((t * y i : Fqˣ) : Fq) := by rw [hp, Units.val_mul]; rfl
          _ = e (f25Yp j) := by rw [hij]; rfl
      · intro hij
        apply Units.ext
        calc
          ((t * y i : Fqˣ) : Fq) = e p * e (f25Yp i) := by rw [Units.val_mul, hp]; rfl
          _ = e (f25Mul p (f25Yp i)) := (hφ_mul p (f25Yp i)).symm
          _ = e (f25Yp j) := congr_arg e hij
    rw [hval, f25_stabY, ← hp]
    have h1 : e (1, 0) = (1 : Fq) := by simp [he_apply]
    exact ⟨fun h ↦ h ▸ h1, fun h ↦ e.injective (h.trans h1.symm)⟩
  refine ⟨⟨hg0, hprim⟩, hRO, fun u ↦ ?_⟩
  change u ∈ (multiplierSubgroup (example25Matrix g) : Set Fqˣ) ↔ _
  rw [hmult]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    have ht1 : t = 1 := Units.ext ((hT t).mp ht)
    dsimp only
    rw [ht1, mul_one]
    exact (hS s).mp hs
  · intro hu
    exact ⟨u, (hS u).mpr hu, 1, (hT 1).mpr rfl, mul_one u⟩

/-- Concrete instantiation of **Example 1.3** (, `main.tex:139-147`) on the canonical
quotient field $\mathbb{F}_{25} = \mathbb{F}_5[x]/(x^2 + x + 2)$ (`AdjoinRoot example25Poly`). -/
theorem example_1_3_adjoinRoot :
    ∃ (hF : Field (AdjoinRoot example25Poly)) (hft : Fintype (AdjoinRoot example25Poly))
      (hdec : DecidableEq (AdjoinRoot example25Poly)),
      @Fintype.card (AdjoinRoot example25Poly) hft = 25 ∧
      @IsRankOneHeffterArray 3 4 (AdjoinRoot example25Poly) hF hft hdec
        (example25Matrix (AdjoinRoot.root example25Poly)) := by
  classical
  have : Fact (Irreducible example25Poly) := ⟨example25Poly_irreducible⟩
  let pb := AdjoinRoot.powerBasis (example25Poly_monic.ne_zero)
  have hfin : Module.Finite (ZMod 5) (AdjoinRoot example25Poly) :=
    Module.Finite.of_basis pb.basis
  have hcard_nat : Nat.card (AdjoinRoot example25Poly) = 25 := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := AdjoinRoot example25Poly)
    have hfr : Module.finrank (ZMod 5) (AdjoinRoot example25Poly) = 2 := by
      rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
      exact example25Poly_natDegree
    rw [hcard, hfr, Nat.card_zmod]
    norm_num
  have hfinite : Finite (AdjoinRoot example25Poly) :=
    (Nat.card_pos_iff.mp (by omega)).2
  let _ : Fintype (AdjoinRoot example25Poly) := Fintype.ofFinite (AdjoinRoot example25Poly)
  have hcard : Fintype.card (AdjoinRoot example25Poly) = 25 := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hroot : (AdjoinRoot.root example25Poly) ^ 2 + AdjoinRoot.root example25Poly + 2 = 0 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of example25Poly) (AdjoinRoot.root example25Poly)
        (X ^ 2 + X + C (2 : ZMod 5)) = 0 := AdjoinRoot.eval₂_root example25Poly
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_ofNat] using h0
  refine ⟨inferInstance, inferInstance, inferInstance, hcard, ?_⟩
  exact (example_1_3_over_field hcard hroot).2.1

end Example25

/-! ### Remark (`main.tex:316-317`) and Example 3.3 (`main.tex:322-333`) -/

section Example31

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Remark after Corollary 3.2 (`main.tex:316-317`): $7^3 = 2 \cdot 9 \cdot 19 + 1$, giving an
elementary abelian non-prime globally simple perfect rank-one $H(9, 19)$ over $\mathbb{F}_{7^3}$. -/
theorem remark_3_2_H9_19_over_F343 :
    IsAdmissiblePair 9 19 ∧ Odd 9 ∧ Odd 19 ∧ Nat.Coprime 9 19 ∧
      ∃ (hft : Fintype (GaloisField 7 3)) (hdec : DecidableEq (GaloisField 7 3))
        (A : Matrix (Fin 9) (Fin 19) (GaloisField 7 3)),
        @IsPerfectRankOneHeffterArray 9 19 (GaloisField 7 3) inferInstance hft hdec A ∧
          IsGloballySimple A := by
  classical
  have hpp : IsPrimePow (2 * 9 * 19 + 1) := by
    have heq : 2 * 9 * 19 + 1 = 7 ^ 3 := by decide
    rw [heq]
    exact (by norm_num : Nat.Prime 7).isPrimePow.pow (by decide)
  have hadm : IsAdmissiblePair 9 19 := isAdmissiblePair_iff.mpr ⟨by decide, by decide, hpp⟩
  have hncard : Nat.card (GaloisField 7 3) = 7 ^ 3 := GaloisField.card 7 3 (by decide)
  have hfin : Finite (GaloisField 7 3) := (Nat.card_pos_iff.mp (by omega)).2
  let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite (GaloisField 7 3)
  have hcard : Fintype.card (GaloisField 7 3) = 2 * 9 * 19 + 1 := by
    rw [← Nat.card_eq_fintype_card, hncard]; decide
  rcases theorem_5_2_globallySimple_of_field (Fq := GaloisField 7 3) hadm (by decide) (by decide)
    (by decide) hcard with ⟨A, hperf, hgs⟩
  exact ⟨hadm, by decide, by decide, by decide, inferInstance, inferInstance, A, hperf, hgs⟩

local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- The $3 \times 5$ matrix over $\mathbb{F}_{31}$ from **Example 3.3** (`main.tex:322-333`). -/
def example31Matrix : Matrix (Fin 3) (Fin 5) (ZMod 31) :=
  ![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]]

/-- Entry unfolding for `example31Matrix`. -/
lemma example31Matrix_def :
    example31Matrix = ![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]] := by
  rfl

private lemma ex31_shift :
    ∀ (i : Fin 3) (j : Fin 5),
      (9 : ZMod 31) *
        (![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]] :
          Matrix (Fin 3) (Fin 5) (ZMod 31)) i j =
        (![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]] :
          Matrix (Fin 3) (Fin 5) (ZMod 31)) (i + 1) (j + 3) := by
  decide

private lemma ex31_pow_match :
    ∀ (i : Fin 3) (j : Fin 5),
      (![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]] :
        Matrix (Fin 3) (Fin 5) (ZMod 31)) i j =
        (21 : ZMod 31) ^ (2 * 5 * i.1 + 2 * 3 * j.1) := by
  decide

/-- **Example 3.3** (`main.tex:322-333`): `example31Matrix` is a globally simple perfect rank-one
$H(3,5)$ over $\mathbb{F}_{31}$ whose multiplier group is $C^2$ (the nonzero squares of
$\mathbb{F}_{31}$), and multiplying by the square generator `9` cyclically shifts rows by `+1`
(mod `3`) and columns by `+3` (mod `5`). -/
theorem example_3_3_H3_5_over_F31 :
    IsPerfectRankOneHeffterArray example31Matrix ∧
      IsGloballySimple example31Matrix ∧
      multiplierSubgroup example31Matrix = cyclotomicSubgroup (ZMod 31) 2 ∧
      ∀ (i : Fin 3) (j : Fin 5),
        (9 : ZMod 31) * example31Matrix i j = example31Matrix (i + 1) (j + 3) := by
  have hshift : ∀ (i : Fin 3) (j : Fin 5),
      (9 : ZMod 31) * example31Matrix i j = example31Matrix (i + 1) (j + 3) := fun i j ↦ by
    rw [example31Matrix_def]
    exact ex31_shift i j
  let r : (ZMod 31)ˣ := Units.mk0 (21 : ZMod 31) (by decide)
  have hr_prim : Subgroup.zpowers r = ⊤ := by
    have hcard30 : Nat.card (ZMod 31)ˣ = 30 := by rw [natCard_units_eq, ZMod.card]
    apply zpowers_eq_top_of_prime_div_pow_ne_one hcard30 r
    intro p hp hp30 h1
    have hval : (21 : ZMod 31) ^ (30 / p) = 1 := by
      simpa [r, Units.val_pow_eq_pow_val] using congr_arg Units.val h1
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h30 : 30 = 2 * 3 * 5 := by norm_num
      rw [h30] at hp30
      rcases hp.dvd_mul.mp hp30 with h23 | h5
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl (((by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p h2).resolve_left
            hp.ne_one)
        · exact Or.inr (Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd p
            h3).resolve_left hp.ne_one))
      · exact Or.inr (Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p
          h5).resolve_left hp.ne_one))
    rcases hp_cases with rfl | rfl | rfl
    · exact absurd hval (by decide)
    · exact absurd hval (by decide)
    · exact absurd hval (by decide)
  have hmat : example31Matrix = perfectHeffterMatrix r 3 5 := by
    ext i j
    rw [example31Matrix_def, perfectHeffterMatrix_apply, Units.val_pow_eq_pow_val]
    exact ex31_pow_match i j
  have hadm : IsAdmissiblePair 3 5 :=
    isAdmissiblePair_iff.mpr ⟨by decide, by decide, (by norm_num : Nat.Prime 31).isPrimePow⟩
  have hperf : IsPerfectRankOneHeffterArray example31Matrix := by
    rw [hmat]
    exact perfectHeffterMatrix_isPerfect hadm (by decide) (by decide) (by decide)
      (by rw [ZMod.card]) hr_prim
  have hgs : IsGloballySimple example31Matrix := by
    rw [hmat]
    exact perfectHeffterMatrix_isGloballySimple hadm (by decide) (by decide) (by decide)
      (by rw [ZMod.card]) hr_prim
  have hmult : multiplierSubgroup example31Matrix = cyclotomicSubgroup (ZMod 31) 2 :=
    (isPerfectRankOneHeffterArray_iff_eq_squares.mp hperf).2
  exact ⟨hperf, hgs, hmult, hshift⟩

end Example31

/-! ### Example 6.2 (`main.tex:525-544`) -/

section Example181

local instance instFactPrime181 : Fact (Nat.Prime 181) := ⟨by norm_num⟩

/-- First factor enumeration `(1, 48, 132, 2, 96, 83)` in $\mathbb{F}_{181}$ (`main.tex:531`). -/
def example181RowFactor : Fin 6 → ZMod 181 :=
  ![1, 48, 132, 2, 96, 83]

/-- Second factor enumeration `(1, 59, 42, ..., 169)` in $\mathbb{F}_{181}$ (`main.tex:532`). -/
def example181ColFactor : Fin 15 → ZMod 181 :=
  ![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169]

/-- The explicit $6 \times 15$ matrix over $\mathbb{F}_{181}$ from **Example 6.2**
(`main.tex:536-543`). -/
def example181Matrix : Matrix (Fin 6) (Fin 15) (ZMod 181) :=
  ![![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169],
    ![48, 117, 25, 27, 145, 11, 106, 100, 108, 37, 44, 62, 38, 70, 148],
    ![132, 5, 114, 29, 82, 166, 20, 94, 116, 147, 121, 80, 14, 102, 45],
    ![2, 118, 84, 69, 89, 8, 110, 155, 95, 175, 32, 78, 77, 18, 157],
    ![96, 53, 50, 54, 109, 22, 31, 19, 35, 74, 88, 124, 76, 140, 115],
    ![83, 10, 47, 58, 164, 151, 40, 7, 51, 113, 61, 160, 28, 23, 90]]

/-- Entry formula matching the explicit $6 \times 15$ table of **Example 6.2** to the outer
product `example181RowFactor i * example181ColFactor j` (`main.tex:531-543`). -/
theorem example181Matrix_eq_outer (i : Fin 6) (j : Fin 15) :
    example181Matrix i j = example181RowFactor i * example181ColFactor j := by
  simp only [example181Matrix, example181RowFactor, example181ColFactor]
  revert i j
  decide

/-- The element `2 : (ZMod 181)ˣ` is a primitive element of $\mathbb{F}_{181}^*$
(`main.tex:527`). -/
theorem zmod181_two_primitive :
    Subgroup.zpowers (Units.mk0 (2 : ZMod 181) (by decide)) = ⊤ := by
  let r : (ZMod 181)ˣ := Units.mk0 (2 : ZMod 181) (by decide)
  have hcard180 : Nat.card (ZMod 181)ˣ = 180 := by rw [natCard_units_eq, ZMod.card]
  apply zpowers_eq_top_of_prime_div_pow_ne_one hcard180 r
  intro p hp hp180 h1
  have hval : (2 : ZMod 181) ^ (180 / p) = 1 := by
    simpa [r, Units.val_pow_eq_pow_val] using congr_arg Units.val h1
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
    have h180 : 180 = 2 ^ 2 * 3 ^ 2 * 5 := by norm_num
    rw [h180] at hp180
    rcases hp.dvd_mul.mp hp180 with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · exact Or.inl (((by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p
          (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
      · exact Or.inr (Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd p
          (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one))
    · exact Or.inr (Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p
        h5).resolve_left hp.ne_one))
  rcases hp_cases with rfl | rfl | rfl
  · exact absurd hval (by decide)
  · exact absurd hval (by decide)
  · exact absurd hval (by decide)

private lemma ex181_row_ne : ∀ i : Fin 6, (![1, 48, 132, 2, 96, 83] : Fin 6 → ZMod 181) i ≠ 0 := by
  decide

private lemma ex181_col_ne :
    ∀ j : Fin 15,
      (![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] :
        Fin 15 → ZMod 181) j ≠ 0 := by
  decide

private lemma ex181_row_inj :
    Function.Injective (![1, 48, 132, 2, 96, 83] : Fin 6 → ZMod 181) := by
  intro a b h
  exact (by decide : ∀ x y : Fin 6,
    (![1, 48, 132, 2, 96, 83] : Fin 6 → ZMod 181) x = ![1, 48, 132, 2, 96, 83] y → x = y) a b h

private lemma ex181_col_inj :
    Function.Injective
      (![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] : Fin 15 → ZMod 181) := by
  intro a b h
  exact (by decide : ∀ x y : Fin 15,
    (![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] : Fin 15 → ZMod 181) x =
      ![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] y → x = y) a b h

private lemma ex181_row_in_agreeableX :
    ∀ i : Fin 6, ∃ (k : Fin 2) (t : Fin 3),
      (2 : ZMod 181) ^ k.1 * ((2 : ZMod 181) ^ t.1) ^ 60 =
        (![1, 48, 132, 2, 96, 83] : Fin 6 → ZMod 181) i := by
  decide

private lemma ex181_col_in_agreeableY :
    ∀ j : Fin 15, ∃ (k : Fin 3) (t : Fin 5),
      (2 : ZMod 181) ^ (k.1 * 2) * ((2 : ZMod 181) ^ t.1) ^ 36 =
        (![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] :
          Fin 15 → ZMod 181) j := by
  decide

private lemma ex181_row_sum :
    ∑ i : Fin 6, (![1, 48, 132, 2, 96, 83] : Fin 6 → ZMod 181) i = 0 := by
  decide

private lemma ex181_col_sum :
    ∑ j : Fin 15,
      (![1, 59, 42, 125, 135, 4, 55, 168, 138, 178, 16, 39, 129, 9, 169] :
        Fin 15 → ZMod 181) j = 0 := by
  decide

/-- **Example 6.2** (`main.tex:525-544`): `(6, 15)` is agreeable, the factors
`agreeableX r 6 15 3` and `agreeableY r 6 15 3 5` (for $r = 2$, $m_1 = 3$, $n_1 = 5$) coincide
with $\{1, 48, 132, 2, 96, 83\}$ and $\{1, 59, 42, \dots, 169\}$, and `example181Matrix` is a
rank-one $H(6, 15)$ over $\mathbb{F}_{181}$ with those exact factors. -/
theorem example_6_2_isRankOneHeffterArray :
    let r : (ZMod 181)ˣ := Units.mk0 (2 : ZMod 181) (by decide)
    IsAgreeablePair 6 15 ∧
      unitsToField (agreeableX r 6 15 3) = Finset.univ.image example181RowFactor ∧
      unitsToField (agreeableY r 6 15 3 5) = Finset.univ.image example181ColFactor ∧
      IsRankOneHeffterArray example181Matrix ∧
      IsFactorsOf example181Matrix (agreeableX r 6 15 3) (agreeableY r 6 15 3 5) := by
  intro r
  have hadm : IsAdmissiblePair 6 15 :=
    isAdmissiblePair_iff.mpr ⟨by decide, by decide, (by norm_num : Nat.Prime 181).isPrimePow⟩
  have hagr : IsAgreeablePair 6 15 :=
    isAgreeablePair_iff.mpr
      ⟨hadm, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hr := zmod181_two_primitive
  have hcard181 : Fintype.card (ZMod 181) = 2 * 6 * 15 + 1 := by rw [ZMod.card]
  have hcons := agreeable_construction (m := 6) (n := 15) (m₁ := 3) (n₁ := 5) (Fq := ZMod 181)
    hadm hcard181 hr (by decide) (by decide) (by decide) (by decide) (by decide)
    ((dvd_oddPart_iff (by decide)).mpr (by decide))
    ((dvd_oddPart_iff (by decide)).mpr (by decide))
  rcases hcons with ⟨B, hB, hBfac, _⟩
  let x : Fin 6 → (ZMod 181)ˣ := fun i ↦ Units.mk0 (example181RowFactor i) (ex181_row_ne i)
  let y : Fin 15 → (ZMod 181)ˣ := fun j ↦ Units.mk0 (example181ColFactor j) (ex181_col_ne j)
  have hx_inj : Function.Injective x := fun _ _ h ↦ ex181_row_inj (congr_arg Units.val h)
  have hy_inj : Function.Injective y := fun _ _ h ↦ ex181_col_inj (congr_arg Units.val h)
  have hX_sub : Finset.univ.image x ⊆ agreeableX r 6 15 3 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    simp only [agreeableX_def, Finset.mem_biUnion, Finset.mem_range, mem_cyclotomicClassUnits_iff,
      mem_cyclotomicSubgroup_iff]
    rcases ex181_row_in_agreeableX i with ⟨k, t, hkt⟩
    refine ⟨k.1, k.2, (r ^ t.1) ^ 60, ⟨r ^ t.1, rfl⟩, Units.ext ?_⟩
    simpa [r, x, example181RowFactor, Units.val_mul, Units.val_pow_eq_pow_val] using hkt
  have hY_sub : Finset.univ.image y ⊆ agreeableY r 6 15 3 5 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    simp only [agreeableY_def, Finset.mem_biUnion, Finset.mem_range, mem_cyclotomicClassUnits_iff,
      mem_cyclotomicSubgroup_iff]
    rcases ex181_col_in_agreeableY j with ⟨k, t, hkt⟩
    refine ⟨k.1, k.2, (r ^ t.1) ^ 36, ⟨r ^ t.1, rfl⟩, Units.ext ?_⟩
    simpa [r, y, example181ColFactor, Units.val_mul, Units.val_pow_eq_pow_val] using hkt
  have hcardB := IsFactorsOf.card_eq hBfac
  have hX_eq : Finset.univ.image x = agreeableX r 6 15 3 :=
    Finset.eq_of_subset_of_card_le hX_sub (by
      rw [hcardB.1, Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin])
  have hY_eq : Finset.univ.image y = agreeableY r 6 15 3 5 :=
    Finset.eq_of_subset_of_card_le hY_sub (by
      rw [hcardB.2, Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin])
  have hX_field : unitsToField (agreeableX r 6 15 3) = Finset.univ.image example181RowFactor := by
    rw [← hX_eq]
    ext z
    simp only [mem_unitsToField_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨x i, ⟨i, rfl⟩, h⟩⟩
  have hY_field : unitsToField (agreeableY r 6 15 3 5) = Finset.univ.image example181ColFactor := by
    rw [← hY_eq]
    ext z
    simp only [mem_unitsToField_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨y j, ⟨j, rfl⟩, h⟩⟩
  rcases isFactorsOf_iff.mp hBfac with ⟨bx, by_, hBxy⟩
  let ex : Fin 6 ≃ agreeableX r 6 15 3 :=
    Equiv.ofBijective (fun i ↦ ⟨x i, hX_eq ▸ Finset.mem_image_of_mem x (mem_univ i)⟩)
      ⟨fun _ _ h ↦ hx_inj (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        rw [← hX_eq] at hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let ey : Fin 15 ≃ agreeableY r 6 15 3 5 :=
    Equiv.ofBijective (fun j ↦ ⟨y j, hY_eq ▸ Finset.mem_image_of_mem y (mem_univ j)⟩)
      ⟨fun _ _ h ↦ hy_inj (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        rw [← hY_eq] at hu
        rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩⟩
  have hperm : ∀ i j, example181Matrix i j = B (bx.symm (ex i)) (by_.symm (ey j)) := by
    intro i j
    rw [example181Matrix_eq_outer i j, hBxy, bx.apply_symm_apply, by_.apply_symm_apply]
    rfl
  have hent_eq : matrixEntries example181Matrix = matrixEntries B := by
    apply IsRowColPermOrTransposeOf.matrixEntries_eq
    exact isRowColPermOrTransposeOf_iff.mpr
      (Or.inl (isRowColPermOf_iff.mpr ⟨ex.trans bx.symm, ey.trans by_.symm, hperm⟩))
  have hV_half : BlockDesign.IsGroupHalfSet (matrixEntries example181Matrix) := by
    rw [hent_eq]
    exact (isRankOneHeffterArray_iff.mp hB).1.isGroupHalfSet
  have ⟨hRO, hfac'⟩ := rankOneHeffterArray_of_outer_enum hcard181 hx_inj hy_inj
    (fun i j ↦ example181Matrix_eq_outer i j) ex181_row_sum ex181_col_sum hV_half
  rw [hX_eq, hY_eq] at hfac'
  exact ⟨hagr, hX_field, hY_field, hRO, hfac'⟩

end Example181

end Papers.arxiv_2210_16672
