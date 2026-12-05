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

public import Papers.arxiv_2210_16672.Multipliers
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.NormNum.Prime

/-!
# Globally Simple Arrays, Agreeable Pairs, and Optimality

Formalizes Sections 5 and 6 of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`, `main.tex:438-604`):

- Row/column partial sums (`rowPartialSum`, `colPartialSum`) and globally simple Heffter arrays
  (`IsGloballySimple`) over an arbitrary additive group $G$ (`[AddGroup G]`), bridged to
  `Finset.sum` over abelian groups.
- **Proposition 5.1** (, `main.tex:448-459`): A rank-one $H(m,n)$ whose first row and
  first column have pairwise distinct partial sums is globally simple
  (`proposition_5_1_globallySimple`).
- **Theorem 5.2** (`main.tex:463-482`): Every admissible pair $(m,n)$ with $m, n$ odd and coprime
  admits a globally simple (perfect rank-one) $H(m,n)$ over $\mathbb{F}_{2mn+1}$
  (`theorem_5_2_globallySimple_of_field`, `theorem_5_2_globallySimple`).
- Agreeable pairs (`IsAgreeablePair`) and the unified cyclotomic construction
  (`agreeableX`, `agreeableY`, `agreeable_construction`).
- **Theorem 6.1** (, `main.tex:492-523`): Every agreeable pair $(m,n)$ admits
  a rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$ (`theorem_6_1_agreeable_of_field`,
  `theorem_6_1_agreeable`).
- **Definition 6.3** (`main.tex:549-551`): Optimal pairs (`IsOptimalPair`).
- **Theorem 6.4** (, `main.tex:556-598`): Every optimal pair $(m,n)$ admits an
  optimal rank-one $H(m,n)$ (`theorem_6_4_optimality_of_field`, `theorem_6_4_optimality`).
- Counterexample `(3, 45)` and sharp characterization for the remark on agreeable non-optimal pairs
  (`main.tex:600-604`, `main.tex:215`; see `README.md`).
-/

public section

namespace Papers.arxiv_2210_16672

open Finset
open scoped Pointwise

/-! ### Section 5: Globally Simple Rank-One Heffter Arrays -/

section GloballySimple

variable {m n : ℕ} {G : Type*} [AddGroup G]

/-- The `j`-th ordered partial sum $\sigma_{i,j} = \sum_{k=0}^{j} A_{i,k}$ of row `i`
(`main.tex:443`), defined via `List.ofFn` over an arbitrary additive group `G`. -/
def rowPartialSum (A : Matrix (Fin m) (Fin n) G) (i : Fin m) (j : Fin n) : G :=
  (List.ofFn fun k : Fin (j.1 + 1) ↦ A i (Fin.castLE j.2 k)).sum

/-- Definitional unfolding of `rowPartialSum`. -/
lemma rowPartialSum_def (A : Matrix (Fin m) (Fin n) G) (i : Fin m) (j : Fin n) :
    rowPartialSum A i j = (List.ofFn fun k : Fin (j.1 + 1) ↦ A i (Fin.castLE j.2 k)).sum := by
  rfl

/-- The `i`-th ordered partial sum $\tau_{i,j} = \sum_{k=0}^{i} A_{k,j}$ of column `j`
(`main.tex:444`), defined via `List.ofFn` over an arbitrary additive group `G`. -/
def colPartialSum (A : Matrix (Fin m) (Fin n) G) (j : Fin n) (i : Fin m) : G :=
  (List.ofFn fun k : Fin (i.1 + 1) ↦ A (Fin.castLE i.2 k) j).sum

/-- Definitional unfolding of `colPartialSum`. -/
lemma colPartialSum_def (A : Matrix (Fin m) (Fin n) G) (j : Fin n) (i : Fin m) :
    colPartialSum A j i = (List.ofFn fun k : Fin (i.1 + 1) ↦ A (Fin.castLE i.2 k) j).sum := by
  rfl

/-- A matrix `A` over an additive group `G` is *globally simple* (`main.tex:441-444`) if every row
has pairwise distinct partial sums and every column has pairwise distinct partial sums. -/
def IsGloballySimple (A : Matrix (Fin m) (Fin n) G) : Prop :=
  (∀ i : Fin m, Function.Injective (rowPartialSum A i)) ∧
    (∀ j : Fin n, Function.Injective (colPartialSum A j))

/-- Definitional unfolding of `IsGloballySimple`. -/
lemma isGloballySimple_def (A : Matrix (Fin m) (Fin n) G) :
    IsGloballySimple A ↔
      (∀ i : Fin m, Function.Injective (rowPartialSum A i)) ∧
        (∀ j : Fin n, Function.Injective (colPartialSum A j)) :=
  Iff.rfl

/-- Simp characterization of `IsGloballySimple`. -/
@[simp]
lemma isGloballySimple_iff {A : Matrix (Fin m) (Fin n) G} :
    IsGloballySimple A ↔
      (∀ i : Fin m, Function.Injective (rowPartialSum A i)) ∧
        (∀ j : Fin n, Function.Injective (colPartialSum A j)) :=
  Iff.rfl

/-- Over an additive commutative group, `rowPartialSum A i j` equals the `Finset.Iic` sum
$\sum_{k \le j} A_{i,k}$. -/
lemma rowPartialSum_eq_sum {G : Type*} [AddCommGroup G]
    (A : Matrix (Fin m) (Fin n) G) (i : Fin m) (j : Fin n) :
    rowPartialSum A i j = ∑ k ∈ Finset.Iic j, A i k := by
  rw [rowPartialSum_def, List.sum_ofFn]
  refine Finset.sum_bij (fun k _ ↦ Fin.castLE j.2 k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Iic.mpr (by change k.1 ≤ j.1; have := k.2; omega)
  · intro k₁ _ k₂ _ h
    exact Fin.ext (congr_arg (fun x : Fin n ↦ x.1) h)
  · intro k hk
    rw [Finset.mem_Iic] at hk
    exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- Over an additive commutative group, `colPartialSum A j i` equals the `Finset.Iic` sum
$\sum_{k \le i} A_{k,j}$. -/
lemma colPartialSum_eq_sum {G : Type*} [AddCommGroup G]
    (A : Matrix (Fin m) (Fin n) G) (j : Fin n) (i : Fin m) :
    colPartialSum A j i = ∑ k ∈ Finset.Iic i, A k j := by
  rw [colPartialSum_def, List.sum_ofFn]
  refine Finset.sum_bij (fun k _ ↦ Fin.castLE i.2 k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Iic.mpr (by change k.1 ≤ i.1; have := k.2; omega)
  · intro k₁ _ k₂ _ h
    exact Fin.ext (congr_arg (fun x : Fin m ↦ x.1) h)
  · intro k hk
    rw [Finset.mem_Iic] at hk
    exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- **Proposition 5.1** (, `main.tex:448-459`): Let `A` be a rank-one $H(m,n)$ over
$\mathbb{F}_q$ such that the first row and first column have pairwise distinct partial sums. Then
`A` is globally simple. -/
theorem proposition_5_1_globallySimple {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {A : Matrix (Fin m) (Fin n) Fq} (hA : IsRankOneHeffterArray A)
    (hm : 0 < m) (hn : 0 < n)
    (hrow0 : Function.Injective (rowPartialSum A ⟨0, hm⟩))
    (hcol0 : Function.Injective (colPartialSum A ⟨0, hn⟩)) :
    IsGloballySimple A := by
  rcases hA.exists_unit_factors with ⟨x, y, hxy⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun i j₁ j₂ heq ↦ ?_, fun j i₁ i₂ heq ↦ ?_⟩
  · have hscale : ∀ j : Fin n,
        rowPartialSum A i j = ((x i : Fq) * (x i₀ : Fq)⁻¹) * rowPartialSum A i₀ j := by
      intro j
      simp only [rowPartialSum_eq_sum, hxy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hx0 : (x i₀ : Fq) ≠ 0 := (x i₀).ne_zero
      field_simp [hx0]
    rw [hscale j₁, hscale j₂] at heq
    have hc : (x i : Fq) * (x i₀ : Fq)⁻¹ ≠ 0 :=
      mul_ne_zero (x i).ne_zero (inv_ne_zero (x i₀).ne_zero)
    exact hrow0 (mul_left_cancel₀ hc heq)
  · have hscale : ∀ i : Fin m,
        colPartialSum A j i = ((y j : Fq) * (y j₀ : Fq)⁻¹) * colPartialSum A j₀ i := by
      intro i
      simp only [colPartialSum_eq_sum, hxy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hy0 : (y j₀ : Fq) ≠ 0 := (y j₀).ne_zero
      field_simp [hy0]
    rw [hscale i₁, hscale i₂] at heq
    have hc : (y j : Fq) * (y j₀ : Fq)⁻¹ ≠ 0 :=
      mul_ne_zero (y j).ne_zero (inv_ne_zero (y j₀).ne_zero)
    exact hcol0 (mul_left_cancel₀ hc heq)

/-- Helper: for a unit `w : Fqˣ` of order `k`, the geometric partial sums
`j ↦ ∑ t ≤ j, (w : Fq) ^ t.1` on `Fin k` are pairwise distinct (`main.tex:471-479`). -/
private lemma injective_geom_partialSum {Fq : Type*} [Field Fq] {k : ℕ}
    (w : Fqˣ) (hw : orderOf w = k) :
    Function.Injective (fun j : Fin k ↦ ∑ t ∈ Finset.Iic j, (w : Fq) ^ t.1) := by
  have hgeom : ∀ j : Fin k,
      ((w : Fq) - 1) * ∑ t ∈ Finset.Iic j, (w : Fq) ^ t.1 = (w : Fq) ^ (j.1 + 1) - 1 := by
    intro j
    have hsum_eq : ∑ t ∈ Finset.Iic j, (w : Fq) ^ t.1 =
        ∑ s ∈ Finset.range (j.1 + 1), (w : Fq) ^ s := by
      refine Finset.sum_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Iic] at ht
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ht
      · intro t₁ _ t₂ _ h
        exact Fin.ext h
      · intro s hs
        rw [Finset.mem_range] at hs
        exact ⟨⟨s, by omega⟩, Finset.mem_Iic.mpr (by change s ≤ j.1; omega), rfl⟩
      · intro _ _
        rfl
    rw [hsum_eq, mul_comm, geom_sum_mul]
  intro j₁ j₂ heq
  have hmul : ((w : Fq) - 1) * ∑ t ∈ Finset.Iic j₁, (w : Fq) ^ t.1 =
      ((w : Fq) - 1) * ∑ t ∈ Finset.Iic j₂, (w : Fq) ^ t.1 := congr_arg _ heq
  rw [hgeom j₁, hgeom j₂] at hmul
  have hpow : (w : Fq) ^ (j₁.1 + 1) = (w : Fq) ^ (j₂.1 + 1) := sub_left_inj.mp hmul
  have hpow_u : w ^ (j₁.1 + 1) = w ^ (j₂.1 + 1) := by
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hpow
  have hmod := pow_inj_mod.mp hpow_u
  rw [hw] at hmod
  have hlt1 : j₁.1 < k := j₁.2
  have hlt2 : j₂.1 < k := j₂.2
  have heq_nat : j₁.1 = j₂.1 := by
    by_cases h1 : j₁.1 + 1 = k <;> by_cases h2 : j₂.1 + 1 = k
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  exact Fin.ext heq_nat

/-- The perfect rank-one Heffter array `perfectHeffterMatrix r m n` is globally simple
(`main.tex:461, 463-482`). -/
theorem perfectHeffterMatrix_isGloballySimple {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hadm : IsAdmissiblePair m n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hq : Fintype.card Fq = 2 * m * n + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    IsGloballySimple (perfectHeffterMatrix r m n) := by
  classical
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
  have hA := (corollary_3_2_factors hadm hm_odd hn_odd hcop hq hr).1
  have hord_r : orderOf r = 2 * m * n := by
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq]
    omega
  have hord_x : orderOf (r ^ (2 * m)) = n := by
    rw [orderOf_pow, hord_r, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]
  have hord_y : orderOf (r ^ (2 * n)) = m := by
    rw [orderOf_pow, hord_r]
    have hrew : 2 * m * n = m * (2 * n) := by ring
    rw [hrew, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (by omega)]
  apply proposition_5_1_globallySimple hA (by omega) (by omega)
  · have hrow : rowPartialSum (perfectHeffterMatrix r m n) ⟨0, by omega⟩ =
        fun j : Fin n ↦ ∑ t ∈ Finset.Iic j, ((r ^ (2 * m) : Fqˣ) : Fq) ^ t.1 := by
      ext j
      simp only [rowPartialSum_eq_sum, perfectHeffterMatrix_apply, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hrow]
    exact injective_geom_partialSum (r ^ (2 * m)) hord_x
  · have hcol : colPartialSum (perfectHeffterMatrix r m n) ⟨0, by omega⟩ =
        fun i : Fin m ↦ ∑ t ∈ Finset.Iic i, ((r ^ (2 * n) : Fqˣ) : Fq) ^ t.1 := by
      ext i
      simp only [colPartialSum_eq_sum, perfectHeffterMatrix_apply, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hcol]
    exact injective_geom_partialSum (r ^ (2 * n)) hord_y

/-- **Theorem 5.2** (`main.tex:463-482`), fixed-field form: if $(m,n)$ is an admissible pair with
$m, n$ odd and coprime and $|\mathbb{F}_q| = 2mn + 1$, then there exists a globally simple perfect
rank-one $H(m,n)$ over $\mathbb{F}_q$. -/
theorem theorem_5_2_globallySimple_of_field {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hadm : IsAdmissiblePair m n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hq : Fintype.card Fq = 2 * m * n + 1) :
    ∃ A : Matrix (Fin m) (Fin n) Fq,
      IsPerfectRankOneHeffterArray A ∧ IsGloballySimple A := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fqˣ)
  exact ⟨perfectHeffterMatrix r m n,
    perfectHeffterMatrix_isPerfect hadm hm_odd hn_odd hcop hq hr,
    perfectHeffterMatrix_isGloballySimple hadm hm_odd hn_odd hcop hq hr⟩

/-- **Theorem 5.2** (`main.tex:463-482`), existential-field form: if $(m,n)$ is an admissible pair
with $m, n$ odd and coprime, then there exists a globally simple perfect rank-one $H(m,n)$ over
$\mathbb{F}_{2mn+1}$. -/
theorem theorem_5_2_globallySimple {m n : ℕ} (hadm : IsAdmissiblePair m n)
    (hm_odd : Odd m) (hn_odd : Odd n) (hcop : Nat.Coprime m n) :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq)
      (A : Matrix (Fin m) (Fin n) Fq),
      IsPerfectRankOneHeffterArray A ∧ IsGloballySimple A := by
  classical
  rcases exists_finiteField_of_isPrimePow (isAdmissiblePair_iff.mp hadm).2.2 with
    ⟨p, k, hp, hft, hcard⟩
  let _ : Fact p.Prime := hp
  let _ : Fintype (GaloisField p k) := hft
  rcases theorem_5_2_globallySimple_of_field (Fq := GaloisField p k) hadm hm_odd hn_odd hcop hcard
    with ⟨A, hperf, hgs⟩
  exact ⟨GaloisField p k, inferInstance, inferInstance, inferInstance, A, hperf, hgs⟩

example (A : Matrix (Fin m) (Fin n) G) (i : Fin m) (j : Fin n)
    (B : Matrix (Fin 3) (Fin 3) (Additive (Equiv.Perm (Fin 3)))) :
    rowPartialSum A i j =
        (List.ofFn fun k : Fin (j.1 + 1) ↦ A i (Fin.castLE j.2 k)).sum ∧
      colPartialSum A j i =
        (List.ofFn fun k : Fin (i.1 + 1) ↦ A (Fin.castLE i.2 k) j).sum ∧
      (IsGloballySimple A → ∀ i', Function.Injective (rowPartialSum A i')) ∧
      rowPartialSum B 0 0 = B 0 0 ∧
      colPartialSum B 0 0 = B 0 0 ∧
      (IsGloballySimple B → ∀ j', Function.Injective (colPartialSum B j')) := by
  refine ⟨rowPartialSum_def A i j, colPartialSum_def A j i, fun h ↦ h.1, ?_, ?_, fun h ↦ h.2⟩
  · simp [rowPartialSum_def]
  · simp [colPartialSum_def]

end GloballySimple

/-! ### Section 6: Agreeable Pairs, Main Existence Theorem, Optimality, and Remark -/

section MainResults

/-- An admissible pair `(m, n)` is *agreeable* (`main.tex:487-488`) if there exist two distinct
odd primes $p, p'$ dividing $m$ and $n$, respectively. -/
def IsAgreeablePair (m n : ℕ) : Prop :=
  IsAdmissiblePair m n ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ n

/-- Definitional unfolding of `IsAgreeablePair`. -/
lemma isAgreeablePair_def (m n : ℕ) :
    IsAgreeablePair m n ↔
      IsAdmissiblePair m n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ n :=
  Iff.rfl

/-- Simp characterization of `IsAgreeablePair`. -/
@[simp]
lemma isAgreeablePair_iff {m n : ℕ} :
    IsAgreeablePair m n ↔
      IsAdmissiblePair m n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ n :=
  Iff.rfl

/-- `IsAgreeablePair` is symmetric in `m` and `n`. -/
lemma IsAgreeablePair.symm {m n : ℕ} (h : IsAgreeablePair m n) : IsAgreeablePair n m := by
  rcases isAgreeablePair_iff.mp h with ⟨hadm, p, q, hp, hq, hop, hoq, hne, hpm, hqn⟩
  exact ⟨hadm.symm, q, p, hq, hp, hoq, hop, hne.symm, hqn, hpm⟩

/-- First factor $X = \bigcup_{i=0}^{m_2-1} C^{2 m_2 n}_i$ in the construction of Theorem 6.1
(`main.tex:500`), where $m_2 = m / m_1$. -/
noncomputable def agreeableX {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (r : Fqˣ) (m n m₁ : ℕ) : Finset Fqˣ :=
  (Finset.range (m / m₁)).biUnion (fun i ↦ cyclotomicClassUnits r (2 * (m / m₁) * n) i)

/-- Definitional unfolding of `agreeableX`. -/
lemma agreeableX_def {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (r : Fqˣ) (m n m₁ : ℕ) :
    agreeableX r m n m₁ =
      (Finset.range (m / m₁)).biUnion (fun i ↦ cyclotomicClassUnits r (2 * (m / m₁) * n) i) := by
  rfl

/-- Second factor $Y = \bigcup_{j=0}^{n_2-1} C^{2 m n_2}_{j m_2}$ in the construction of
Theorem 6.1 (`main.tex:500, 514-515`), where $m_2 = m / m_1$ and $n_2 = n / n_1$. -/
noncomputable def agreeableY {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (r : Fqˣ) (m n m₁ n₁ : ℕ) : Finset Fqˣ :=
  (Finset.range (n / n₁)).biUnion
    (fun j ↦ cyclotomicClassUnits r (2 * m * (n / n₁)) (j * (m / m₁)))

/-- Definitional unfolding of `agreeableY`. -/
lemma agreeableY_def {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (r : Fqˣ) (m n m₁ n₁ : ℕ) :
    agreeableY r m n m₁ n₁ =
      (Finset.range (n / n₁)).biUnion
        (fun j ↦ cyclotomicClassUnits r (2 * m * (n / n₁)) (j * (m / m₁))) := by
  rfl

/-- Unified cyclotomic construction underlying **Theorem 6.1** (,
`main.tex:495-523`) and **Theorem 6.4** (, `main.tex:559-567`): given any
odd coprime integers $m_1, n_1 > 1$ dividing $m_o, n_o$, the sets `agreeableX r m n m₁` and
`agreeableY r m n m₁ n₁` are factors of a rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$ whose
multiplier group has order divisible by (and hence at least) $m_1 n_1$. -/
theorem agreeable_construction {m n m₁ n₁ : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hadm : IsAdmissiblePair m n) (hq : Fintype.card Fq = 2 * m * n + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤)
    (hm₁_gt : 1 < m₁) (hn₁_gt : 1 < n₁)
    (hm₁_odd : Odd m₁) (hn₁_odd : Odd n₁) (hcop : Nat.Coprime m₁ n₁)
    (hm₁_dvd : m₁ ∣ oddPart m) (hn₁_dvd : n₁ ∣ oddPart n) :
    let X := agreeableX r m n m₁
    let Y := agreeableY r m n m₁ n₁
    ∃ A : Matrix (Fin m) (Fin n) Fq,
      IsRankOneHeffterArray A ∧ IsFactorsOf A X Y ∧
        m₁ * n₁ ∣ Nat.card (multiplierSubgroup A) := by
  intro X Y
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
  have hm₁_m : m₁ ∣ m := dvd_trans hm₁_dvd (oddPart_dvd m)
  have hn₁_n : n₁ ∣ n := dvd_trans hn₁_dvd (oddPart_dvd n)
  let m₂ := m / m₁
  let n₂ := n / n₁
  have hm_eq : m₁ * m₂ = m := Nat.mul_div_cancel' hm₁_m
  have hn_eq : n₁ * n₂ = n := Nat.mul_div_cancel' hn₁_n
  have hm₂_pos : 0 < m₂ := by
    by_contra h0
    have : m₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hm_eq
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0
    have : n₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hn_eq
    omega
  have hqX : Fintype.card Fq = m₁ * (2 * m₂ * n) + 1 := by
    rw [hq, ← hm_eq]; ring
  have hqY : Fintype.card Fq = n₁ * (2 * m * n₂) + 1 := by
    rw [hq, ← hn_eq]; ring
  have hqV : Fintype.card Fq = 2 * (m₂ * n₂) * (m₁ * n₁) + 1 := by
    rw [hq, ← hm_eq, ← hn_eq]; ring
  have hqV' : Fintype.card Fq = (m₁ * n₁) * (2 * (m₂ * n₂)) + 1 := by
    rw [hqV]; ring
  have hX_disj : ∀ i ∈ Finset.range m₂, ∀ j ∈ Finset.range m₂, i ≠ j →
      Disjoint (cyclotomicClassUnits r (2 * m₂ * n) i)
        (cyclotomicClassUnits r (2 * m₂ * n) j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    apply disjoint_cyclotomicClassUnits hqX hr
    intro hmod
    have hlt1 : i < 2 * m₂ * n := by nlinarith
    have hlt2 : j < 2 * m₂ * n := by nlinarith
    have heq : i % (2 * m₂ * n) = j % (2 * m₂ * n) := hmod
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
    exact hij heq
  have hY_disj : ∀ i ∈ Finset.range n₂, ∀ j ∈ Finset.range n₂, i ≠ j →
      Disjoint (cyclotomicClassUnits r (2 * m * n₂) (i * m₂))
        (cyclotomicClassUnits r (2 * m * n₂) (j * m₂)) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    apply disjoint_cyclotomicClassUnits hqY hr
    intro hmod
    have hm₂_le : m₂ ≤ m := by rw [← hm_eq]; exact Nat.le_mul_of_pos_left m₂ (by omega)
    have hlt1 : i * m₂ < 2 * m * n₂ := calc
      i * m₂ < n₂ * m₂ := Nat.mul_lt_mul_of_pos_right hi hm₂_pos
      _ ≤ n₂ * m := Nat.mul_le_mul_left n₂ hm₂_le
      _ = m * n₂ := mul_comm n₂ m
      _ < 2 * m * n₂ := by nlinarith
    have hlt2 : j * m₂ < 2 * m * n₂ := calc
      j * m₂ < n₂ * m₂ := Nat.mul_lt_mul_of_pos_right hj hm₂_pos
      _ ≤ n₂ * m := Nat.mul_le_mul_left n₂ hm₂_le
      _ = m * n₂ := mul_comm n₂ m
      _ < 2 * m * n₂ := by nlinarith
    have heq : (i * m₂) % (2 * m * n₂) = (j * m₂) % (2 * m * n₂) := hmod
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
    exact hij (Nat.eq_of_mul_eq_mul_right hm₂_pos heq)
  have hX_card : #X = m := by
    change #((Finset.range m₂).biUnion (fun i ↦ cyclotomicClassUnits r (2 * m₂ * n) i)) = m
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hX_disj i hi j hj hij)]
    have hconst : ∀ i ∈ Finset.range m₂, #(cyclotomicClassUnits r (2 * m₂ * n) i) = m₁ :=
      fun i _ ↦ card_cyclotomicClassUnits hqX r i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm,
      hm_eq]
  have hY_card : #Y = n := by
    change #((Finset.range n₂).biUnion (fun j ↦ cyclotomicClassUnits r (2 * m * n₂) (j * m₂))) = n
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hY_disj i hi j hj hij)]
    have hconst : ∀ j ∈ Finset.range n₂, #(cyclotomicClassUnits r (2 * m * n₂) (j * m₂)) = n₁ :=
      fun j _ ↦ card_cyclotomicClassUnits hqY r (j * m₂)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm,
      hn_eq]
  have hX_coset : IsUnionOfCosets (cyclotomicSubgroup Fq (2 * m₂ * n)) X :=
    isUnionOfCosets_biUnion _ _ (fun i _ ↦ isUnionOfCosets_cyclotomicClassUnits r _ i)
  have hY_coset : IsUnionOfCosets (cyclotomicSubgroup Fq (2 * m * n₂)) Y :=
    isUnionOfCosets_biUnion _ _ (fun j _ ↦ isUnionOfCosets_cyclotomicClassUnits r _ (j * m₂))
  have hCX_ne : cyclotomicSubgroup Fq (2 * m₂ * n) ≠ ⊥ := by
    intro hbot
    have hcard := natCard_cyclotomicSubgroup hqX
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  have hCY_ne : cyclotomicSubgroup Fq (2 * m * n₂) ≠ ⊥ := by
    intro hbot
    have hcard := natCard_cyclotomicSubgroup hqY
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  have hX_sum : IsZeroSumSet (unitsToField X) := lemma_2_1_i hCX_ne hX_coset
  have hY_sum : IsZeroSumSet (unitsToField Y) := lemma_2_1_i hCY_ne hY_coset
  have hsup : cyclotomicSubgroup Fq (2 * m₂ * n) ⊔ cyclotomicSubgroup Fq (2 * m * n₂) =
      cyclotomicSubgroup Fq (2 * (m₂ * n₂)) := by
    apply subgroup_eq_cyclotomicSubgroup_of_natCard hqV'
    rw [(lemma_2_1_iii _ _).2, natCard_cyclotomicSubgroup hqX, natCard_cyclotomicSubgroup hqY,
      hcop.lcm_eq_mul]
  let V : Finset Fqˣ :=
    (Finset.range (m₂ * n₂)).biUnion (fun k ↦ cyclotomicClassUnits r (2 * (m₂ * n₂)) k)
  have hXY_eq : X * Y = V := by
    have hset := (lemma_2_1_iii (cyclotomicSubgroup Fq (2 * m₂ * n))
      (cyclotomicSubgroup Fq (2 * m * n₂))).1
    rw [hsup] at hset
    ext z
    simp only [X, Y, V, agreeableX, agreeableY, Finset.mem_mul, Finset.mem_biUnion,
      Finset.mem_range, mem_cyclotomicClassUnits_iff]
    constructor
    · rintro ⟨a, ⟨i, hi, u, hu, rfl⟩, b, ⟨j, hj, v, hv, rfl⟩, rfl⟩
      have huv : u * v ∈ cyclotomicSubgroup Fq (2 * (m₂ * n₂)) := by
        change u * v ∈ (cyclotomicSubgroup Fq (2 * (m₂ * n₂)) : Set Fqˣ)
        rw [← hset]
        exact ⟨u, hu, v, hv, rfl⟩
      refine ⟨i + j * m₂, ?_, u * v, huv, ?_⟩
      · have hi' : i < m₂ := hi
        have hj' : j + 1 ≤ n₂ := hj
        nlinarith
      · rw [pow_add, mul_mul_mul_comm]
    · rintro ⟨k, hk, w, hw, rfl⟩
      have hw' : w ∈ (cyclotomicSubgroup Fq (2 * m₂ * n) : Set Fqˣ) *
          (cyclotomicSubgroup Fq (2 * m * n₂) : Set Fqˣ) := by
        rw [hset]
        exact hw
      rcases hw' with ⟨u, hu, v, hv, rfl⟩
      let i := k % m₂
      let j := k / m₂
      have hi : i < m₂ := Nat.mod_lt k hm₂_pos
      have hj : j < n₂ := by
        rw [Nat.div_lt_iff_lt_mul hm₂_pos, mul_comm]
        exact hk
      have hk_eq : i + j * m₂ = k := by
        have hdm := Nat.div_add_mod k m₂
        dsimp only [i, j]
        linarith
      refine ⟨r ^ i * u, ⟨i, hi, u, hu, rfl⟩, r ^ (j * m₂) * v, ⟨j, hj, v, hv, rfl⟩, ?_⟩
      rw [mul_mul_mul_comm, ← pow_add, hk_eq]
  have hV_half : BlockDesign.IsGroupHalfSet (unitsToField V) := by
    have hV_eq : unitsToField V =
        (Finset.range (m₂ * n₂)).biUnion (fun k ↦ cyclotomicClass r (2 * (m₂ * n₂)) k) := by
      dsimp only [V]
      rw [unitsToField_biUnion]
      refine Finset.biUnion_congr rfl fun k _ ↦ ?_
      ext z
      simp
    rw [hV_eq]
    exact lemma_2_1_ii_halfSet hqV (hm₁_odd.mul hn₁_odd) hr
  have hV_card : #V = m * n := by
    have hcard := hV_half.card_ground
    rw [card_unitsToField, hq, mul_assoc] at hcard
    omega
  have hfac : IsMulFactorization V X Y :=
    isMulFactorization_iff_mul_eq_and_card.mpr ⟨hXY_eq, by rw [hV_card, hX_card, hY_card]⟩
  have hx_equiv : Nonempty (Fin m ≃ X) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hX_card]
  have hy_equiv : Nonempty (Fin n ≃ Y) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hY_card]
  rcases hx_equiv with ⟨ex⟩
  rcases hy_equiv with ⟨ey⟩
  have hres := rankOneHeffterArray_of_factorization hq hV_half hX_sum hY_sum hfac ex ey
  refine ⟨_, hres.1, hres.2.1, ?_⟩
  have hmult := proposition_4_1_multipliers hres.1 hres.2.1
  have hS_dvd : m₁ ∣ Nat.card (MulAction.stabilizer Fqˣ (X : Set Fqˣ)) :=
    (proposition_2_2_stabilizer hqX X).mpr hX_coset
  have hT_dvd : n₁ ∣ Nat.card (MulAction.stabilizer Fqˣ (Y : Set Fqˣ)) :=
    (proposition_2_2_stabilizer hqY Y).mpr hY_coset
  rw [hmult.1, (lemma_2_1_iii _ _).2, ← hcop.lcm_eq_mul]
  exact Nat.lcm_dvd (dvd_trans hS_dvd (Nat.dvd_lcm_left _ _))
    (dvd_trans hT_dvd (Nat.dvd_lcm_right _ _))

/-- **Theorem 6.1** (, `main.tex:492-523`), fixed-field form: if $(m,n)$ is an
agreeable pair and $|\mathbb{F}_q| = 2mn + 1$, then there exists a rank-one $H(m,n)$ over
$\mathbb{F}_q$. -/
theorem theorem_6_1_agreeable_of_field {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hagr : IsAgreeablePair m n) (hq : Fintype.card Fq = 2 * m * n + 1) :
    ∃ A : Matrix (Fin m) (Fin n) Fq, IsRankOneHeffterArray A := by
  rcases isAgreeablePair_iff.mp hagr with ⟨hadm, p, q, hp, hqp, hop, hoq, hne, hpm, hqn⟩
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fqˣ)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hqp).mpr hne
  have hpm_o : p ∣ oddPart m := (dvd_oddPart_iff hop).mpr hpm
  have hqn_o : q ∣ oddPart n := (dvd_oddPart_iff hoq).mpr hqn
  rcases agreeable_construction hadm hq hr hp.one_lt hqp.one_lt hop hoq hcop hpm_o hqn_o with
    ⟨A, hA, _, _⟩
  exact ⟨A, hA⟩

/-- **Theorem 6.1** (, `main.tex:492-523`), existential-field form: if $(m,n)$
is an agreeable pair, then there exists a rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$. -/
theorem theorem_6_1_agreeable {m n : ℕ} (hagr : IsAgreeablePair m n) :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq)
      (A : Matrix (Fin m) (Fin n) Fq), IsRankOneHeffterArray A := by
  classical
  have hadm := (isAgreeablePair_iff.mp hagr).1
  rcases exists_finiteField_of_isPrimePow (isAdmissiblePair_iff.mp hadm).2.2 with
    ⟨p, k, hp, hft, hcard⟩
  let _ : Fact p.Prime := hp
  let _ : Fintype (GaloisField p k) := hft
  rcases theorem_6_1_agreeable_of_field (Fq := GaloisField p k) hagr hcard with ⟨A, hA⟩
  exact ⟨GaloisField p k, inferInstance, inferInstance, inferInstance, A, hA⟩

/-- **Definition 6.3** (`main.tex:549-551`): An admissible pair `(m, n)` is *optimal* if it is
agreeable and neither $m_o \cdot \mathrm{rad}(m_o)$ divides $n_o$ nor
$n_o \cdot \mathrm{rad}(n_o)$ divides $m_o$. -/
def IsOptimalPair (m n : ℕ) : Prop :=
  IsAgreeablePair m n ∧
    ¬ (oddPart m * UniqueFactorizationMonoid.radical (oddPart m) ∣ oddPart n) ∧
    ¬ (oddPart n * UniqueFactorizationMonoid.radical (oddPart n) ∣ oddPart m)

/-- Definitional unfolding of `IsOptimalPair`. -/
lemma isOptimalPair_def (m n : ℕ) :
    IsOptimalPair m n ↔
      IsAgreeablePair m n ∧
        ¬ (oddPart m * UniqueFactorizationMonoid.radical (oddPart m) ∣ oddPart n) ∧
        ¬ (oddPart n * UniqueFactorizationMonoid.radical (oddPart n) ∣ oddPart m) :=
  Iff.rfl

/-- Simp characterization of `IsOptimalPair`. -/
@[simp]
lemma isOptimalPair_iff {m n : ℕ} :
    IsOptimalPair m n ↔
      IsAgreeablePair m n ∧
        ¬ (oddPart m * UniqueFactorizationMonoid.radical (oddPart m) ∣ oddPart n) ∧
        ¬ (oddPart n * UniqueFactorizationMonoid.radical (oddPart n) ∣ oddPart m) :=
  Iff.rfl

/-- `IsOptimalPair` is symmetric in `m` and `n`. -/
lemma IsOptimalPair.symm {m n : ℕ} (h : IsOptimalPair m n) : IsOptimalPair n m := by
  rcases isOptimalPair_iff.mp h with ⟨hagr, h1, h2⟩
  exact ⟨hagr.symm, h2, h1⟩

/-- Helper: evaluating a finite sum of `ℕ →₀ ℕ` at a coordinate `p`. -/
private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]

/-- Helper: for distinct primes `q ≠ p`, `q.factorization p = 0`. -/
private lemma prime_factorization_eq_zero_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q ≠ p) : q.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)

/-- Helper: factorization of `a * radical a` at any prime `p` (`a ≠ 0`). -/
private lemma factorization_mul_radical {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) :
    (a * UniqueFactorizationMonoid.radical a).factorization p =
      if p ∣ a then a.factorization p + 1 else 0 := by
  have hrad_ne : UniqueFactorizationMonoid.radical a ≠ 0 := (Nat.radical_pos a).ne'
  rw [Nat.factorization_mul ha hrad_ne, Finsupp.add_apply, Nat.radical_eq_prod_primeFactors]
  have hprod_ne : ∀ q ∈ a.primeFactors, q ≠ 0 :=
    fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod hprod_ne, finsupp_sum_apply]
  split_ifs with hpa
  · have hp_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩
    have hsum : ∑ q ∈ a.primeFactors, q.factorization p = 1 := by
      rw [Finset.sum_eq_single p]
      · exact hp.factorization_self
      · intro q hq hqp
        have hqp' := Nat.prime_of_mem_primeFactors hq
        rw [prime_factorization_eq_zero_of_ne hqp' hp hqp]
      · intro hp_not; exact absurd hp_mem hp_not
    rw [hsum]
  · have hzero : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
    have hsum : ∑ q ∈ a.primeFactors, q.factorization p = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqp : q ≠ p := by
        rintro rfl
        exact hpa (Nat.dvd_of_mem_primeFactors hq)
      exact prime_factorization_eq_zero_of_ne hq' hp hqp
    rw [hzero, hsum, add_zero]

/-- Helper for the strict inequality case `a < b` of Theorem 6.4 (`main.tex:577-595`). -/
private lemma exists_coprime_lcm_split_of_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt : a < b) (hndvd : ¬ (a * UniqueFactorizationMonoid.radical a ∣ b)) :
    ∃ a₁ b₁ : ℕ, 1 < a₁ ∧ 1 < b₁ ∧ Nat.Coprime a₁ b₁ ∧ a₁ ∣ a ∧ b₁ ∣ b ∧
      a₁ * b₁ = Nat.lcm a b := by
  let P := (a * b).primeFactors
  let I := P.filter (fun p ↦ b.factorization p ≤ a.factorization p)
  let J := P.filter (fun p ↦ a.factorization p < b.factorization p)
  let a₁ := ∏ p ∈ I, p ^ a.factorization p
  let b₁ := ∏ p ∈ J, p ^ b.factorization p
  have ha₁_ne : a₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hb₁_ne : b₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hfac_a₁ : ∀ p : ℕ, a₁.factorization p = if p ∈ I then a.factorization p else 0 := by
    intro p
    rw [Nat.factorization_prod (fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero),
      finsupp_sum_apply]
    by_cases hpI : p ∈ I
    · simp only [hpI, ↓reduceIte]
      rw [Finset.sum_eq_single p]
      · have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpI).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
      · intro q hq hqp
        have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpI).1
        rw [prime_factorization_eq_zero_of_ne hq' hp' hqp, mul_zero]
      · intro h; exact absurd hpI h
    · simp only [hpI, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp : p.Prime
      · have hqp : q ≠ p := by rintro rfl; exact hpI hq
        rw [prime_factorization_eq_zero_of_ne hq' hp hqp, mul_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime q hp, mul_zero]
  have hfac_b₁ : ∀ p : ℕ, b₁.factorization p = if p ∈ J then b.factorization p else 0 := by
    intro p
    rw [Nat.factorization_prod (fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero),
      finsupp_sum_apply]
    by_cases hpJ : p ∈ J
    · simp only [hpJ, ↓reduceIte]
      rw [Finset.sum_eq_single p]
      · have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpJ).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
      · intro q hq hqp
        have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpJ).1
        rw [prime_factorization_eq_zero_of_ne hq' hp' hqp, mul_zero]
      · intro h; exact absurd hpJ h
    · simp only [hpJ, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp : p.Prime
      · have hqp : q ≠ p := by rintro rfl; exact hpJ hq
        rw [prime_factorization_eq_zero_of_ne hq' hp hqp, mul_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime q hp, mul_zero]
  have ha₁_dvd : a₁ ∣ a := by
    rw [← Nat.factorization_le_iff_dvd ha₁_ne ha.ne']
    intro p
    rw [hfac_a₁ p]
    split_ifs <;> omega
  have hb₁_dvd : b₁ ∣ b := by
    rw [← Nat.factorization_le_iff_dvd hb₁_ne hb.ne']
    intro p
    rw [hfac_b₁ p]
    split_ifs <;> omega
  have hcop : Nat.Coprime a₁ b₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpa₁ : p ∣ a₁ := dvd_trans hpdvd (Nat.gcd_dvd_left a₁ b₁)
    have hpb₁ : p ∣ b₁ := dvd_trans hpdvd (Nat.gcd_dvd_right a₁ b₁)
    have h1 : 1 ≤ a₁.factorization p := (hp.dvd_iff_one_le_factorization ha₁_ne).mp hpa₁
    have h2 : 1 ≤ b₁.factorization p := (hp.dvd_iff_one_le_factorization hb₁_ne).mp hpb₁
    rw [hfac_a₁ p] at h1
    rw [hfac_b₁ p] at h2
    have hpI : p ∈ I := by by_contra h; simp only [h, ↓reduceIte] at h1; omega
    have hpJ : p ∈ J := by by_contra h; simp only [h, ↓reduceIte] at h2; omega
    have hle := (Finset.mem_filter.mp hpI).2
    have hlt' := (Finset.mem_filter.mp hpJ).2
    omega
  have hprod : a₁ * b₁ = Nat.lcm a b := by
    have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
    apply Nat.eq_of_factorization_eq (mul_ne_zero ha₁_ne hb₁_ne) hlcm_ne
    intro p
    rw [Nat.factorization_mul ha₁_ne hb₁_ne, Finsupp.add_apply, hfac_a₁ p, hfac_b₁ p,
      Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply]
    by_cases hpP : p ∈ P
    · by_cases hle : b.factorization p ≤ a.factorization p
      · have hpI : p ∈ I := Finset.mem_filter.mpr ⟨hpP, hle⟩
        have hpJ : p ∉ J := by intro h; have := (Finset.mem_filter.mp h).2; omega
        simp only [hpI, hpJ, ↓reduceIte, add_zero, max_eq_left hle]
      · have hpI : p ∉ I := by intro h; exact hle (Finset.mem_filter.mp h).2
        have hpJ : p ∈ J := Finset.mem_filter.mpr ⟨hpP, by omega⟩
        simp only [hpI, hpJ, ↓reduceIte, zero_add,
          max_eq_right (by omega : a.factorization p ≤ b.factorization p)]
    · have hpI : p ∉ I := fun h ↦ hpP (Finset.mem_filter.mp h).1
      have hpJ : p ∉ J := fun h ↦ hpP (Finset.mem_filter.mp h).1
      simp only [hpI, hpJ, ↓reduceIte, add_zero]
      have ha0 : a.factorization p = 0 := by
        by_cases hp : p.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hpa
          exact hpP (Nat.mem_primeFactors.mpr
            ⟨hp, dvd_mul_of_dvd_left hpa b, mul_ne_zero ha.ne' hb.ne'⟩)
        · exact Nat.factorization_eq_zero_of_not_prime a hp
      have hb0 : b.factorization p = 0 := by
        by_cases hp : p.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hpb
          exact hpP (Nat.mem_primeFactors.mpr
            ⟨hp, dvd_mul_of_dvd_right hpb a, mul_ne_zero ha.ne' hb.ne'⟩)
        · exact Nat.factorization_eq_zero_of_not_prime b hp
      rw [ha0, hb0, max_self]
  have ha₁_gt : 1 < a₁ := by
    by_contra hle1
    have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero ha₁_ne
    have ha₁_eq : a₁ = 1 := by omega
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero ha.ne' (Nat.radical_pos a).ne') hb.ne']
    intro p
    by_cases hp : p.Prime
    · rw [factorization_mul_radical ha.ne' hp]
      split_ifs with hpa
      · have hpP : p ∈ P :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpa b, mul_ne_zero ha.ne' hb.ne'⟩
        have hpos : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization ha.ne').mp hpa
        have hp_notI : p ∉ I := by
          intro hpI
          have h1 := hfac_a₁ p
          simp only [ha₁_eq, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, hpI,
            ↓reduceIte] at h1
          omega
        have hlt_p : a.factorization p < b.factorization p := by
          by_contra hge
          exact hp_notI (Finset.mem_filter.mpr ⟨hpP, by omega⟩)
        omega
      · exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hb₁_gt : 1 < b₁ := by
    by_contra hle1
    have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero hb₁_ne
    have hb₁_eq : b₁ = 1 := by omega
    have hbdvd : b ∣ a := by
      rw [← Nat.factorization_le_iff_dvd hb.ne' ha.ne']
      intro p
      by_cases hp : p.Prime
      · by_cases hpb : p ∣ b
        · have hpP : p ∈ P :=
            Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpb a, mul_ne_zero ha.ne' hb.ne'⟩
          have hpos : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb.ne').mp hpb
          have hp_notJ : p ∉ J := by
            intro hpJ
            have h1 := hfac_b₁ p
            simp only [hb₁_eq, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, hpJ,
              ↓reduceIte] at h1
            omega
          by_contra hlt_p
          exact hp_notJ (Finset.mem_filter.mpr ⟨hpP, by omega⟩)
        · rw [Nat.factorization_eq_zero_of_not_dvd hpb]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime b hp]
        exact Nat.zero_le _
    have hle := Nat.le_of_dvd ha hbdvd
    omega
  exact ⟨a₁, b₁, ha₁_gt, hb₁_gt, hcop, ha₁_dvd, hb₁_dvd, hprod⟩

/-- Number-theoretic splitting lemma for **Theorem 6.4** (`main.tex:568-598`): if `(m, n)` is an
optimal pair, then $\mathrm{lcm}(m_o, n_o) = m_1 n_1$ for odd coprime integers $m_1, n_1 > 1$ with
$m_1 \mid m_o$ and $n_1 \mid n_o$. -/
theorem exists_coprime_lcm_split_of_isOptimalPair {m n : ℕ} (hopt : IsOptimalPair m n) :
    ∃ m₁ n₁ : ℕ, 1 < m₁ ∧ 1 < n₁ ∧ Odd m₁ ∧ Odd n₁ ∧ Nat.Coprime m₁ n₁ ∧
      m₁ ∣ oddPart m ∧ n₁ ∣ oddPart n ∧ m₁ * n₁ = Nat.lcm (oddPart m) (oddPart n) := by
  rcases isOptimalPair_iff.mp hopt with ⟨hagr, hndvd1, hndvd2⟩
  rcases isAgreeablePair_iff.mp hagr with ⟨hadm, p, q, hp, hq, hop, hoq, hpq, hpm, hqn⟩
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
  have hmo_pos : 0 < oddPart m := oddPart_pos (by omega)
  have hno_pos : 0 < oddPart n := oddPart_pos (by omega)
  have hmo_odd : Odd (oddPart m) := odd_oddPart (by omega)
  have hno_odd : Odd (oddPart n) := odd_oddPart (by omega)
  rcases lt_trichotomy (oddPart m) (oddPart n) with hlt | heq | hgt
  · rcases exists_coprime_lcm_split_of_lt hmo_pos hno_pos hlt hndvd1 with
      ⟨m₁, n₁, hm₁, hn₁, hcop, hm₁d, hn₁d, hprod⟩
    exact ⟨m₁, n₁, hm₁, hn₁, hmo_odd.of_dvd_nat hm₁d, hno_odd.of_dvd_nat hn₁d, hcop, hm₁d, hn₁d,
      hprod⟩
  · have hpm_o : p ∣ oddPart m := (dvd_oddPart_iff hop).mpr hpm
    have hqm_o : q ∣ oddPart m := heq ▸ (dvd_oddPart_iff hoq).mpr hqn
    let m₁ := ordProj[p] (oddPart m)
    let n₁ := ordCompl[p] (oddPart m)
    have hprod : m₁ * n₁ = oddPart m := Nat.ordProj_mul_ordCompl_eq_self (oddPart m) p
    have hm₁_dvd : m₁ ∣ oddPart m := ⟨n₁, hprod.symm⟩
    have hn₁_dvd : n₁ ∣ oddPart n := heq ▸ ⟨m₁, by rw [mul_comm]; exact hprod.symm⟩
    have hcop : Nat.Coprime m₁ n₁ :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hmo_pos.ne')).pow_left _)
    have hm₁_gt : 1 < m₁ := by
      have hpos : 1 ≤ (oddPart m).factorization p :=
        (hp.dvd_iff_one_le_factorization hmo_pos.ne').mp hpm_o
      have hle : p ≤ p ^ (oddPart m).factorization p := by
        simpa [pow_one] using Nat.pow_le_pow_right hp.pos hpos
      exact lt_of_lt_of_le hp.one_lt hle
    have hn₁_gt : 1 < n₁ := by
      have hqp_cop : Nat.Coprime q m₁ := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right _
      have hq_dvd_n₁ : q ∣ n₁ := hqp_cop.dvd_of_dvd_mul_left (hprod.symm ▸ hqm_o)
      have hle : q ≤ n₁ := Nat.le_of_dvd (Nat.ordCompl_pos p hmo_pos.ne') hq_dvd_n₁
      have := hq.one_lt
      omega
    exact ⟨m₁, n₁, hm₁_gt, hn₁_gt, hmo_odd.of_dvd_nat hm₁_dvd, hno_odd.of_dvd_nat hn₁_dvd, hcop,
      hm₁_dvd, hn₁_dvd, by rw [hprod, heq, Nat.lcm_self]⟩
  · rcases exists_coprime_lcm_split_of_lt hno_pos hmo_pos hgt hndvd2 with
      ⟨n₁, m₁, hn₁, hm₁, hcop, hn₁d, hm₁d, hprod⟩
    exact ⟨m₁, n₁, hm₁, hn₁, hmo_odd.of_dvd_nat hm₁d, hno_odd.of_dvd_nat hn₁d, hcop.symm, hm₁d,
      hn₁d, by rw [mul_comm, hprod, Nat.lcm_comm]⟩

/-- **Theorem 6.4** (, `main.tex:556-598`), fixed-field form: if `(m, n)` is an
optimal pair and $|\mathbb{F}_q| = 2mn + 1$, then there exists an optimal rank-one $H(m,n)$ over
$\mathbb{F}_q$. -/
theorem theorem_6_4_optimality_of_field {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hopt : IsOptimalPair m n) (hq : Fintype.card Fq = 2 * m * n + 1) :
    ∃ A : Matrix (Fin m) (Fin n) Fq, IsOptimalRankOneHeffterArray A := by
  have hadm := (isAgreeablePair_iff.mp (isOptimalPair_iff.mp hopt).1).1
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fqˣ)
  rcases exists_coprime_lcm_split_of_isOptimalPair hopt with
    ⟨m₁, n₁, hm₁, hn₁, hm₁o, hn₁o, hcop, hm₁d, hn₁d, hprod⟩
  rcases agreeable_construction hadm hq hr hm₁ hn₁ hm₁o hn₁o hcop hm₁d hn₁d with
    ⟨A, hA, hfac, hdvd⟩
  have hle := (proposition_4_1_multipliers hA hfac).2.2.2
  rw [hprod] at hdvd
  have hge := Nat.le_of_dvd Nat.card_pos hdvd
  exact ⟨A, isOptimalRankOneHeffterArray_iff.mpr ⟨hA, le_antisymm hle hge⟩⟩

/-- **Theorem 6.4** (, `main.tex:556-598`), existential-field form: if `(m, n)`
is an optimal pair, then there exists an optimal rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$. -/
theorem theorem_6_4_optimality {m n : ℕ} (hopt : IsOptimalPair m n) :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq)
      (A : Matrix (Fin m) (Fin n) Fq), IsOptimalRankOneHeffterArray A := by
  classical
  have hadm := (isAgreeablePair_iff.mp (isOptimalPair_iff.mp hopt).1).1
  rcases exists_finiteField_of_isPrimePow (isAdmissiblePair_iff.mp hadm).2.2 with
    ⟨p, k, hp, hft, hcard⟩
  let _ : Fact p.Prime := hp
  let _ : Fintype (GaloisField p k) := hft
  rcases theorem_6_4_optimality_of_field (Fq := GaloisField p k) hopt hcard with ⟨A, hA⟩
  exact ⟨GaloisField p k, inferInstance, inferInstance, inferInstance, A, hA⟩

/-! ### Disproof & Sharp Characterization for Remark `main.tex:600-604` -/

/-- Counterexample to the remark at `main.tex:600-603` (and `main.tex:215`): `(3, 45)` is an
admissible, agreeable, non-optimal pair (with $2 \cdot 3 \cdot 45 + 1 = 271$ prime), yet it does
not have the form $(2^\alpha \nu \rho, 2^\beta \nu)$ with $\nu$ having at least two distinct prime
divisors and $\mathrm{rad}(\rho) = \mathrm{rad}(\nu)$, nor do `3` and `45` share the same radical;
moreover $2 \cdot 3 \cdot 45 + 1 = 271 < 2 \cdot 21^2 \cdot 21 + 1$ (refuting the claim that
`(21^2, 21)` is the least admissible agreeable non-optimal pair). See `README.md`. -/
theorem counterexample_remark_600 :
    IsAgreeablePair 3 45 ∧ ¬ IsOptimalPair 3 45 ∧
      UniqueFactorizationMonoid.radical (3 : ℕ) ≠ UniqueFactorizationMonoid.radical (45 : ℕ) ∧
      (¬ ∃ a b ν ρ : ℕ, Odd ν ∧ Odd ρ ∧ 2 ≤ ν.primeFactors.card ∧
        UniqueFactorizationMonoid.radical ρ = UniqueFactorizationMonoid.radical ν ∧
        ((3 = 2 ^ a * ν * ρ ∧ 45 = 2 ^ b * ν) ∨ (45 = 2 ^ a * ν * ρ ∧ 3 = 2 ^ b * ν))) ∧
      2 * 3 * 45 + 1 < 2 * 21 ^ 2 * 21 + 1 := by
  have h271 : Nat.Prime 271 := by norm_num
  have hadm : IsAdmissiblePair 3 45 :=
    isAdmissiblePair_iff.mpr ⟨by decide, by decide, h271.isPrimePow⟩
  have hagr : IsAgreeablePair 3 45 := isAgreeablePair_iff.mpr
    ⟨hadm, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have ho3 : oddPart 3 = 3 := oddPart_eq_self_of_odd (by decide)
  have ho45 : oddPart 45 = 45 := oddPart_eq_self_of_odd (by decide)
  have hrad3 : UniqueFactorizationMonoid.radical (3 : ℕ) = 3 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors (by decide), Finset.prod_singleton]
  have hrad45 : UniqueFactorizationMonoid.radical (45 : ℕ) = 15 := by
    rw [Nat.radical_eq_prod_primeFactors]
    have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by decide
    rw [h45, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 3 (by decide), Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide)]
    decide
  have hnotopt : ¬ IsOptimalPair 3 45 := by
    intro hopt
    have hndvd := (isOptimalPair_iff.mp hopt).2.1
    rw [ho3, ho45, hrad3] at hndvd
    exact hndvd (by decide)
  have hnotform : ¬ ∃ a b ν ρ : ℕ, Odd ν ∧ Odd ρ ∧ 2 ≤ ν.primeFactors.card ∧
      UniqueFactorizationMonoid.radical ρ = UniqueFactorizationMonoid.radical ν ∧
      ((3 = 2 ^ a * ν * ρ ∧ 45 = 2 ^ b * ν) ∨ (45 = 2 ^ a * ν * ρ ∧ 3 = 2 ^ b * ν)) := by
    rintro ⟨a, b, ν, ρ, _, _, hpf, _, ⟨h3, _⟩ | ⟨_, h3⟩⟩
    · have hν_dvd3 : ν ∣ 3 := ⟨2 ^ a * ρ, by linarith⟩
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd ν hν_dvd3 with rfl | rfl
      · simp at hpf
      · rw [Nat.Prime.primeFactors (by decide)] at hpf
        simp at hpf
    · have hν_dvd3 : ν ∣ 3 := ⟨2 ^ b, by linarith⟩
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd ν hν_dvd3 with rfl | rfl
      · simp at hpf
      · rw [Nat.Prime.primeFactors (by decide)] at hpf
        simp at hpf
  exact ⟨hagr, hnotopt, by rw [hrad3, hrad45]; decide, hnotform, by decide⟩

/-- Sharp characterization of agreeable non-optimal pairs (repairing `main.tex:600-601`): an
admissible pair `(m, n)` is agreeable and non-optimal if and only if, up to swapping `m` and `n`,
`m = 2^β * ν` and `n = 2^α * ν * ρ` where `ν, ρ` are odd, `1 < ν`,
`UniqueFactorizationMonoid.radical ν ∣ ρ`, and `ν * ρ` has at least two distinct prime factors. -/
theorem isAgreeable_not_isOptimal_iff {m n : ℕ} (hadm : IsAdmissiblePair m n) :
    (IsAgreeablePair m n ∧ ¬ IsOptimalPair m n) ↔
      ∃ a b ν ρ : ℕ, Odd ν ∧ Odd ρ ∧ 1 < ν ∧
        UniqueFactorizationMonoid.radical ν ∣ ρ ∧ 2 ≤ (ν * ρ).primeFactors.card ∧
        ((m = 2 ^ b * ν ∧ n = 2 ^ a * ν * ρ) ∨ (n = 2 ^ b * ν ∧ m = 2 ^ a * ν * ρ)) := by
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
  have hmo_pos : 0 < oddPart m := oddPart_pos (by omega)
  have hno_pos : 0 < oddPart n := oddPart_pos (by omega)
  have hmo_odd : Odd (oddPart m) := odd_oddPart (by omega)
  have hno_odd : Odd (oddPart n) := odd_oddPart (by omega)
  constructor
  · rintro ⟨hagr, hnotopt⟩
    have hdisj : oddPart m * UniqueFactorizationMonoid.radical (oddPart m) ∣ oddPart n ∨
        oddPart n * UniqueFactorizationMonoid.radical (oddPart n) ∣ oddPart m := by
      by_contra hboth
      push Not at hboth
      exact hnotopt (isOptimalPair_iff.mpr ⟨hagr, hboth.1, hboth.2⟩)
    rcases isAgreeablePair_iff.mp hagr with ⟨_, p, q, hp, hq, hop, hoq, hpq, hpm, hqn⟩
    have hpm_o : p ∣ oddPart m := (dvd_oddPart_iff hop).mpr hpm
    have hqn_o : q ∣ oddPart n := (dvd_oddPart_iff hoq).mpr hqn
    rcases hdisj with hdvd | hdvd
    · rcases hdvd with ⟨k, hk⟩
      let ν := oddPart m
      let ρ := UniqueFactorizationMonoid.radical ν * k
      have hno_eq : oddPart n = ν * ρ := by simp only [ν, ρ]; linarith
      have hρ_odd : Odd ρ := hno_odd.of_dvd_nat ⟨ν, by linarith⟩
      have hν_gt : 1 < ν := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hmo_pos hpm_o)
      have hpf2 : 2 ≤ (ν * ρ).primeFactors.card := by
        have hp_mem : p ∈ (ν * ρ).primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨hp, hno_eq ▸ dvd_trans hpm_o (by rw [hno_eq]; exact dvd_mul_right ν ρ),
              by rw [← hno_eq]; omega⟩
        have hq_mem : q ∈ (ν * ρ).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq, hno_eq ▸ hqn_o, by rw [← hno_eq]; omega⟩
        have hsub : ({p, q} : Finset ℕ) ⊆ (ν * ρ).primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : #({p, q} : Finset ℕ) = 2 := Finset.card_pair hpq
        exact hcard2 ▸ Finset.card_le_card hsub
      refine ⟨n.factorization 2, m.factorization 2, ν, ρ, hmo_odd, hρ_odd, hν_gt,
        dvd_mul_right _ _, hpf2, Or.inl ⟨?_, ?_⟩⟩
      · dsimp only [ν]; rw [oddPart_def]; exact (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
      · calc
          n = 2 ^ n.factorization 2 * oddPart n := by
            rw [oddPart_def]; exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
          _ = 2 ^ n.factorization 2 * (ν * ρ) := by rw [hno_eq]
          _ = 2 ^ n.factorization 2 * ν * ρ := (mul_assoc _ _ _).symm
    · rcases hdvd with ⟨k, hk⟩
      let ν := oddPart n
      let ρ := UniqueFactorizationMonoid.radical ν * k
      have hmo_eq : oddPart m = ν * ρ := by simp only [ν, ρ]; linarith
      have hρ_odd : Odd ρ := hmo_odd.of_dvd_nat ⟨ν, by linarith⟩
      have hν_gt : 1 < ν := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hno_pos hqn_o)
      have hpf2 : 2 ≤ (ν * ρ).primeFactors.card := by
        have hp_mem : p ∈ (ν * ρ).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hmo_eq ▸ hpm_o, by rw [← hmo_eq]; omega⟩
        have hq_mem : q ∈ (ν * ρ).primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨hq, hmo_eq ▸ dvd_trans hqn_o (by rw [hmo_eq]; exact dvd_mul_right ν ρ),
              by rw [← hmo_eq]; omega⟩
        have hsub : ({p, q} : Finset ℕ) ⊆ (ν * ρ).primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : #({p, q} : Finset ℕ) = 2 := Finset.card_pair hpq
        exact hcard2 ▸ Finset.card_le_card hsub
      refine ⟨m.factorization 2, n.factorization 2, ν, ρ, hno_odd, hρ_odd, hν_gt,
        dvd_mul_right _ _, hpf2, Or.inr ⟨?_, ?_⟩⟩
      · dsimp only [ν]; rw [oddPart_def]; exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
      · calc
          m = 2 ^ m.factorization 2 * oddPart m := by
            rw [oddPart_def]; exact (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
          _ = 2 ^ m.factorization 2 * (ν * ρ) := by rw [hmo_eq]
          _ = 2 ^ m.factorization 2 * ν * ρ := (mul_assoc _ _ _).symm
  · rintro ⟨a, b, ν, ρ, hνo, hρo, hν_gt, hrad, hpf2, ⟨hm_eq, hn_eq⟩ | ⟨hn_eq, hm_eq⟩⟩
    · obtain ⟨p, hp, hpν⟩ := Nat.exists_prime_and_dvd hν_gt.ne'
      have hop : Odd p := hνo.of_dvd_nat hpν
      have hex_q : ∃ q ∈ (ν * ρ).primeFactors, q ≠ p := by
        by_contra hall
        push Not at hall
        have hsub : (ν * ρ).primeFactors ⊆ {p} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        have hle : (ν * ρ).primeFactors.card ≤ 1 := Finset.card_le_card hsub
        omega
      rcases hex_q with ⟨q, hq_mem, hqp⟩
      have hq := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq_mem
      have hoq : Odd q := (hνo.mul hρo).of_dvd_nat hq_dvd
      have hpm : p ∣ m := hm_eq ▸ dvd_mul_of_dvd_right hpν _
      have hqn : q ∣ n := hn_eq ▸ by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right hq_dvd _
      have hagr : IsAgreeablePair m n :=
        isAgreeablePair_iff.mpr ⟨hadm, p, q, hp, hq, hop, hoq, hqp.symm, hpm, hqn⟩
      have hmo : oddPart m = ν := by
        rw [hm_eq, oddPart_two_pow_mul, oddPart_eq_self_of_odd hνo]
      have hno : oddPart n = ν * ρ := by
        rw [hn_eq, mul_assoc, oddPart_two_pow_mul, oddPart_eq_self_of_odd (hνo.mul hρo)]
      have hnotopt : ¬ IsOptimalPair m n := by
        intro hopt
        have hndvd := (isOptimalPair_iff.mp hopt).2.1
        rw [hmo, hno] at hndvd
        exact hndvd (mul_dvd_mul_left ν hrad)
      exact ⟨hagr, hnotopt⟩
    · obtain ⟨q, hq, hqν⟩ := Nat.exists_prime_and_dvd hν_gt.ne'
      have hoq : Odd q := hνo.of_dvd_nat hqν
      have hex_p : ∃ p ∈ (ν * ρ).primeFactors, p ≠ q := by
        by_contra hall
        push Not at hall
        have hsub : (ν * ρ).primeFactors ⊆ {q} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        have hle : (ν * ρ).primeFactors.card ≤ 1 := Finset.card_le_card hsub
        omega
      rcases hex_p with ⟨p, hp_mem, hpq⟩
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
      have hop : Odd p := (hνo.mul hρo).of_dvd_nat hp_dvd
      have hqn : q ∣ n := hn_eq ▸ dvd_mul_of_dvd_right hqν _
      have hpm : p ∣ m := hm_eq ▸ by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right hp_dvd _
      have hagr : IsAgreeablePair m n :=
        isAgreeablePair_iff.mpr ⟨hadm, p, q, hp, hq, hop, hoq, hpq, hpm, hqn⟩
      have hno : oddPart n = ν := by
        rw [hn_eq, oddPart_two_pow_mul, oddPart_eq_self_of_odd hνo]
      have hmo : oddPart m = ν * ρ := by
        rw [hm_eq, mul_assoc, oddPart_two_pow_mul, oddPart_eq_self_of_odd (hνo.mul hρo)]
      have hnotopt : ¬ IsOptimalPair m n := by
        intro hopt
        have hndvd := (isOptimalPair_iff.mp hopt).2.2
        rw [hmo, hno] at hndvd
        exact hndvd (mul_dvd_mul_left ν hrad)
      exact ⟨hagr, hnotopt⟩

/-- Helper: under the sharp characterization of agreeable non-optimal pairs, `135 ≤ ν * (ν * ρ)`. -/
private lemma prod_ge_135_of_agreeable_nonoptimal {ν ρ : ℕ} (hνo : Odd ν) (hρo : Odd ρ)
    (hν_gt : 1 < ν) (hrad : UniqueFactorizationMonoid.radical ν ∣ ρ)
    (hpf2 : 2 ≤ (ν * ρ).primeFactors.card) :
    135 ≤ ν * (ν * ρ) := by
  have hrad_le : UniqueFactorizationMonoid.radical ν ≤ ρ :=
    Nat.le_of_dvd (by rcases hρo with ⟨k, rfl⟩; omega) hrad
  by_cases hν3 : ν = 3
  · subst hν3
    have hrad3 : UniqueFactorizationMonoid.radical (3 : ℕ) = 3 := by
      rw [Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors (by decide),
        Finset.prod_singleton]
    rw [hrad3] at hrad
    have hex_q : ∃ q ∈ (3 * ρ).primeFactors, q ≠ 3 := by
      by_contra hall
      push Not at hall
      have hsub : (3 * ρ).primeFactors ⊆ {3} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
      have hle : (3 * ρ).primeFactors.card ≤ 1 := Finset.card_le_card hsub
      omega
    rcases hex_q with ⟨q, hq_mem, hq3⟩
    have hq := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_ρ : q ∣ ρ :=
      ((Nat.coprime_primes hq (by decide : Nat.Prime 3)).mpr hq3).dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_primeFactors hq_mem)
    have hq_ge5 : 5 ≤ q := by
      have := hq.two_le
      rcases hρo.of_dvd_nat hq_dvd_ρ with ⟨k, rfl⟩
      omega
    have h3q_dvd : 3 * q ∣ ρ :=
      ((Nat.coprime_primes (by decide) hq).mpr hq3.symm).mul_dvd_of_dvd_of_dvd hrad hq_dvd_ρ
    have hρ_ge15 : 15 ≤ ρ := le_trans (by omega : 15 ≤ 3 * q)
      (Nat.le_of_dvd (by rcases hρo with ⟨k, rfl⟩; omega) h3q_dvd)
    omega
  · by_cases hν5 : ν = 5
    · subst hν5
      have hrad5 : UniqueFactorizationMonoid.radical (5 : ℕ) = 5 := by
        rw [Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors (by decide),
          Finset.prod_singleton]
      rw [hrad5] at hrad
      have hex_q : ∃ q ∈ (5 * ρ).primeFactors, q ≠ 5 := by
        by_contra hall
        push Not at hall
        have hsub : (5 * ρ).primeFactors ⊆ {5} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        have hle : (5 * ρ).primeFactors.card ≤ 1 := Finset.card_le_card hsub
        omega
      rcases hex_q with ⟨q, hq_mem, hq5⟩
      have hq := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_ρ : q ∣ ρ :=
        ((Nat.coprime_primes hq (by decide : Nat.Prime 5)).mpr hq5).dvd_of_dvd_mul_left
          (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_ge3 : 3 ≤ q := by
        have := hq.two_le
        rcases hρo.of_dvd_nat hq_dvd_ρ with ⟨k, rfl⟩
        omega
      have h5q_dvd : 5 * q ∣ ρ :=
        ((Nat.coprime_primes (by decide) hq).mpr hq5.symm).mul_dvd_of_dvd_of_dvd hrad hq_dvd_ρ
      have hρ_ge15 : 15 ≤ ρ := le_trans (by omega : 15 ≤ 5 * q)
        (Nat.le_of_dvd (by rcases hρo with ⟨k, rfl⟩; omega) h5q_dvd)
      omega
    · have hν_ge7 : 7 ≤ ν := by
        rcases hνo with ⟨k, rfl⟩
        omega
      have hrad_ge3 : 3 ≤ UniqueFactorizationMonoid.radical ν := by
        obtain ⟨p, hp, hpν⟩ := Nat.exists_prime_and_dvd hν_gt.ne'
        have hp_ge3 : 3 ≤ p := by
          have := hp.two_le
          rcases hνo.of_dvd_nat hpν with ⟨k, rfl⟩
          omega
        have hp_dvd_rad : p ∣ UniqueFactorizationMonoid.radical ν := by
          rw [Nat.radical_eq_prod_primeFactors]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpν, by omega⟩)
        exact le_trans hp_ge3 (Nat.le_of_dvd (Nat.radical_pos ν) hp_dvd_rad)
      have hρ_ge3 : 3 ≤ ρ := le_trans hrad_ge3 hrad_le
      calc
        135 ≤ 7 * (7 * 3) := by decide
        _ ≤ ν * (ν * ρ) := Nat.mul_le_mul hν_ge7 (Nat.mul_le_mul hν_ge7 hρ_ge3)

/-- `(3, 45)` attains the exact minimum field order `2mn + 1 = 271` among all agreeable non-optimal
pairs. -/
theorem three_45_minimizes_field_order_among_agreeable_nonoptimal {m n : ℕ}
    (hagr : IsAgreeablePair m n) (hnotopt : ¬ IsOptimalPair m n) :
    2 * 3 * 45 + 1 ≤ 2 * m * n + 1 := by
  have hadm := (isAgreeablePair_iff.mp hagr).1
  rcases (isAgreeable_not_isOptimal_iff hadm).mp ⟨hagr, hnotopt⟩ with
    ⟨a, b, ν, ρ, hνo, hρo, hν_gt, hrad, hpf2, ⟨hm_eq, hn_eq⟩ | ⟨hn_eq, hm_eq⟩⟩
  · have h135 := prod_ge_135_of_agreeable_nonoptimal hνo hρo hν_gt hrad hpf2
    have hmn : ν * (ν * ρ) ≤ m * n := by
      rw [hm_eq, hn_eq]
      calc
        ν * (ν * ρ) = (1 * ν) * (1 * ν * ρ) := by ring
        _ ≤ (2 ^ b * ν) * (2 ^ a * ν * ρ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right ν Nat.one_le_two_pow)
            (Nat.mul_le_mul_right ρ (Nat.mul_le_mul_right ν Nat.one_le_two_pow))
    rw [mul_assoc 2 m n]
    omega
  · have h135 := prod_ge_135_of_agreeable_nonoptimal hνo hρo hν_gt hrad hpf2
    have hmn : ν * (ν * ρ) ≤ m * n := by
      rw [hm_eq, hn_eq]
      calc
        ν * (ν * ρ) = (1 * ν * ρ) * (1 * ν) := by ring
        _ ≤ (2 ^ a * ν * ρ) * (2 ^ b * ν) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right ρ (Nat.mul_le_mul_right ν Nat.one_le_two_pow))
            (Nat.mul_le_mul_right ν Nat.one_le_two_pow)
    rw [mul_assoc 2 m n]
    omega

/-- Verification of the remark (`main.tex:602-603`): `(15^2, 15)` is not admissible since
$2 \cdot 15^3 + 1 = 43 \cdot 157$. -/
theorem not_isAdmissiblePair_225_15 : ¬ IsAdmissiblePair (15 ^ 2) 15 := by
  intro hadm
  rcases (isAdmissiblePair_iff.mp hadm).2.2 with ⟨p, k, hp, _, hpk⟩
  have hval : 2 * 15 ^ 2 * 15 + 1 = 43 * 157 := by decide
  rw [hval] at hpk
  have h43 : 43 ∣ p :=
    (by decide : Nat.Prime 43).dvd_of_dvd_pow ⟨157, by linarith⟩
  have h157 : 157 ∣ p :=
    (by decide : Nat.Prime 157).dvd_of_dvd_pow ⟨43, by linarith⟩
  have hp43 : p = 43 :=
    (hp.nat_prime.eq_one_or_self_of_dvd 43 h43).resolve_left (by decide) |>.symm
  rw [hp43] at h157
  exact absurd h157 (by decide)

end MainResults

end Papers.arxiv_2210_16672
