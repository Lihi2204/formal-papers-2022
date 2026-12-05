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

public import Papers.arxiv_2210_16672.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cyclotomy and Multiplicative-Group Preliminaries

Formalizes Section 2 of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`, `main.tex:218-256`):

- Cyclotomic subgroups $C^e \le \mathbb{F}_q^*$ of index $e$ (`cyclotomicSubgroup`), cyclotomic
  classes $C^e_i = r^i C^e$ (`cyclotomicClassUnits`, `cyclotomicClass`), and their basic identities
  $C^e_i = C^e_j \iff i \equiv j \pmod{e}$ and $C^e_i \cdot C^e_j = C^e_{i+j}$.
- Uniqueness of subgroups of a given order in $\mathbb{F}_q^*$ and subgroup inclusion via order
  divisibility.
- **Lemma 2.1** (, `main.tex:230-240`):
  - `(i)` Every union of cosets of a non-trivial subgroup of $\mathbb{F}_q^*$ is zero-sum
    (`lemma_2_1_i`).
  - `(ii)` If $q = 2ed + 1$ with $d$ odd, then $-1 \in C^{2e}_e$ (`lemma_2_1_ii_neg_one`) and
    $\bigcup_{i=0}^{e-1} C^{2e}_i$ is a half-set of $\mathbb{F}_q$ (`lemma_2_1_ii_halfSet`).
  - `(ii)'` In particular, if $q = 2d + 1$ with $d$ odd, then $-1 \in C^2_1$ and $C^2$ is a
    half-set of $\mathbb{F}_q$ (`lemma_2_1_ii_prime_neg_one`, `lemma_2_1_ii_prime_halfSet`).
  - `(iii)` The product of two subgroups of $\mathbb{F}_q^*$ of orders $s$ and $t$ is the subgroup
    of $\mathbb{F}_q^*$ of order $\mathrm{lcm}(s,t)$ (`lemma_2_1_iii`).
- **Proposition 2.2** (, `main.tex:244-256`): If $q = de + 1$ and
  $X \subseteq \mathbb{F}_q^*$, then $d \mid |\mathrm{Stab}_{\mathbb{F}_q^*}(X)|$ if and only if
  $X$ is a union of cosets of $C^e$ (`proposition_2_2_stabilizer`), together with the divisibility
  $|\mathrm{Stab}_{\mathbb{F}_q^*}(X)| \mid |X|$.
-/

public section

namespace Papers.arxiv_2210_16672

open Finset
open scoped Pointwise

/-- The canonical embedding `Fqˣ ↪ Fq` given by `Units.val`. -/
def unitsValEmbedding (Fq : Type*) [Field Fq] : Fqˣ ↪ Fq :=
  ⟨Units.val, Units.val_injective⟩

section UnitsToField

variable {Fq : Type*} [Field Fq]

/-- Embed a finite set of units `X : Finset Fqˣ` into `Finset Fq` via `Units.val`. -/
def unitsToField (X : Finset Fqˣ) : Finset Fq :=
  X.map (unitsValEmbedding Fq)

/-- Definitional unfolding of `unitsToField`. -/
lemma unitsToField_def (X : Finset Fqˣ) :
    unitsToField X = X.map (unitsValEmbedding Fq) := by
  rfl

/-- Membership in `unitsToField X`. -/
@[simp]
lemma mem_unitsToField_iff {X : Finset Fqˣ} {x : Fq} :
    x ∈ unitsToField X ↔ ∃ u ∈ X, (u : Fq) = x := by
  simp [unitsToField, unitsValEmbedding]

/-- Cardinality of `unitsToField X`. -/
@[simp]
lemma card_unitsToField (X : Finset Fqˣ) : #(unitsToField X) = #X := by
  simp [unitsToField]

/-- `0` is never in `unitsToField X`. -/
lemma zero_notMem_unitsToField (X : Finset Fqˣ) : (0 : Fq) ∉ unitsToField X := by
  intro h
  rcases mem_unitsToField_iff.mp h with ⟨u, _, hu⟩
  exact u.ne_zero hu

/-- Sum over `unitsToField X`. -/
lemma sum_unitsToField (X : Finset Fqˣ) :
    ∑ x ∈ unitsToField X, x = ∑ u ∈ X, (u : Fq) := by
  simp [unitsToField, unitsValEmbedding]

/-- `unitsToField` commutes with pointwise multiplication. -/
lemma unitsToField_mul [DecidableEq Fq] (X Y : Finset Fqˣ) :
    unitsToField (X * Y) = unitsToField X * unitsToField Y := by
  ext z
  simp only [mem_unitsToField_iff, Finset.mem_mul]
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨(x : Fq), ⟨x, hx, rfl⟩, (y : Fq), ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

/-- `unitsToField` distributes over `biUnion`. -/
lemma unitsToField_biUnion [DecidableEq Fq] {ι : Type*} (s : Finset ι) (f : ι → Finset Fqˣ) :
    unitsToField (s.biUnion f) = s.biUnion (fun i ↦ unitsToField (f i)) := by
  ext z
  simp only [mem_unitsToField_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, ⟨i, hi, hu⟩, rfl⟩
    exact ⟨i, hi, u, hu, rfl⟩
  · rintro ⟨i, hi, u, hu, rfl⟩
    exact ⟨u, ⟨i, hi, hu⟩, rfl⟩

end UnitsToField

/-- `Nat.card Fqˣ = Fintype.card Fq - 1`. -/
lemma natCard_units_eq (Fq : Type*) [Field Fq] [Fintype Fq] :
    Nat.card Fqˣ = Fintype.card Fq - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

/-- The cyclotomic subgroup $C^e \le \mathbb{F}_q^*$ of index $e$ (`main.tex:221-222`), defined
canonically as the subgroup of $e$-th powers in $\mathbb{F}_q^*$. -/
def cyclotomicSubgroup (Fq : Type*) [Field Fq] (e : ℕ) : Subgroup Fqˣ :=
  (powMonoidHom e : Fqˣ →* Fqˣ).range

/-- Definitional unfolding of `cyclotomicSubgroup`. -/
lemma cyclotomicSubgroup_def (Fq : Type*) [Field Fq] (e : ℕ) :
    cyclotomicSubgroup Fq e = (powMonoidHom e : Fqˣ →* Fqˣ).range := by
  rfl

section CyclicSubgroups

variable {Fq : Type*} [Field Fq]

/-- Every subgroup `H : Subgroup Fqˣ` of order `d` consists precisely of the `d`-th roots of unity
in `Fqˣ`. -/
theorem mem_subgroup_iff_pow_eq_one [Finite Fq] {H : Subgroup Fqˣ} :
    ∀ u : Fqˣ, u ∈ H ↔ u ^ Nat.card H = 1 := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hsub : Finset.univ.filter (· ∈ H) ⊆
      Finset.univ.filter (fun u : Fqˣ ↦ u ^ Nat.card H = 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ u, ?_⟩
    have hpow : (⟨u, hu.2⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card] at hpow
    exact congr_arg Subtype.val hpow
  have hcard_le : #(Finset.univ.filter (fun u : Fqˣ ↦ u ^ Nat.card H = 1)) ≤ Nat.card H :=
    IsCyclic.card_pow_eq_one_le hpos
  have hcard_H : #(Finset.univ.filter (· ∈ H)) = Nat.card H := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have heq : Finset.univ.filter (· ∈ H) =
      Finset.univ.filter (fun u : Fqˣ ↦ u ^ Nat.card H = 1) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro u
  have hmem := Finset.ext_iff.mp heq u
  simpa using hmem

/-- Two subgroups of `Fqˣ` with the same order are equal. -/
theorem subgroup_eq_of_natCard_eq [Finite Fq] {H K : Subgroup Fqˣ}
    (h : Nat.card H = Nat.card K) : H = K := by
  ext u
  rw [mem_subgroup_iff_pow_eq_one, mem_subgroup_iff_pow_eq_one, h]

/-- In `Fqˣ`, subgroup inclusion `H ≤ K` is equivalent to divisibility of orders
`Nat.card H ∣ Nat.card K`. -/
theorem subgroup_le_iff_natCard_dvd [Finite Fq] {H K : Subgroup Fqˣ} :
    H ≤ K ↔ Nat.card H ∣ Nat.card K := by
  constructor
  · intro hle
    exact Subgroup.card_dvd_of_le hle
  · intro hdvd u hu
    rw [mem_subgroup_iff_pow_eq_one] at hu ⊢
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hu, one_pow]

/-- Membership in `cyclotomicSubgroup Fq e`. -/
@[simp]
lemma mem_cyclotomicSubgroup_iff {e : ℕ} {u : Fqˣ} :
    u ∈ cyclotomicSubgroup Fq e ↔ ∃ x : Fqˣ, x ^ e = u := by
  simp [cyclotomicSubgroup, MonoidHom.mem_range, powMonoidHom_apply]

/-- For any primitive element `r : Fqˣ` (i.e. `Subgroup.zpowers r = ⊤`), the cyclotomic subgroup
`C^e` equals `Subgroup.zpowers (r ^ e)` (`main.tex:222-223`). -/
theorem cyclotomicSubgroup_eq_zpowers {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) (e : ℕ) :
    cyclotomicSubgroup Fq e = Subgroup.zpowers (r ^ e) := by
  ext u
  rw [mem_cyclotomicSubgroup_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ Subgroup.zpowers r := by rw [hr]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    exact ⟨k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨r ^ k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩

/-- When `Fintype.card Fq = d * e + 1`, the cyclotomic subgroup `C^e` has order `d`
(`main.tex:220-222`). -/
theorem natCard_cyclotomicSubgroup [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1) :
    Nat.card (cyclotomicSubgroup Fq e) = d := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fqˣ)
  rw [cyclotomicSubgroup_eq_zpowers hr e, Nat.card_zpowers, orderOf_pow]
  have hord : orderOf r = d * e := by
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq]
    omega
  rw [hord]
  have hpos : 0 < d * e := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    omega
  have he : 0 < e := Nat.pos_of_mul_pos_left hpos
  rw [Nat.gcd_mul_left_left, Nat.mul_div_cancel _ he]

/-- When `Fintype.card Fq = d * e + 1`, the cyclotomic subgroup `C^e` has index `e`
(`main.tex:221-222`). -/
theorem index_cyclotomicSubgroup [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1) :
    (cyclotomicSubgroup Fq e).index = e := by
  have hmul := (cyclotomicSubgroup Fq e).index_mul_card
  rw [natCard_cyclotomicSubgroup hq, natCard_units_eq, hq] at hmul
  have hpos : 0 < d * e := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    omega
  have hd : 0 < d := Nat.pos_of_mul_pos_right hpos
  have hmul' : (cyclotomicSubgroup Fq e).index * d = e * d := by
    have : d * e + 1 - 1 = e * d := by ring_nf; omega
    omega
  exact Nat.eq_of_mul_eq_mul_right hd hmul'

/-- When `Fintype.card Fq = d * e + 1`, any subgroup `H : Subgroup Fqˣ` of order `d` equals
`cyclotomicSubgroup Fq e`. -/
theorem subgroup_eq_cyclotomicSubgroup_of_natCard [Fintype Fq] {d e : ℕ}
    (hq : Fintype.card Fq = d * e + 1) {H : Subgroup Fqˣ} (hH : Nat.card H = d) :
    H = cyclotomicSubgroup Fq e :=
  subgroup_eq_of_natCard_eq (hH.trans (natCard_cyclotomicSubgroup hq).symm)

/-- When `Fintype.card Fq = d * e + 1`, membership in `cyclotomicSubgroup Fq e` is equivalent to
`u ^ d = 1`. -/
theorem mem_cyclotomicSubgroup_iff_pow_eq_one [Fintype Fq] {d e : ℕ}
    (hq : Fintype.card Fq = d * e + 1) (u : Fqˣ) :
    u ∈ cyclotomicSubgroup Fq e ↔ u ^ d = 1 := by
  rw [mem_subgroup_iff_pow_eq_one, natCard_cyclotomicSubgroup hq]

/-- For a primitive element `r` of `Fqˣ` and `Fintype.card Fq = d * e + 1`, `r ^ k ∈ C^e` if and
only if `e ∣ k`. -/
theorem pow_mem_cyclotomicSubgroup_iff [Fintype Fq] {d e : ℕ}
    (hq : Fintype.card Fq = d * e + 1) {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) (k : ℕ) :
    r ^ k ∈ cyclotomicSubgroup Fq e ↔ e ∣ k := by
  have hord : orderOf r = d * e := by
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq]
    omega
  have hpos : 0 < d * e := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    omega
  have hd : 0 < d := Nat.pos_of_mul_pos_right hpos
  rw [mem_cyclotomicSubgroup_iff_pow_eq_one hq, ← pow_mul, orderOf_dvd_iff_pow_eq_one.symm, hord]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : k * d = (e * t) * d := by linarith
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ring⟩

/-- The finite set of units in the cyclotomic coset $C^e_i = r^i C^e \subseteq \mathbb{F}_q^*$
(`main.tex:222-225`). -/
noncomputable def cyclotomicClassUnits [Finite Fq] (r : Fqˣ) (e i : ℕ) : Finset Fqˣ :=
  let _ : DecidableEq Fqˣ := Classical.decEq Fqˣ
  let _ : DecidablePred (· ∈ cyclotomicSubgroup Fq e) := Classical.decPred _
  let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
  (Finset.univ.filter (· ∈ cyclotomicSubgroup Fq e)).image (fun u ↦ r ^ i * u)

/-- Membership in `cyclotomicClassUnits r e i`. -/
@[simp]
lemma mem_cyclotomicClassUnits_iff [Finite Fq] {r : Fqˣ} {e i : ℕ} {x : Fqˣ} :
    x ∈ cyclotomicClassUnits r e i ↔ ∃ u ∈ cyclotomicSubgroup Fq e, r ^ i * u = x := by
  classical
  simp only [cyclotomicClassUnits, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Alternative membership criterion: `x ∈ C^e_i` iff `(r ^ i)⁻¹ * x ∈ C^e`. -/
lemma mem_cyclotomicClassUnits_iff_inv_mul [Finite Fq] {r : Fqˣ} {e i : ℕ} {x : Fqˣ} :
    x ∈ cyclotomicClassUnits r e i ↔ (r ^ i)⁻¹ * x ∈ cyclotomicSubgroup Fq e := by
  rw [mem_cyclotomicClassUnits_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro h
    exact ⟨(r ^ i)⁻¹ * x, h, by simp⟩

/-- The cyclotomic class $C^e_i$ embedded as a finite subset of $\mathbb{F}_q$ (`main.tex:224`). -/
noncomputable def cyclotomicClass [Finite Fq] (r : Fqˣ) (e i : ℕ) : Finset Fq :=
  unitsToField (cyclotomicClassUnits r e i)

/-- Membership in `cyclotomicClass r e i`. -/
@[simp]
lemma mem_cyclotomicClass_iff [Finite Fq] {r : Fqˣ} {e i : ℕ} {x : Fq} :
    x ∈ cyclotomicClass r e i ↔ ∃ u ∈ cyclotomicClassUnits r e i, (u : Fq) = x :=
  mem_unitsToField_iff

/-- Cardinality of `cyclotomicClassUnits r e i` when `Fintype.card Fq = d * e + 1`. -/
theorem card_cyclotomicClassUnits [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1)
    (r : Fqˣ) (i : ℕ) : #(cyclotomicClassUnits r e i) = d := by
  classical
  have heq : cyclotomicClassUnits r e i =
      (Finset.univ.filter (· ∈ cyclotomicSubgroup Fq e)).image (fun u ↦ r ^ i * u) := by
    ext x
    simp only [mem_cyclotomicClassUnits_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective (r ^ i)),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_cyclotomicSubgroup hq]

/-- `C^e_0` is the underlying finset of `C^e`. -/
lemma mem_cyclotomicClassUnits_zero_iff [Finite Fq] {r : Fqˣ} {e : ℕ} {x : Fqˣ} :
    x ∈ cyclotomicClassUnits r e 0 ↔ x ∈ cyclotomicSubgroup Fq e := by
  simp

/-- Equality of cyclotomic classes: $C^e_i = C^e_j \iff i \equiv j \pmod{e}$ (`main.tex:226`). -/
theorem cyclotomicClassUnits_eq_iff [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) (i j : ℕ) :
    cyclotomicClassUnits r e i = cyclotomicClassUnits r e j ↔ i ≡ j [MOD e] := by
  have hmem : ∀ a b : ℕ, cyclotomicClassUnits r e a = cyclotomicClassUnits r e b →
      r ^ a ∈ cyclotomicClassUnits r e b := by
    intro a b hab
    rw [← hab, mem_cyclotomicClassUnits_iff]
    exact ⟨1, (cyclotomicSubgroup Fq e).one_mem, mul_one _⟩
  have hsub : ∀ a b : ℕ, a ≤ b → (r ^ b ∈ cyclotomicClassUnits r e a ↔ e ∣ b - a) := by
    intro a b hab
    rw [mem_cyclotomicClassUnits_iff_inv_mul]
    have hpow : (r ^ a)⁻¹ * r ^ b = r ^ (b - a) := by
      have : r ^ b = r ^ a * r ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
      rw [this, inv_mul_cancel_left]
    rw [hpow]
    exact pow_mem_cyclotomicSubgroup_iff hq hr (b - a)
  constructor
  · intro hij
    rcases le_total i j with hle | hle
    · have h := (hsub i j hle).mp (hmem j i hij.symm)
      exact (Nat.modEq_iff_dvd' hle).mpr h
    · have h := (hsub j i hle).mp (hmem i j hij)
      exact ((Nat.modEq_iff_dvd' hle).mpr h).symm
  · intro hmod
    have hmem_ij : (r ^ i)⁻¹ * r ^ j ∈ cyclotomicSubgroup Fq e := by
      rcases le_total i j with hle | hle
      · have hdvd : e ∣ j - i := (Nat.modEq_iff_dvd' hle).mp hmod
        exact mem_cyclotomicClassUnits_iff_inv_mul.mp ((hsub i j hle).mpr hdvd)
      · have hdvd : e ∣ i - j := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        have hinv : (r ^ j)⁻¹ * r ^ i ∈ cyclotomicSubgroup Fq e :=
          mem_cyclotomicClassUnits_iff_inv_mul.mp ((hsub j i hle).mpr hdvd)
        have hinv' := (cyclotomicSubgroup Fq e).inv_mem hinv
        simpa [mul_inv_rev] using hinv'
    ext x
    simp only [mem_cyclotomicClassUnits_iff_inv_mul]
    constructor
    · intro hx
      have hprod := (cyclotomicSubgroup Fq e).mul_mem
        ((cyclotomicSubgroup Fq e).inv_mem hmem_ij) hx
      simpa [mul_assoc, mul_inv_rev] using hprod
    · intro hx
      have hprod := (cyclotomicSubgroup Fq e).mul_mem hmem_ij hx
      simpa [mul_assoc] using hprod

/-- Cyclotomic classes with distinct residues modulo `e` are disjoint. -/
theorem disjoint_cyclotomicClassUnits [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) {i j : ℕ} (h : ¬ i ≡ j [MOD e]) :
    Disjoint (cyclotomicClassUnits r e i) (cyclotomicClassUnits r e j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  apply h
  rw [← cyclotomicClassUnits_eq_iff hq hr]
  rw [mem_cyclotomicClassUnits_iff_inv_mul] at hxi hxj
  ext y
  simp only [mem_cyclotomicClassUnits_iff_inv_mul]
  have hdiff : (r ^ j)⁻¹ * r ^ i ∈ cyclotomicSubgroup Fq e := by
    have hmul := (cyclotomicSubgroup Fq e).mul_mem hxj ((cyclotomicSubgroup Fq e).inv_mem hxi)
    have heq : (r ^ j)⁻¹ * x * ((r ^ i)⁻¹ * x)⁻¹ = (r ^ j)⁻¹ * r ^ i := by
      group
    rwa [heq] at hmul
  constructor
  · intro hy
    have hmul := (cyclotomicSubgroup Fq e).mul_mem hdiff hy
    simpa [mul_assoc] using hmul
  · intro hy
    have hmul := (cyclotomicSubgroup Fq e).mul_mem ((cyclotomicSubgroup Fq e).inv_mem hdiff) hy
    simpa [mul_assoc, mul_inv_rev] using hmul

/-- Pointwise product of cyclotomic classes: $C^e_i \cdot C^e_j = C^e_{i+j}$ (`main.tex:226`). -/
theorem cyclotomicClassUnits_mul [Finite Fq] [DecidableEq Fq] (r : Fqˣ) (e i j : ℕ) :
    cyclotomicClassUnits r e i * cyclotomicClassUnits r e j =
      cyclotomicClassUnits r e (i + j) := by
  ext x
  simp only [Finset.mem_mul, mem_cyclotomicClassUnits_iff]
  constructor
  · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u * v, (cyclotomicSubgroup Fq e).mul_mem hu hv, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨r ^ i * w, ⟨w, hw, rfl⟩, r ^ j * 1, ⟨1, (cyclotomicSubgroup Fq e).one_mem, rfl⟩, ?_⟩
    rw [pow_add, mul_one, mul_right_comm]

end CyclicSubgroups

section Lemma21AndProp22

variable {Fq : Type*} [Field Fq]

/-- A subset `X : Finset Fqˣ` is a *union of cosets* of a subgroup `H : Subgroup Fqˣ` if `X` is
closed under multiplication by elements of `H` (equivalently, `X` is a union of left cosets
`xH` with `x ∈ X`). -/
def IsUnionOfCosets (H : Subgroup Fqˣ) (X : Finset Fqˣ) : Prop :=
  ∀ x ∈ X, ∀ h ∈ H, x * h ∈ X

/-- Definitional unfolding of `IsUnionOfCosets`. -/
lemma isUnionOfCosets_def (H : Subgroup Fqˣ) (X : Finset Fqˣ) :
    IsUnionOfCosets H X ↔ ∀ x ∈ X, ∀ h ∈ H, x * h ∈ X :=
  Iff.rfl

/-- Simp characterization of `IsUnionOfCosets`. -/
@[simp]
lemma isUnionOfCosets_iff {H : Subgroup Fqˣ} {X : Finset Fqˣ} :
    IsUnionOfCosets H X ↔ ∀ x ∈ X, ∀ h ∈ H, x * h ∈ X :=
  Iff.rfl

/-- `X` is a union of cosets of `H` iff `H` is contained in the `Fqˣ`-stabilizer of `(X : Set Fqˣ)`
under left multiplication. -/
theorem isUnionOfCosets_iff_le_stabilizer (H : Subgroup Fqˣ) (X : Finset Fqˣ) :
    IsUnionOfCosets H X ↔ H ≤ MulAction.stabilizer Fqˣ (X : Set Fqˣ) := by
  constructor
  · intro hU h hh
    change h • (X : Set Fqˣ) = (X : Set Fqˣ)
    ext y
    simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mul_comm]
      exact hU x hx h hh
    · intro hy
      refine ⟨h⁻¹ * y, ?_, by simp⟩
      rw [mul_comm]
      exact hU y hy h⁻¹ (H.inv_mem hh)
  · intro hle x hx h hh
    have hstab : h • (X : Set Fqˣ) = (X : Set Fqˣ) := hle hh
    have hmem : x * h ∈ h • (X : Set Fqˣ) := by
      rw [Set.mem_smul_set]
      exact ⟨x, hx, by simp [mul_comm]⟩
    rwa [hstab, Finset.mem_coe] at hmem

/-- Every cyclotomic class $C^e_i$ is a union of cosets of $C^e$. -/
lemma isUnionOfCosets_cyclotomicClassUnits [Finite Fq] (r : Fqˣ) (e i : ℕ) :
    IsUnionOfCosets (cyclotomicSubgroup Fq e) (cyclotomicClassUnits r e i) := by
  intro x hx h hh
  rw [mem_cyclotomicClassUnits_iff] at hx ⊢
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨u * h, (cyclotomicSubgroup Fq e).mul_mem hu hh, by rw [mul_assoc]⟩

/-- Any indexed union of unions of cosets of `H` is again a union of cosets of `H`. -/
lemma isUnionOfCosets_biUnion [DecidableEq Fq] {ι : Type*} {H : Subgroup Fqˣ}
    (s : Finset ι) (f : ι → Finset Fqˣ) (hf : ∀ i ∈ s, IsUnionOfCosets H (f i)) :
    IsUnionOfCosets H (s.biUnion f) := by
  intro x hx h hh
  rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, hf i hi x hxi h hh⟩

/-- **Lemma 2.1(i)** (, `main.tex:233`): Every union of cosets of a non-trivial
subgroup `H ≠ ⊥` of $\mathbb{F}_q^*$ is zero-sum in $(\mathbb{F}_q, +)$. -/
theorem lemma_2_1_i {H : Subgroup Fqˣ} (hH : H ≠ ⊥) {X : Finset Fqˣ}
    (hX : IsUnionOfCosets H X) :
    IsZeroSumSet (unitsToField X) := by
  have hex : ∃ h : Fqˣ, h ∈ H ∧ h ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hH
    ext u
    simp only [Subgroup.mem_bot]
    exact ⟨fun hu ↦ hall u hu, fun hu ↦ hu ▸ H.one_mem⟩
  rcases hex with ⟨h, hh, hne⟩
  have hsum : (h : Fq) * ∑ u ∈ X, (u : Fq) = ∑ u ∈ X, (u : Fq) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ ↦ h * u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mul_comm]
      exact hX u hu h hh
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      refine ⟨h⁻¹ * v, ?_, by simp⟩
      rw [mul_comm]
      exact hX v hv h⁻¹ (H.inv_mem hh)
    · intro u _
      rfl
  have hzero : ((h : Fq) - 1) * ∑ u ∈ X, (u : Fq) = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  have hsub_ne : (h : Fq) - 1 ≠ 0 := by
    intro h0
    apply hne
    exact Units.ext (sub_eq_zero.mp h0)
  rw [isZeroSumSet_iff, sum_unitsToField]
  exact (mul_eq_zero.mp hzero).resolve_left hsub_ne

/-- Helper: when `Fintype.card Fq = 2 * m + 1`, the element `r ^ m` for a primitive element `r`
equals `-1 : Fqˣ`. -/
private lemma pow_half_eq_neg_one [Fintype Fq] {m : ℕ} (hq : Fintype.card Fq = 2 * m + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    r ^ m = (-1 : Fqˣ) := by
  have hord : orderOf r = 2 * m := by
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq]
    omega
  have hm_pos : 0 < m := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    omega
  have hsq : ((r ^ m : Fqˣ) : Fq) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one,
      Units.val_one]
  have hne : r ^ m ≠ 1 := by
    intro h1
    have hdvd : 2 * m ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one h1
    have hle : 2 * m ≤ m := Nat.le_of_dvd hm_pos hdvd
    omega
  have hcases := sq_eq_one_iff.mp hsq
  rcases hcases with h1 | hneg
  · exfalso
    exact hne (Units.ext h1)
  · exact Units.ext hneg

/-- **Lemma 2.1(ii), first part** (, `main.tex:234`): If $q = 2ed + 1$ with $d$ odd
and $r$ is a primitive element of $\mathbb{F}_q^*$, then $-1 \in C^{2e}_e$. -/
theorem lemma_2_1_ii_neg_one [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = 2 * e * d + 1)
    (hd : Odd d) {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    (-1 : Fqˣ) ∈ cyclotomicClassUnits r (2 * e) e := by
  have hq' : Fintype.card Fq = 2 * (e * d) + 1 := by rw [hq]; ring
  rw [← pow_half_eq_neg_one hq' hr, mem_cyclotomicClassUnits_iff]
  rcases hd with ⟨k, rfl⟩
  refine ⟨r ^ (2 * e * k), ?_, ?_⟩
  · rw [mem_cyclotomicSubgroup_iff]
    exact ⟨r ^ k, by rw [← pow_mul]; ring_nf⟩
  · rw [← pow_add]
    congr 1
    ring

/-- **Lemma 2.1(ii), second part** (, `main.tex:234-235`): If $q = 2ed + 1$ with $d$
odd and $r$ is a primitive element of $\mathbb{F}_q^*$, then
$C^{2e}_0 \cup C^{2e}_1 \cup \dots \cup C^{2e}_{e-1}$ is a half-set of $\mathbb{F}_q$. -/
theorem lemma_2_1_ii_halfSet [Fintype Fq] [DecidableEq Fq] {d e : ℕ}
    (hq : Fintype.card Fq = 2 * e * d + 1) (hd : Odd d) {r : Fqˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    BlockDesign.IsGroupHalfSet
      ((Finset.range e).biUnion (fun i ↦ cyclotomicClass r (2 * e) i)) := by
  have hq' : Fintype.card Fq = d * (2 * e) + 1 := by rw [hq]; ring
  have hneg_mem : (-1 : Fqˣ) ∈ cyclotomicClassUnits r (2 * e) e :=
    lemma_2_1_ii_neg_one hq hd hr
  have he_pos : 0 < e := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    by_contra h0
    push Not at h0
    have he0 : e = 0 := Nat.eq_zero_of_le_zero h0
    simp [he0] at hq
    omega
  have hneg_coset : ∀ i : ℕ, ∀ u : Fqˣ,
      u ∈ cyclotomicClassUnits r (2 * e) i → -u ∈ cyclotomicClassUnits r (2 * e) (i + e) := by
    intro i u hu
    have hprod : u * (-1 : Fqˣ) ∈
        cyclotomicClassUnits r (2 * e) i * cyclotomicClassUnits r (2 * e) e :=
      Finset.mul_mem_mul hu hneg_mem
    rw [cyclotomicClassUnits_mul] at hprod
    simpa [mul_neg, mul_one] using hprod
  rw [BlockDesign.isGroupHalfSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rcases Finset.mem_biUnion.mp h0 with ⟨i, _, hi⟩
    exact zero_notMem_unitsToField _ hi
  · intro x hx hnegx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_biUnion.mp hnegx with ⟨j, hj, hnegxj⟩
    rw [Finset.mem_range] at hi hj
    rcases mem_cyclotomicClass_iff.mp hxi with ⟨u, hu, rfl⟩
    rcases mem_cyclotomicClass_iff.mp hnegxj with ⟨v, hv, hv_eq⟩
    have hv_neg : v = -u := Units.ext (by simpa using hv_eq)
    subst hv_neg
    have hneg_in : -u ∈ cyclotomicClassUnits r (2 * e) (i + e) := hneg_coset i u hu
    have hnot_mod : ¬ (i + e) ≡ j [MOD 2 * e] := by
      intro hmod
      have hlt1 : i + e < 2 * e := by omega
      have hlt2 : j < 2 * e := by omega
      have heq : (i + e) % (2 * e) = j % (2 * e) := hmod
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
      omega
    exact Finset.disjoint_left.mp (disjoint_cyclotomicClassUnits hq' hr hnot_mod) hneg_in hv
  · intro x hx
    let u : Fqˣ := Units.mk0 x hx
    have hu_zpow : u ∈ Subgroup.zpowers r := by rw [hr]; trivial
    have hord : orderOf r = d * (2 * e) := by
      rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq']
      omega
    have hu_pow : ∃ k : ℕ, r ^ k = u := by
      have hmem := (Subgroup.mem_zpowers_iff).mp hu_zpow
      rcases hmem with ⟨z, hz⟩
      have hpos : 0 < orderOf r := orderOf_pos r
      refine ⟨(z % (orderOf r : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ z % (orderOf r : ℤ) := Int.emod_nonneg z (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [← hz]
      have hdiv : z = (orderOf r : ℤ) * (z / (orderOf r : ℤ)) + z % (orderOf r : ℤ) :=
        (Int.mul_ediv_add_emod z (orderOf r : ℤ)).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        one_mul]
    rcases hu_pow with ⟨k, hk⟩
    have hu_in : u ∈ cyclotomicClassUnits r (2 * e) (k % (2 * e)) := by
      have hmod : k ≡ k % (2 * e) [MOD 2 * e] := (Nat.mod_modEq k (2 * e)).symm
      rw [← (cyclotomicClassUnits_eq_iff hq' hr k (k % (2 * e))).mpr hmod]
      rw [mem_cyclotomicClassUnits_iff]
      exact ⟨1, (cyclotomicSubgroup Fq (2 * e)).one_mem, by simpa using hk⟩
    by_cases hlt : k % (2 * e) < e
    · left
      exact Finset.mem_biUnion.mpr ⟨k % (2 * e), Finset.mem_range.mpr hlt,
        mem_cyclotomicClass_iff.mpr ⟨u, hu_in, rfl⟩⟩
    · right
      have hlt2 : k % (2 * e) < 2 * e := Nat.mod_lt k (by omega)
      let i := k % (2 * e) - e
      have hi : i < e := by omega
      have hneg_u : -u ∈ cyclotomicClassUnits r (2 * e) (k % (2 * e) + e) :=
        hneg_coset (k % (2 * e)) u hu_in
      have hmod : k % (2 * e) + e ≡ i [MOD 2 * e] := by
        have heq : k % (2 * e) + e = i + 2 * e := by omega
        rw [heq, Nat.ModEq, Nat.add_mod_right]
      rw [(cyclotomicClassUnits_eq_iff hq' hr _ _).mpr hmod] at hneg_u
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      exact mem_cyclotomicClass_iff.mpr ⟨-u, hneg_u, rfl⟩

/-- **Lemma 2.1(ii)', first part** (, `main.tex:236-237`): If $q = 2d + 1$ with $d$
odd and $r$ is a primitive element of $\mathbb{F}_q^*$, then $-1 \in C^2_1$. -/
theorem lemma_2_1_ii_prime_neg_one [Fintype Fq] {d : ℕ} (hq : Fintype.card Fq = 2 * d + 1)
    (hd : Odd d) {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    (-1 : Fqˣ) ∈ cyclotomicClassUnits r 2 1 := by
  have hq' : Fintype.card Fq = 2 * 1 * d + 1 := by simpa using hq
  simpa using lemma_2_1_ii_neg_one hq' hd hr

/-- **Lemma 2.1(ii)', second part** (, `main.tex:236-237`): If $q = 2d + 1$ with $d$
odd and $r$ is a primitive element of $\mathbb{F}_q^*$, then $C^2$ (the set of nonzero squares) is a
half-set of $\mathbb{F}_q$. -/
theorem lemma_2_1_ii_prime_halfSet [Fintype Fq] {d : ℕ} (hq : Fintype.card Fq = 2 * d + 1)
    (hd : Odd d) {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    BlockDesign.IsGroupHalfSet (cyclotomicClass r 2 0) := by
  classical
  have hq' : Fintype.card Fq = 2 * 1 * d + 1 := by simpa using hq
  simpa using lemma_2_1_ii_halfSet hq' hd hr

/-- **Lemma 2.1(iii)** (, `main.tex:238`): The product of two subgroups $H, K$ of
$\mathbb{F}_q^*$ of orders $s$ and $t$ is the subgroup $H \sqcup K$ of $\mathbb{F}_q^*$ of order
$\mathrm{lcm}(s, t)$. -/
theorem lemma_2_1_iii [Finite Fq] (H K : Subgroup Fqˣ) :
    ((H : Set Fqˣ) * (K : Set Fqˣ) = ((H ⊔ K : Subgroup Fqˣ) : Set Fqˣ)) ∧
      Nat.card (H ⊔ K : Subgroup Fqˣ) = Nat.lcm (Nat.card H) (Nat.card K) := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have hset : (H : Set Fqˣ) * (K : Set Fqˣ) = ((H ⊔ K : Subgroup Fqˣ) : Set Fqˣ) := by
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact (H ⊔ K).mul_mem (le_sup_left (a := H) (b := K) ha)
        (le_sup_right (a := H) (b := K) hb)
    · intro hx
      have hle : H ⊔ K ≤ {
        carrier := (H : Set Fqˣ) * (K : Set Fqˣ)
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, H.mul_mem ha₁ ha₂, b₁ * b₂, K.mul_mem hb₁ hb₂, mul_mul_mul_comm ..⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, by rw [mul_inv_rev, mul_comm]⟩
      } := by
        refine sup_le ?_ ?_
        · intro a ha; exact ⟨a, ha, 1, K.one_mem, mul_one a⟩
        · intro b hb; exact ⟨1, H.one_mem, b, hb, one_mul b⟩
      exact hle hx
  refine ⟨hset, ?_⟩
  have hH_dvd : Nat.card H ∣ Nat.card (H ⊔ K : Subgroup Fqˣ) :=
    Subgroup.card_dvd_of_le le_sup_left
  have hK_dvd : Nat.card K ∣ Nat.card (H ⊔ K : Subgroup Fqˣ) :=
    Subgroup.card_dvd_of_le le_sup_right
  have hlcm_dvd : Nat.lcm (Nat.card H) (Nat.card K) ∣ Nat.card (H ⊔ K : Subgroup Fqˣ) :=
    Nat.lcm_dvd hH_dvd hK_dvd
  have hlcm_pos : 0 < Nat.lcm (Nat.card H) (Nat.card K) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  have hpow_le : ∀ u ∈ (H ⊔ K : Subgroup Fqˣ),
      u ^ Nat.lcm (Nat.card H) (Nat.card K) = 1 := by
    intro u hu
    have hu' : u ∈ (H : Set Fqˣ) * (K : Set Fqˣ) := hset.symm ▸ hu
    rcases hu' with ⟨a, ha, b, hb, rfl⟩
    rw [mul_pow]
    have ha1 : a ^ Nat.lcm (Nat.card H) (Nat.card K) = 1 := by
      rcases Nat.dvd_lcm_left (Nat.card H) (Nat.card K) with ⟨c, hc⟩
      rw [hc, pow_mul, (mem_subgroup_iff_pow_eq_one a).mp ha, one_pow]
    have hb1 : b ^ Nat.lcm (Nat.card H) (Nat.card K) = 1 := by
      rcases Nat.dvd_lcm_right (Nat.card H) (Nat.card K) with ⟨c, hc⟩
      rw [hc, pow_mul, (mem_subgroup_iff_pow_eq_one b).mp hb, one_pow]
    rw [ha1, hb1, one_mul]
  have hcard_le : Nat.card (H ⊔ K : Subgroup Fqˣ) ≤ Nat.lcm (Nat.card H) (Nat.card K) := by
    have hsub : Finset.univ.filter (· ∈ (H ⊔ K : Subgroup Fqˣ)) ⊆
        Finset.univ.filter (fun u : Fqˣ ↦ u ^ Nat.lcm (Nat.card H) (Nat.card K) = 1) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ u, hpow_le u hu.2⟩
    calc
      Nat.card (H ⊔ K : Subgroup Fqˣ) = #(Finset.univ.filter (· ∈ (H ⊔ K : Subgroup Fqˣ))) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      _ ≤ #(Finset.univ.filter (fun u : Fqˣ ↦ u ^ Nat.lcm (Nat.card H) (Nat.card K) = 1)) :=
        Finset.card_le_card hsub
      _ ≤ Nat.lcm (Nat.card H) (Nat.card K) := IsCyclic.card_pow_eq_one_le hlcm_pos
  have hle : Nat.lcm (Nat.card H) (Nat.card K) ≤ Nat.card (H ⊔ K : Subgroup Fqˣ) :=
    Nat.le_of_dvd Nat.card_pos hlcm_dvd
  exact le_antisymm hcard_le hle

/-- **Proposition 2.2** (, `main.tex:244-256`): Let $q = de + 1$ be a prime power and
let $X \subseteq \mathbb{F}_q^*$. Then the order of the $\mathbb{F}_q^*$-stabilizer of $X$ is
divisible by $d$ if and only if $X$ is a union of cosets of $C^e$. -/
theorem proposition_2_2_stabilizer [Fintype Fq] {d e : ℕ} (hq : Fintype.card Fq = d * e + 1)
    (X : Finset Fqˣ) :
    d ∣ Nat.card (MulAction.stabilizer Fqˣ (X : Set Fqˣ)) ↔
      IsUnionOfCosets (cyclotomicSubgroup Fq e) X := by
  rw [isUnionOfCosets_iff_le_stabilizer, subgroup_le_iff_natCard_dvd,
    natCard_cyclotomicSubgroup hq]

/-- Consequence of Proposition 2.2 (`main.tex:402`): the order of the $\mathbb{F}_q^*$-stabilizer
of any finite subset $X \subseteq \mathbb{F}_q^*$ divides $|X|$. -/
theorem natCard_stabilizer_dvd_card [Finite Fq] (X : Finset Fqˣ) :
    Nat.card (MulAction.stabilizer Fqˣ (X : Set Fqˣ)) ∣ #X := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let S := MulAction.stabilizer Fqˣ (X : Set Fqˣ)
  have hX : IsUnionOfCosets S X := (isUnionOfCosets_iff_le_stabilizer S X).mpr le_rfl
  let Sfin : Finset Fqˣ := Finset.univ.filter (· ∈ S)
  have hSfin : #Sfin = Nat.card S := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  let cosets : Finset (Finset Fqˣ) := X.image (fun x ↦ Sfin.image (fun s ↦ x * s))
  have hbi : cosets.biUnion id = X := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨A, hA, hyA⟩
      rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hyA with ⟨s, hs, rfl⟩
      exact hX x hx s (Finset.mem_filter.mp hs).2
    · intro hy
      refine Finset.mem_biUnion.mpr ⟨Sfin.image (fun s ↦ y * s),
        Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, S.one_mem⟩,
        mul_one y⟩
  have hdisj : (cosets : Set (Finset Fqˣ)).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro z hza hzb
    rcases Finset.mem_image.mp hza with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hzb with ⟨s₂, hs₂, hab⟩
    have hs₁' : s₁ ∈ S := (Finset.mem_filter.mp hs₁).2
    have hs₂' : s₂ ∈ S := (Finset.mem_filter.mp hs₂).2
    apply hne
    ext w
    simp only [Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    have hba : a⁻¹ * b ∈ S := by
      have hmul : a * s₁ = b * s₂ := hab.symm
      have : a⁻¹ * b = s₁ * s₂⁻¹ := by
        calc
          a⁻¹ * b = a⁻¹ * (b * s₂) * s₂⁻¹ := by group
          _ = a⁻¹ * (a * s₁) * s₂⁻¹ := by rw [← hmul]
          _ = s₁ * s₂⁻¹ := by group
      rw [this]
      exact S.mul_mem hs₁' (S.inv_mem hs₂')
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(a⁻¹ * b)⁻¹ * s, S.mul_mem (S.inv_mem hba) hs, by group⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(a⁻¹ * b) * s, S.mul_mem hba hs, by group⟩
  have hcard_coset : ∀ A ∈ cosets, #A = Nat.card S := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
    rw [Finset.card_image_of_injective _ (mul_right_injective a), hSfin]
  have hsum : #X = ∑ A ∈ cosets, #A := by
    rw [← hbi, Finset.card_biUnion (fun A hA B hB hne ↦ hdisj hA hB hne)]
    rfl
  rw [hsum, Finset.sum_congr rfl hcard_coset, Finset.sum_const, smul_eq_mul, mul_comm]
  exact dvd_mul_right _ _

end Lemma21AndProp22

end Papers.arxiv_2210_16672
