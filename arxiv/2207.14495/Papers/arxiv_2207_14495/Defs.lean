module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "Wang-Sun
   Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$", arXiv:2207.14495 (2022-07-29),
   https://arxiv.org/abs/2207.14495 (published in Integers 23 (2023), Paper No. A37;
   DOI: https://doi.org/10.5281/zenodo.7997988). Original paper copyright (c) 2022-2023
   Octavio A. Agustín-Aquino, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.CycleClassification
public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith

/-!
# $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$, Quasipolarities, and Wang–Sun Sums

Foundational definitions and elementary characterization lemmas for Octavio A. Agustín-Aquino,
*Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$* (`arXiv:2207.14495`,
2022-07-29; compiled source `sun_sums.tex`), built directly on
`TauCeti.AffineGroup`, `derangements`, `Nat.unitaryDivisors`, `ArithmeticFunction.unitarySigma`,
and `IsPrimitiveRoot`.

## Main declarations

- `Papers.arxiv_2207_14495.sign_of_involutive_mem_derangements`: every fixed-point-free
  involution on a finite set of cardinality $2k$ has permutation sign $(-1)^k$.
- `Papers.arxiv_2207_14495.affineElem`, `Papers.arxiv_2207_14495.affineGroupFinset`: explicit
  element constructor $e^u . v$ ($x \mapsto vx + u$) and finite enumeration of
  $\overrightarrow{GL}(\mathbb{Z}/n\mathbb{Z})$.
- `Papers.arxiv_2207_14495.affineDerangements`, `Papers.arxiv_2207_14495.quasipolarities`:
  the finite sets $\Delta_k$ of affine derangements and $Q_k$ of quasipolarities (involutive
  affine derangements) in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$.
- `Papers.arxiv_2207_14495.sigmaParam`, `Papers.arxiv_2207_14495.tauParam`: the modular
  divisor parameters $\sigma(v) = \gcd(v - 1, 2k)$ and $\tau(v) = \gcd(v + 1, 2k)$ with parity,
  gcd, and derangement characterization lemmas.
- `Papers.arxiv_2207_14495.wangSunTerm`, `Papers.arxiv_2207_14495.wangSunSumQ`,
  `Papers.arxiv_2207_14495.wangSunSumDelta`: the Wang–Sun product summands and sums over $Q_k$
  and $\Delta_k$.

## Source correspondence

- `sun_sums.tex`, Sections 1–3 (definitions of
  $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$, $Q_k$, $\Delta_k$, $\sigma(v)$, $\tau(v)$,
  constant permutation sign of quasipolarities, and the Wang–Sun sums).
-/

public section

namespace Papers.arxiv_2207_14495

open TauCeti

section InvolutiveSign

/-- Every fixed-point-free involution on a finite type of cardinality `2 * k` has permutation sign
`(-1 : ℤˣ) ^ k`. -/
theorem sign_of_involutive_mem_derangements {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) {σ : Equiv.Perm α} (hder : σ ∈ derangements α)
    (hinv : σ * σ = 1) : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ k := by
  have hsq : σ ^ 2 = 1 := by simpa only [sq] using hinv
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one hsq
  have hsum : σ.cycleType.sum = Fintype.card α :=
    Equiv.Perm.mem_derangements_iff_sum_cycleType_eq_card.mp hder
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, hcard] at hsum
  have hc : σ.cycleType.card = k := by omega
  rw [Equiv.Perm.sign_of_mem_derangements hder, hcard, hc]
  have hpow : 2 * k + k = k + 2 * k := by ring
  rw [hpow, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

end InvolutiveSign

section Elements

/-- Construct the affine transformation $e^u . v \in \overrightarrow{GL}(R)$ acting by
$x \mapsto vx + u$. -/
def affineElem {R : Type*} [Ring R] (u : R) (v : Rˣ) : AffineGroup R :=
  ⟨Multiplicative.ofAdd u, v⟩

/-- Definitional unfolding of `affineElem`. -/
theorem affineElem_def {R : Type*} [Ring R] (u : R) (v : Rˣ) :
    affineElem u v = ⟨Multiplicative.ofAdd u, v⟩ := (rfl)

/-- Translation coordinate of `affineElem u v`. -/
@[simp, grind =]
theorem left_affineElem {R : Type*} [Ring R] (u : R) (v : Rˣ) :
    (affineElem u v).left = Multiplicative.ofAdd u := (rfl)

/-- Linear coordinate of `affineElem u v`. -/
@[simp, grind =]
theorem right_affineElem {R : Type*} [Ring R] (u : R) (v : Rˣ) :
    (affineElem u v).right = v := (rfl)

/-- Action of `affineElem u v` on `x : R` is `v * x + u`. -/
@[simp, grind =]
theorem affineElem_smul {R : Type*} [Ring R] (u : R) (v : Rˣ) (x : R) :
    affineElem u v • x = (v : R) * x + u := by
  rw [AffineGroup.smul_def, left_affineElem, right_affineElem, toAdd_ofAdd, add_comm]

/-- Decomposition of any element `g : AffineGroup R` into `affineElem g.left.toAdd g.right`. -/
@[simp]
theorem affineElem_left_right {R : Type*} [Ring R] (g : AffineGroup R) :
    affineElem g.left.toAdd g.right = g :=
  SemidirectProduct.ext (ofAdd_toAdd g.left) rfl

/-- Injectivity of `affineElem` in both coordinates. -/
theorem affineElem_inj {R : Type*} [Ring R] {u₁ u₂ : R} {v₁ v₂ : Rˣ} :
    affineElem u₁ v₁ = affineElem u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  simp [affineElem_def, SemidirectProduct.ext_iff]

/-- Multiplication rule for `affineElem`: `(e^{u₁}.v₁)(e^{u₂}.v₂) = e^{u₁ + v₁ u₂}.(v₁ v₂)`. -/
@[simp]
theorem affineElem_mul {R : Type*} [Ring R] (u₁ u₂ : R) (v₁ v₂ : Rˣ) :
    affineElem u₁ v₁ * affineElem u₂ v₂ = affineElem (u₁ + (v₁ : R) * u₂) (v₁ * v₂) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simp [affineElem_def]
  · rfl

/-- Identity element `1` as `affineElem 0 1`. -/
@[simp]
theorem affineElem_zero_one {R : Type*} [Ring R] : (affineElem (0 : R) 1) = 1 := by
  apply SemidirectProduct.ext <;> simp [affineElem_def]

/-- Product-equivalence identifying `AffineGroup R` with `R × Rˣ`. -/
def affineEquivProd (R : Type*) [Ring R] : AffineGroup R ≃ R × Rˣ where
  toFun g := (g.left.toAdd, g.right)
  invFun p := affineElem p.1 p.2
  left_inv g := affineElem_left_right g
  right_inv _ := Prod.ext rfl rfl

/-- Forward map of `affineEquivProd`. -/
@[simp, grind =]
theorem affineEquivProd_apply {R : Type*} [Ring R] (g : AffineGroup R) :
    affineEquivProd R g = (g.left.toAdd, g.right) := (rfl)

/-- Inverse map of `affineEquivProd`. -/
@[simp, grind =]
theorem affineEquivProd_symm_apply {R : Type*} [Ring R] (p : R × Rˣ) :
    (affineEquivProd R).symm p = affineElem p.1 p.2 := (rfl)

/-- Finite enumeration of all elements of $\overrightarrow{GL}(\mathbb{Z}/n\mathbb{Z})$ for
`n ≠ 0`. -/
def affineGroupFinset (n : ℕ) [NeZero n] : Finset (AffineGroup (ZMod n)) :=
  (Finset.univ ×ˢ Finset.univ).map
    ⟨fun p ↦ affineElem p.1 p.2, fun _ _ h ↦ by
      rw [affineElem_inj] at h
      exact Prod.ext h.1 h.2⟩

/-- Definitional unfolding of `affineGroupFinset`. -/
theorem affineGroupFinset_def (n : ℕ) [NeZero n] :
    affineGroupFinset n = (Finset.univ ×ˢ Finset.univ).map
      ⟨fun p ↦ affineElem p.1 p.2, fun _ _ h ↦
        Prod.ext (affineElem_inj.mp h).1 (affineElem_inj.mp h).2⟩ := (rfl)

/-- Every element of `AffineGroup (ZMod n)` belongs to `affineGroupFinset n`. -/
@[simp]
theorem mem_affineGroupFinset {n : ℕ} [NeZero n] (g : AffineGroup (ZMod n)) :
    g ∈ affineGroupFinset n := by
  rw [affineGroupFinset_def, Finset.mem_map]
  exact ⟨(g.left.toAdd, g.right), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    affineElem_left_right g⟩

/-- Cardinality of $\overrightarrow{GL}(\mathbb{Z}/n\mathbb{Z})$ is $n \varphi(n)$. -/
theorem card_affineGroupFinset (n : ℕ) [NeZero n] :
    (affineGroupFinset n).card = n * Nat.totient n := by
  rw [affineGroupFinset_def, Finset.card_map, Finset.card_product, Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card_units_eq_totient]

end Elements

section DerangementsAndQuasipolarities

/-- The finite set $\Delta_k$ of affine derangements in
$\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$. -/
def affineDerangements (k : ℕ) [NeZero k] : Finset (AffineGroup (ZMod (2 * k))) :=
  (affineGroupFinset (2 * k)).filter fun g ↦ ∀ x : ZMod (2 * k), g • x ≠ x

/-- Definitional unfolding of `affineDerangements`. -/
theorem affineDerangements_def (k : ℕ) [NeZero k] :
    affineDerangements k =
      (affineGroupFinset (2 * k)).filter fun g ↦ ∀ x : ZMod (2 * k), g • x ≠ x := (rfl)

/-- Membership in `affineDerangements k` is fixed-point-freeness on `ZMod (2 * k)`. -/
@[simp, grind =]
theorem mem_affineDerangements_iff {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ affineDerangements k ↔ ∀ x : ZMod (2 * k), g • x ≠ x := by
  simp [affineDerangements_def]

/-- `g ∈ affineDerangements k` if and only if its induced permutation is in
`derangements (ZMod (2 * k))`. -/
theorem mem_affineDerangements_iff_toPerm {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ affineDerangements k ↔
      MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) g ∈
        derangements (ZMod (2 * k)) := by
  simp [derangements]

/-- The finite set $Q_k$ of quasipolarities (involutive affine derangements) in
$\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$. -/
def quasipolarities (k : ℕ) [NeZero k] : Finset (AffineGroup (ZMod (2 * k))) :=
  (affineDerangements k).filter fun g ↦ g * g = 1

/-- Definitional unfolding of `quasipolarities`. -/
theorem quasipolarities_def (k : ℕ) [NeZero k] :
    quasipolarities k = (affineDerangements k).filter fun g ↦ g * g = 1 := (rfl)

/-- Membership in `quasipolarities k` is fixed-point-freeness together with `g * g = 1`. -/
@[simp, grind =]
theorem mem_quasipolarities_iff {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ quasipolarities k ↔ (∀ x : ZMod (2 * k), g • x ≠ x) ∧ g * g = 1 := by
  simp [quasipolarities_def]

/-- Every quasipolarity is an affine derangement (`quasipolarities k ⊆ affineDerangements k`). -/
theorem quasipolarities_subset_affineDerangements (k : ℕ) [NeZero k] :
    quasipolarities k ⊆ affineDerangements k :=
  Finset.filter_subset _ _

/-- Coordinate characterization of `g * g = 1` in `AffineGroup R` for a commutative ring `R`:
`g.right ^ 2 = 1` and `(g.right + 1) * g.left.toAdd = 0`. -/
theorem mul_self_eq_one_iff {R : Type*} [CommRing R] (g : AffineGroup R) :
    g * g = 1 ↔ g.right ^ 2 = 1 ∧ ((g.right : R) + 1) * g.left.toAdd = 0 := by
  conv_lhs => rw [← affineElem_left_right g, affineElem_mul, ← affineElem_zero_one, affineElem_inj]
  simp only [sq, and_comm]
  refine and_congr_right fun _ ↦ ?_
  have h : g.left.toAdd + (g.right : R) * g.left.toAdd = ((g.right : R) + 1) * g.left.toAdd := by
    ring
  rw [h]

/-- Coordinate characterization of quasipolarities `g ∈ quasipolarities k`. -/
theorem mem_quasipolarities_iff_coords {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ quasipolarities k ↔
      (∀ x : ZMod (2 * k), g • x ≠ x) ∧
        g.right ^ 2 = 1 ∧ ((g.right : ZMod (2 * k)) + 1) * g.left.toAdd = 0 := by
  rw [mem_quasipolarities_iff, mul_self_eq_one_iff]

/-- Every quasipolarity $\pi \in Q_k$ has the exact same permutation sign $(-1)^k$ on
$\mathbb{Z}/2k\mathbb{Z}$. -/
theorem sign_toPerm_of_mem_quasipolarities {k : ℕ} [NeZero k] {π : AffineGroup (ZMod (2 * k))}
    (hπ : π ∈ quasipolarities k) :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) =
      (-1 : ℤˣ) ^ k := by
  rw [mem_quasipolarities_iff] at hπ
  refine sign_of_involutive_mem_derangements (ZMod.card (2 * k))
    ((mem_affineDerangements_iff_toPerm π).mp ((mem_affineDerangements_iff π).mpr hπ.1)) ?_
  rw [← map_mul, hπ.2, map_one]

/-- Every quasipolarity $\pi \in Q_k$ with `Even k` is an even permutation (`sign = 1`). -/
theorem sign_toPerm_eq_one_of_even_of_mem_quasipolarities {k : ℕ} [NeZero k] (hk : Even k)
    {π : AffineGroup (ZMod (2 * k))} (hπ : π ∈ quasipolarities k) :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) = 1 := by
  rw [sign_toPerm_of_mem_quasipolarities hπ, hk.neg_one_pow]

end DerangementsAndQuasipolarities

section ModularParameters

/-- Parameter $\sigma(v) = \gcd(v - 1, 2k)$ for $v \in (\mathbb{Z}/2k\mathbb{Z})^\times$. -/
def sigmaParam (k : ℕ) (v : (ZMod (2 * k))ˣ) : ℕ :=
  Nat.gcd ((v : ZMod (2 * k)) - 1).val (2 * k)

/-- Parameter $\tau(v) = \gcd(v + 1, 2k)$ for $v \in (\mathbb{Z}/2k\mathbb{Z})^\times$. -/
def tauParam (k : ℕ) (v : (ZMod (2 * k))ˣ) : ℕ :=
  Nat.gcd ((v : ZMod (2 * k)) + 1).val (2 * k)

/-- Definitional unfolding of `sigmaParam`. -/
theorem sigmaParam_def (k : ℕ) (v : (ZMod (2 * k))ˣ) :
    sigmaParam k v = Nat.gcd ((v : ZMod (2 * k)) - 1).val (2 * k) := (rfl)

/-- Definitional unfolding of `tauParam`. -/
theorem tauParam_def (k : ℕ) (v : (ZMod (2 * k))ˣ) :
    tauParam k v = Nat.gcd ((v : ZMod (2 * k)) + 1).val (2 * k) := (rfl)

/-- `sigmaParam k v` divides `2 * k`. -/
theorem sigmaParam_dvd (k : ℕ) (v : (ZMod (2 * k))ˣ) :
    sigmaParam k v ∣ 2 * k :=
  Nat.gcd_dvd_right _ _

/-- `tauParam k v` divides `2 * k`. -/
theorem tauParam_dvd (k : ℕ) (v : (ZMod (2 * k))ˣ) :
    tauParam k v ∣ 2 * k :=
  Nat.gcd_dvd_right _ _

/-- `sigmaParam k v` is positive. -/
theorem sigmaParam_pos (k : ℕ) [NeZero k] (v : (ZMod (2 * k))ˣ) :
    0 < sigmaParam k v :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero NeZero.out)

/-- `tauParam k v` is positive. -/
theorem tauParam_pos (k : ℕ) [NeZero k] (v : (ZMod (2 * k))ˣ) :
    0 < tauParam k v :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero NeZero.out)

/-- Every unit `v` of `ZMod (2 * k)` has odd residue, so `2 ∣ ((v : ZMod (2 * k)) - 1).val` and
`2 ∣ ((v : ZMod (2 * k)) + 1).val`. -/
private lemma two_dvd_val_sub_one_of_unit {k : ℕ} [NeZero k] (v : (ZMod (2 * k))ˣ) :
    2 ∣ ((v : ZMod (2 * k)) - 1).val := by
  have hv2 : IsUnit (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (v : ZMod (2 * k))) :=
    (ZMod.unitsMap (dvd_mul_right 2 k) v).isUnit
  have hmod2 : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (v : ZMod (2 * k)) = 1 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
        (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (v : ZMod (2 * k))) with h0 | h1
    · exact False.elim (not_isUnit_zero (h0 ▸ hv2))
    · exact h1
  have hsub : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) ((v : ZMod (2 * k)) - 1) = 0 := by
    rw [map_sub, map_one, hmod2, sub_self]
  rw [← ZMod.natCast_zmod_val ((v : ZMod (2 * k)) - 1), map_natCast,
    ZMod.natCast_eq_zero_iff] at hsub
  exact hsub

/-- `2` divides `sigmaParam k v`. -/
theorem two_dvd_sigmaParam (k : ℕ) [NeZero k] (v : (ZMod (2 * k))ˣ) :
    2 ∣ sigmaParam k v :=
  Nat.dvd_gcd (two_dvd_val_sub_one_of_unit v) (dvd_mul_right 2 k)

/-- `2` divides `tauParam k v`. -/
theorem two_dvd_tauParam (k : ℕ) [NeZero k] (v : (ZMod (2 * k))ˣ) :
    2 ∣ tauParam k v := by
  have hsub0 : (((v : ZMod (2 * k)) - 1).val : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr (two_dvd_val_sub_one_of_unit v)
  have hadd2 : (((v : ZMod (2 * k)) + 1).val : ZMod 2) = 0 := by
    have h1 : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) ((v : ZMod (2 * k)) - 1) = 0 := by
      rw [← ZMod.natCast_zmod_val ((v : ZMod (2 * k)) - 1), map_natCast, hsub0]
    rw [map_sub, map_one, sub_eq_zero] at h1
    have h2 : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) ((v : ZMod (2 * k)) + 1) = 0 := by
      rw [map_add, map_one, h1]; decide
    rwa [← ZMod.natCast_zmod_val ((v : ZMod (2 * k)) + 1), map_natCast] at h2
  exact Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ 2).mp hadd2) (dvd_mul_right 2 k)

/-- In `ZMod (2 * k)`, `(v + 1) - (v - 1) = 2`, so `gcd (sigmaParam k v) (tauParam k v) = 2`. -/
theorem gcd_sigmaParam_tauParam (k : ℕ) [NeZero k] (v : (ZMod (2 * k))ˣ) :
    Nat.gcd (sigmaParam k v) (tauParam k v) = 2 := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (two_dvd_sigmaParam k v) (two_dvd_tauParam k v))
  set g := Nat.gcd (sigmaParam k v) (tauParam k v)
  have hgd_sub : g ∣ ((v : ZMod (2 * k)) - 1).val :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgd_add : g ∣ ((v : ZMod (2 * k)) + 1).val :=
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg2k : g ∣ 2 * k := (Nat.gcd_dvd_left _ _).trans (sigmaParam_dvd k v)
  have h2k_eq :
      ((((2 : ℤ) - ((((v : ZMod (2 * k)) + 1).val : ℤ) -
        (((v : ZMod (2 * k)) - 1).val : ℤ)) : ℤ) : ZMod (2 * k))) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2k_eq
  have hg_diff : (g : ℤ) ∣ (2 : ℤ) - ((((v : ZMod (2 * k)) + 1).val : ℤ) -
      (((v : ZMod (2 * k)) - 1).val : ℤ)) :=
    (Int.natCast_dvd_natCast.mpr hg2k).trans h2k_eq
  have hsub_dvd : (g : ℤ) ∣ (((v : ZMod (2 * k)) + 1).val : ℤ) -
      (((v : ZMod (2 * k)) - 1).val : ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hgd_add) (Int.natCast_dvd_natCast.mpr hgd_sub)
  have h2_int : (g : ℤ) ∣ 2 := by
    have hsum := dvd_add hg_diff hsub_dvd
    simpa only [sub_add_cancel] using hsum
  exact Int.natCast_dvd_natCast.mp h2_int

/-- `g ∈ affineDerangements k` if and only if `sigmaParam k g.right` does not divide
`g.left.toAdd.val` (characterization of affine derangements via linear congruences). -/
theorem mem_affineDerangements_iff_not_dvd {k : ℕ} [NeZero k] (g : AffineGroup (ZMod (2 * k))) :
    g ∈ affineDerangements k ↔ ¬ sigmaParam k g.right ∣ g.left.toAdd.val := by
  rw [mem_affineDerangements_iff, sigmaParam_def]
  have hfix : (∃ x : ZMod (2 * k), g • x = x) ↔
      ∃ x : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * x = -g.left.toAdd := by
    refine exists_congr fun x ↦ ?_
    rw [← affineElem_left_right g, affineElem_smul, left_affineElem, right_affineElem, toAdd_ofAdd]
    constructor <;> intro hx
    · calc
        ((g.right : ZMod (2 * k)) - 1) * x =
            ((g.right : ZMod (2 * k)) * x + g.left.toAdd) - x - g.left.toAdd := by ring
        _ = x - x - g.left.toAdd := by rw [hx]
        _ = -g.left.toAdd := by ring
    · calc
        (g.right : ZMod (2 * k)) * x + g.left.toAdd =
            (((g.right : ZMod (2 * k)) - 1) * x) + x + g.left.toAdd := by ring
        _ = -g.left.toAdd + x + g.left.toAdd := by rw [hx]
        _ = x := by ring
  have hneg : (∃ x : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * x = -g.left.toAdd) ↔
      ∃ x : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * x = g.left.toAdd :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [mul_neg, hx, neg_neg]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [mul_neg, hx]⟩⟩
  rw [← not_exists, hfix, hneg, ZMod.exists_mul_eq_iff (Nat.pos_of_ne_zero NeZero.out)]

/-- For every `x : ZMod (2 * k)`, `((g.right : ZMod (2 * k)) - 1) * x` has value divisible by
`sigmaParam k g.right`. -/
theorem sigmaParam_dvd_sub_one_mul_val {k : ℕ} [NeZero k] (v : (ZMod (2 * k))ˣ)
    (x : ZMod (2 * k)) :
    sigmaParam k v ∣ (((v : ZMod (2 * k)) - 1) * x).val := by
  have hkpos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  exact (ZMod.exists_mul_eq_iff hkpos ((v : ZMod (2 * k)) - 1)
    (((v : ZMod (2 * k)) - 1) * x)).mp ⟨x, rfl⟩

/-- `sigmaParam k v` divides `(1 - (v : ZMod (2 * k))).val`. -/
theorem sigmaParam_dvd_one_sub_val {k : ℕ} [NeZero k] (v : (ZMod (2 * k))ˣ) :
    sigmaParam k v ∣ (1 - (v : ZMod (2 * k))).val := by
  simpa using sigmaParam_dvd_sub_one_mul_val v (-1)

end ModularParameters

section WangSunSums

/-- The Wang–Sun product summand
$\prod_{j=0}^{2k-1} \frac{1 + \zeta^{j - \pi(j)}}{1 - \zeta^{j - \pi(j)}}$
indexed over `j : ZMod (2 * k)`. -/
def wangSunTerm {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K)
    (π : AffineGroup (ZMod (2 * k))) : K :=
  ∏ j : ZMod (2 * k), (1 + ζ ^ (j - π • j).val) / (1 - ζ ^ (j - π • j).val)

/-- Definitional unfolding of `wangSunTerm`. -/
theorem wangSunTerm_def {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K)
    (π : AffineGroup (ZMod (2 * k))) :
    wangSunTerm k ζ π =
      ∏ j : ZMod (2 * k), (1 + ζ ^ (j - π • j).val) / (1 - ζ ^ (j - π • j).val) := (rfl)

/-- Rewriting `wangSunTerm` as a `Finset.range (2 * k)` product matching the source summation index
$j = 0, \dots, 2k - 1$. -/
theorem wangSunTerm_eq_prod_range {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K)
    (π : AffineGroup (ZMod (2 * k))) :
    wangSunTerm k ζ π =
      ∏ j ∈ Finset.range (2 * k),
        (1 + ζ ^ (((j : ZMod (2 * k)) - π • (j : ZMod (2 * k))).val)) /
          (1 - ζ ^ (((j : ZMod (2 * k)) - π • (j : ZMod (2 * k))).val)) := by
  rw [wangSunTerm_def]
  symm
  refine Finset.prod_bij (fun j _ ↦ (j : ZMod (2 * k))) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    fun _ _ ↦ rfl
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- When `ζ` is a primitive `2 * k`-th root of unity, `ζ ^ (j - π • j).val` equals the integer
power `ζ ^ ((j : ℤ) - (π • j).val : ℤ)`. -/
theorem pow_val_sub_eq_zpow {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) (j y : ZMod (2 * k)) :
    ζ ^ (j - y).val = ζ ^ ((j.val : ℤ) - (y.val : ℤ)) := by
  have hdiff :
      (((((j - y).val : ℤ) - ((j.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod (2 * k))) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
  obtain ⟨q, hq⟩ := hdiff
  have hpow : ((j - y).val : ℤ) = ((j.val : ℤ) - (y.val : ℤ)) + (2 * k : ℕ) * q := by linarith
  rw [← zpow_natCast, hpow, zpow_add₀ (hζ.ne_zero (NeZero.ne (2 * k))), zpow_mul,
    hζ.zpow_eq_one, one_zpow, mul_one]

/-- In any domain, a primitive `2 * k`-th root of unity satisfies `ζ ^ k = -1`. -/
theorem pow_half_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} [NeZero k] {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2 * k)) : ζ ^ k = -1 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero NeZero.out
  have hsq : (ζ ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hζ.pow_eq_one]
  exact (sq_eq_one_iff.mp hsq).resolve_left (hζ.pow_ne_one_of_pos_of_lt hkpos.ne' (by omega))

/-- For any affine derangement `π ∈ affineDerangements k` and primitive `2 * k`-th root of unity
`ζ`, every denominator `1 - ζ ^ (j - π • j).val` is nonzero. -/
theorem one_sub_pow_ne_zero_of_mem_affineDerangements {K : Type*} [Field K] {k : ℕ} [NeZero k]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * k)) {π : AffineGroup (ZMod (2 * k))}
    (hπ : π ∈ affineDerangements k) (j : ZMod (2 * k)) :
    1 - ζ ^ (j - π • j).val ≠ 0 := by
  intro hzero
  have h1 : ζ ^ (j - π • j).val = 1 := (sub_eq_zero.mp hzero).symm
  have hdvd : 2 * k ∣ (j - π • j).val := (hζ.pow_eq_one_iff_dvd _).mp h1
  have hlt : (j - π • j).val < 2 * k := ZMod.val_lt _
  have hval0 : (j - π • j).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have heq0 : j - π • j = 0 := by
    rw [← ZMod.natCast_zmod_val (j - π • j), hval0, Nat.cast_zero]
  exact (mem_affineDerangements_iff π).mp hπ j (sub_eq_zero.mp heq0).symm

/-- The Wang–Sun sum over quasipolarities
$Q_k \subseteq \overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$. -/
def wangSunSumQ {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K) : K :=
  ∑ π ∈ quasipolarities k, wangSunTerm k ζ π

/-- Definitional unfolding of `wangSunSumQ`. -/
theorem wangSunSumQ_def {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K) :
    wangSunSumQ k ζ = ∑ π ∈ quasipolarities k, wangSunTerm k ζ π := (rfl)

/-- The Wang–Sun signed sum over all affine derangements
$\Delta_k \subseteq \overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$. -/
def wangSunSumDelta {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K) : K :=
  ∑ π ∈ affineDerangements k,
    ((Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) : ℤ) : K) *
      wangSunTerm k ζ π

/-- Definitional unfolding of `wangSunSumDelta`. -/
theorem wangSunSumDelta_def {K : Type*} [Field K] (k : ℕ) [NeZero k] (ζ : K) :
    wangSunSumDelta k ζ = ∑ π ∈ affineDerangements k,
      ((Equiv.Perm.sign
          (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) : ℤ) : K) *
        wangSunTerm k ζ π := (rfl)

end WangSunSums

section Witnesses

/-- Non-vacuity witness: `e^1 . 1 : x ↦ x + 1` is a quasipolarity in
$\overrightarrow{GL}(\mathbb{Z}/2\mathbb{Z})$ ($k = 1$). -/
theorem affineElem_one_one_mem_quasipolarities_one :
    affineElem (1 : ZMod 2) 1 ∈ quasipolarities 1 := by
  rw [mem_quasipolarities_iff_coords]
  exact ⟨by decide, by decide, by decide⟩

/-- Non-tautology witness: the identity element `e^0 . 1` is not an affine derangement. -/
theorem one_notMem_affineDerangements (k : ℕ) [NeZero k] :
    (1 : AffineGroup (ZMod (2 * k))) ∉ affineDerangements k := by
  rw [mem_affineDerangements_iff]
  push Not
  exact ⟨0, one_smul _ _⟩

/-- Non-quasipolarity witness (`k = 2`): `e^1 . 1 : x ↦ x + 1` is an affine derangement in
$\overrightarrow{GL}(\mathbb{Z}/4\mathbb{Z})$ that is not involutive, hence not a quasipolarity.
-/
theorem affineElem_one_one_mem_affineDerangements_two_notMem_quasipolarities :
    affineElem (1 : ZMod 4) 1 ∈ affineDerangements 2 ∧
      affineElem (1 : ZMod 4) 1 ∉ quasipolarities 2 := by
  rw [mem_affineDerangements_iff, mem_quasipolarities_iff_coords]
  refine ⟨by decide, fun h ↦ ?_⟩
  exact (by decide : ((1 : (ZMod 4)ˣ) : ZMod 4) + 1 ≠ 0) (by simpa using h.2.2)

/-- Tritone-free quasipolarity witness (`k = 2`): `e^1 . (-1) : x ↦ -x + 1` belongs to $Q_2$
and satisfies `j - π • j ≠ 2` for every `j : ZMod 4`. -/
theorem affineElem_one_neg_one_mem_quasipolarities_two_no_tritone :
    affineElem (1 : ZMod 4) (-1) ∈ quasipolarities 2 ∧
      ∀ j : ZMod 4, j - affineElem (1 : ZMod 4) (-1) • j ≠ (2 : ZMod 4) := by
  rw [mem_quasipolarities_iff_coords]
  exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩

end Witnesses

end Papers.arxiv_2207_14495
