module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure Bumps and Second-Moment Cube Sampling (`lem:var_analysis`, `lm: bump up`)

Formalizes Section 3.3 of `arXiv:2211.09341` unconditionally under standard Lean axioms:

1. Exact incidence counts for cubes containing a fixed point `x`, a pair `x ≠ y`, and a
   non-collinear triple `(x, y₁, y₂)` (`card_cubesThrough`, `card_cubesThroughPair_mul`,
   `card_cubesThroughTriple_mul`).
2. Lemma `lem:var_analysis` (`var_analysis`): exact expectation and sharp variance bound for
   `z(C) = |C ∩ Y|` over a uniformly random cube `C ∈ C_x` (`x ∉ Y`), using the negative
   covariance of non-collinear point pairs when `4 ≤ n`.
3. Lemma `lm: bump up` (`bump_up`, `bump_up_strict`): bounding the measure of the set `Y_c` of
   points `y ≠ x` where a family `F_x ⊆ C_x` of measure `η = μ_x(F_x)` achieves local density
   `μ_{x,y}(F_x ∩ C_y) ≥ c * η` (`c > 1`) by
   `1 / ((c - 1)^2 * η * q^2) ≤ 4 / ((c - 1)^2 * η * q^2)`.
-/

namespace Papers.arxiv_2211_09341

public section

open Finset

variable {F : Type*} [Field F]

/-! ### 1. Exact Incidence Counts Through Points, Pairs, and Triples -/

/-- The number of cubes containing `x` equals `#LinSubspace F (Fin n → F) 3`. -/
theorem card_cubesThrough [Finite F] {n : ℕ} (x : Fin n → F) [Fintype (cubesThrough F x)] :
    Fintype.card (cubesThrough F x) = Fintype.card (LinSubspace F (Fin n → F) 3) := by
  classical
  exact Fintype.card_congr (affThroughEquivLin x 3)

/-- For `y ≠ x`, the number of cubes containing `x` and `y` equals
`#LinSubspace F (Fin (n - 1) → F) 2`. -/
theorem card_cubesThroughPair_eq [Finite F] {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → F} (hxy : y ≠ x)
    [Fintype (cubesThroughPair F x y)] :
    Fintype.card (cubesThroughPair F x y) = Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) := by
  classical
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
  let L : LinSubspace F (Fin n → F) 1 :=
    ⟨Submodule.span F {y - x}, finrank_span_singleton hne⟩
  let e1 : cubesThroughPair F x y ≃ {W : LinSubspace F (Fin n → F) 3 // L.carrier ≤ W.carrier} :=
    { toFun := fun C ↦
        ⟨⟨C.1.carrier.direction, C.1.direction_finrank_eq⟩, by
          rw [Submodule.span_singleton_le_iff_mem]
          exact AffineSubspace.vsub_mem_direction C.2.2 C.2.1⟩
      invFun := fun W ↦
        ⟨⟨AffineSubspace.mk' x W.1.carrier, ⟨x, AffineSubspace.self_mem_mk' x W.1.carrier⟩, by
            rw [AffineSubspace.direction_mk', W.1.finrank_eq]⟩,
          AffineSubspace.self_mem_mk' x W.1.carrier, by
            rw [AffineSubspace.mem_mk']
            exact W.2 (Submodule.subset_span (Set.mem_singleton _))⟩
      left_inv := fun C ↦ Subtype.ext (AffSubspace.ext (AffineSubspace.mk'_eq C.2.1))
      right_inv := fun W ↦ Subtype.ext (LinSubspace.ext (AffineSubspace.direction_mk' x _)) }
  have hdim : Module.finrank F ((Fin n → F) ⧸ L.carrier) = n - 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank L.carrier
    rw [L.finrank_eq, Module.finrank_fin_fun] at h1; omega
  rw [Fintype.card_congr e1, Fintype.card_congr (linAboveEquivQuot (by omega : 1 ≤ 3) L)]
  exact card_linSubspace_eq_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun]) 2

/-- Exact multiplicative incidence identity for cubes through a distinct pair `(x, y)`:
`#C_{x,y} * (q^n - 1) = #C_x * (q^3 - 1)`. -/
theorem card_cubesThroughPair_mul [Fintype F] {n : ℕ} (hn : 3 ≤ n) {x y : Fin n → F}
    (hxy : y ≠ x) [Fintype (cubesThroughPair F x y)] [Fintype (cubesThrough F x)] :
    Fintype.card (cubesThroughPair F x y) * (Fintype.card F ^ n - 1) =
      Fintype.card (cubesThrough F x) * (Fintype.card F ^ 3 - 1) := by
  rw [card_cubesThroughPair_eq (by omega) hxy, card_cubesThrough]
  exact (card_linSubspace_mul_pow_sub_one (F := F) (n := n) (k := 3) (by omega) (by omega)).symm

/-- Exact count of cubes in `C_x` containing a single point `y ≠ x`. -/
theorem card_cubesThrough_containing_mul [Fintype F] {n : ℕ} (hn : 3 ≤ n) {x y : Fin n → F}
    (hxy : y ≠ x) [Fintype (cubesThrough F x)]
    [DecidablePred fun C : cubesThrough F x ↦ y ∈ C.1.carrier] :
    #(Finset.univ.filter fun C : cubesThrough F x ↦ y ∈ C.1.carrier) *
        (Fintype.card F ^ n - 1) =
      Fintype.card (cubesThrough F x) * (Fintype.card F ^ 3 - 1) := by
  classical
  let e : {C : cubesThrough F x // y ∈ C.1.carrier} ≃ cubesThroughPair F x y :=
    { toFun := fun C ↦ ⟨C.1.1, C.1.2, C.2⟩
      invFun := fun C ↦ ⟨⟨C.1, C.2.1⟩, C.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : #(Finset.univ.filter fun C : cubesThrough F x ↦ y ∈ C.1.carrier) =
      Fintype.card (cubesThroughPair F x y) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e]
  rw [hcard]
  exact card_cubesThroughPair_mul hn hxy

/-- Exact multiplicative incidence identity for cubes in `C_x` containing two points `y₁, y₂ ≠ x`
not collinear with `x`:
`#{C ∈ C_x | y₁ ∈ C ∧ y₂ ∈ C} * (q^n - 1) * (q^n - q) = #C_x * (q^3 - 1) * (q^3 - q)`. -/
theorem card_cubesThrough_containing_two_mul [Fintype F] {n : ℕ} (hn : 3 ≤ n) {x y₁ y₂ : Fin n → F}
    (hy₁ : y₁ ≠ x) (hy₂ : y₂ ≠ x)
    (hnc : Submodule.span F ({y₁ - x} : Set (Fin n → F)) ≠ Submodule.span F {y₂ - x})
    [Fintype (cubesThrough F x)]
    [DecidablePred fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier] :
    #(Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) *
        (Fintype.card F ^ n - 1) * (Fintype.card F ^ n - Fintype.card F) =
      Fintype.card (cubesThrough F x) *
        (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) := by
  classical
  set q := Fintype.card F
  have hne₁ : y₁ - x ≠ 0 := sub_ne_zero.mpr hy₁
  have hne₂ : y₂ - x ≠ 0 := sub_ne_zero.mpr hy₂
  have hnotmem : y₂ - x ∉ Submodule.span F ({y₁ - x} : Set (Fin n → F)) := by
    intro hmem
    apply hnc
    have hle : Submodule.span F ({y₂ - x} : Set (Fin n → F)) ≤ Submodule.span F {y₁ - x} :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton hne₂).trans (finrank_span_singleton hne₁).symm)).symm
  have hdimP : Module.finrank F (Submodule.span F ({y₁ - x, y₂ - x} : Set (Fin n → F))) = 2 := by
    have hpair : Submodule.span F ({y₁ - x, y₂ - x} : Set (Fin n → F)) =
        Submodule.span F {y₁ - x} ⊔ Submodule.span F {y₂ - x} := by
      have hunion : ({y₁ - x, y₂ - x} : Set (Fin n → F)) = {y₁ - x} ∪ {y₂ - x} := rfl
      rw [hunion, Submodule.span_union]
    rw [hpair]
    have hinf : Submodule.span F ({y₁ - x} : Set (Fin n → F)) ⊓ Submodule.span F {y₂ - x} = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hv₁, hv₂⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv₂
      obtain ⟨c, rfl⟩ := hv₂
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hnotmem
        have := Submodule.smul_mem _ c⁻¹ hv₁
        simpa [smul_smul, inv_mul_cancel₀ hc] using this
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F ({y₁ - x} : Set (Fin n → F))) (Submodule.span F {y₂ - x})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne₁,
      finrank_span_singleton hne₂] at hadd
    exact hadd
  let P : LinSubspace F (Fin n → F) 2 := ⟨Submodule.span F {y₁ - x, y₂ - x}, hdimP⟩
  let e1 : {C : cubesThrough F x // y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier} ≃
      {W : LinSubspace F (Fin n → F) 3 // P.carrier ≤ W.carrier} :=
    { toFun := fun C ↦
        ⟨⟨C.1.1.carrier.direction, C.1.1.direction_finrank_eq⟩, by
          rw [Submodule.span_le]
          intro v hv
          rcases hv with rfl | rfl
          · exact AffineSubspace.vsub_mem_direction C.2.1 C.1.2
          · exact AffineSubspace.vsub_mem_direction C.2.2 C.1.2⟩
      invFun := fun W ↦
        ⟨⟨⟨AffineSubspace.mk' x W.1.carrier, ⟨x, AffineSubspace.self_mem_mk' x W.1.carrier⟩, by
            rw [AffineSubspace.direction_mk', W.1.finrank_eq]⟩,
          AffineSubspace.self_mem_mk' x W.1.carrier⟩,
          by
            rw [AffineSubspace.mem_mk']
            exact W.2 (Submodule.subset_span (by simp)),
          by
            rw [AffineSubspace.mem_mk']
            exact W.2 (Submodule.subset_span (by simp))⟩
      left_inv := fun C ↦ Subtype.ext (Subtype.ext (AffSubspace.ext (AffineSubspace.mk'_eq C.1.2)))
      right_inv := fun W ↦ Subtype.ext (LinSubspace.ext (AffineSubspace.direction_mk' x _)) }
  have hdimQ : Module.finrank F ((Fin n → F) ⧸ P.carrier) = n - 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank P.carrier
    rw [P.finrank_eq, Module.finrank_fin_fun] at h1; omega
  have hcard : #(Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧
      y₂ ∈ C.1.carrier) =
      Fintype.card (LinSubspace F (Fin (n - 2) → F) 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e1,
      Fintype.card_congr (linAboveEquivQuot (by omega : 2 ≤ 3) P)]
    exact card_linSubspace_eq_of_finrank_eq (by rw [hdimQ, Module.finrank_fin_fun]) 1
  rw [hcard, card_cubesThrough]
  have hstep1 := card_linSubspace_mul_pow_sub_one (F := F) (n := n) (k := 3) (by omega) (by omega)
  have hstep2 := card_linSubspace_mul_pow_sub_one (F := F) (n := n - 1) (k := 2)
    (by omega) (by omega)
  have hn2 : n - 1 - 1 = n - 2 := by omega
  rw [hn2] at hstep2
  have hq3 : q ^ 3 - q = q * (q ^ 2 - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  have hqn : q ^ n - q = q * (q ^ (n - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', show n - 1 + 1 = n by omega]
  rw [hq3, hqn]
  calc
    Fintype.card (LinSubspace F (Fin (n - 2) → F) 1) * (q ^ n - 1) * (q * (q ^ (n - 1) - 1))
        = (Fintype.card (LinSubspace F (Fin (n - 2) → F) 1) * (q ^ (n - 1) - 1)) *
            (q ^ n - 1) * q := by ring
    _ = (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) * (q ^ 2 - 1)) *
          (q ^ n - 1) * q := by rw [← hstep2]
    _ = (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) * (q ^ n - 1)) *
          (q * (q ^ 2 - 1)) := by ring
    _ = (Fintype.card (LinSubspace F (Fin n → F) 3) * (q ^ 3 - 1)) *
          (q * (q ^ 2 - 1)) := by rw [← hstep1]

/-! ### 2. Variance Analysis (`lem:var_analysis`) -/

/-- For a fixed point `x` and set `Y : Finset (Fin n → F)` with `x ∉ Y`, let `z(C) = |C ∩ Y|`.
**Lemma `lem:var_analysis` (`main4.tex:748-771`)** (with exact `q^n - 1` denominator for
`y ∈ 𝔽_q^n \ {x}`):
1. `E_{C ∈ C_x}[z(C)] = (|Y| / (q^n - 1)) * (q^3 - 1)`.
2. `Var_{C ∈ C_x}[z(C)] ≤ (|Y| / (q^n - 1)) * (q - 1) * (q^3 - 1) ≤ (|Y| / q^n) * q^4 ≤
  2 * (|Y| / q^n) * q^4`. -/
theorem var_analysis [Fintype F] {n : ℕ} (hn : 4 ≤ n) (x : Fin n → F) (Y : Finset (Fin n → F))
    (hxY : x ∉ Y) [Fintype (cubesThrough F x)]
    [∀ C : cubesThrough F x, DecidablePred fun y : Fin n → F ↦ y ∈ C.1.carrier] :
    let q : ℝ := (Fintype.card F : ℝ)
    let N : ℝ := (Fintype.card (cubesThrough F x) : ℝ)
    let z : cubesThrough F x → ℝ := fun C ↦ (#(Y.filter fun y ↦ y ∈ C.1.carrier) : ℝ)
    let mean : ℝ := (∑ C : cubesThrough F x, z C) / N
    let var : ℝ := (∑ C : cubesThrough F x, (z C - mean) ^ 2) / N
    mean = ((Y.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1) ∧
    var ≤ ((Y.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1) ∧
    var ≤ 2 * ((Y.card : ℝ) / q ^ n) * q ^ 4 := by
  classical
  set qN := Fintype.card F
  set q : ℝ := (qN : ℝ)
  set Nnat := Fintype.card (cubesThrough F x)
  set N : ℝ := (Nnat : ℝ)
  have hq : 2 ≤ qN := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hNposNat : 0 < Nnat := by
    rw [show Nnat = Fintype.card (LinSubspace F (Fin n → F) 3) from card_cubesThrough x]
    exact card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hNpos : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hNposNat
  have hqn_gt : (1 : ℝ) < q ^ n := by
    have h2 : 2 ≤ qN ^ n :=
      (by simpa using hq : 2 ≤ qN ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2R : (2 : ℝ) ≤ q ^ n := by dsimp only [q]; exact_mod_cast h2
    linarith
  have hq3_gt : (1 : ℝ) < q ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hqR 3
    linarith
  have hqn_sub_pos : (0 : ℝ) < q ^ n - 1 := by linarith
  have hqnq_pos : (0 : ℝ) < q ^ n - q := by
    have h1 : q ^ 2 ≤ q ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  let z : cubesThrough F x → ℝ := fun C ↦ (#(Y.filter fun y ↦ y ∈ C.1.carrier) : ℝ)
  let mean : ℝ := (∑ C : cubesThrough F x, z C) / N
  let var : ℝ := (∑ C : cubesThrough F x, (z C - mean) ^ 2) / N
  set p1 : ℝ := (q ^ 3 - 1) / (q ^ n - 1)
  have hp1_eq : ∀ y ∈ Y,
      (#(Finset.univ.filter fun C : cubesThrough F x ↦ y ∈ C.1.carrier) : ℝ) = N * p1 := by
    intro y hy
    have hxy : y ≠ x := fun h ↦ hxY (h ▸ hy)
    have hnat := card_cubesThrough_containing_mul (F := F) (by omega) hxy
    have hR : (#(Finset.univ.filter fun C : cubesThrough F x ↦ y ∈ C.1.carrier) : ℝ) *
        (q ^ n - 1) = N * (q ^ 3 - 1) := by
      have h1 : 1 ≤ qN ^ n := Nat.one_le_pow n qN (by omega)
      have h2 : 1 ≤ qN ^ 3 := Nat.one_le_pow 3 qN (by omega)
      have hcast : ((#(Finset.univ.filter fun C : cubesThrough F x ↦ y ∈ C.1.carrier) *
          (qN ^ n - 1) : ℕ) : ℝ) = ((Nnat * (qN ^ 3 - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, q, N] using hcast
    dsimp only [p1]
    rw [mul_div_assoc', eq_div_iff (ne_of_gt hqn_sub_pos)]
    exact hR
  -- Part 1: exact mean
  have hsum_z : ∑ C : cubesThrough F x, z C = (Y.card : ℝ) * (N * p1) := by
    have hrew : ∀ C : cubesThrough F x,
        z C = ∑ y ∈ Y, if y ∈ C.1.carrier then (1 : ℝ) else 0 := fun C ↦ by
      simp [z, Finset.sum_boole]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ Y, (∑ C : cubesThrough F x, if y ∈ C.1.carrier then (1 : ℝ) else 0) =
        N * p1 := fun y hy ↦ by
      simpa [Finset.sum_boole] using hp1_eq y hy
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hmean : mean = ((Y.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1) := by
    dsimp only [mean]
    rw [hsum_z, show (Y.card : ℝ) * (N * p1) = N * ((Y.card : ℝ) * p1) by ring,
      mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
    dsimp only [p1]; ring
  -- Part 2: exact second moment expansion & negative covariance on non-collinear pairs
  have hvar_eq : var = (∑ C : cubesThrough F x, (z C) ^ 2) / N - mean ^ 2 := by
    have hexp : ∀ C : cubesThrough F x, (z C - mean) ^ 2 =
        (z C) ^ 2 - 2 * mean * z C + mean ^ 2 := fun _ ↦ by ring
    dsimp only [var]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmean_sum : ∑ C : cubesThrough F x, z C = N * mean := by
      dsimp only [mean]; exact (mul_div_cancel₀ _ (ne_of_gt hNpos)).symm
    change ((∑ C : cubesThrough F x, z C ^ 2) - 2 * mean * (∑ C : cubesThrough F x, z C) +
        N * mean ^ 2) / N = _
    rw [hmean_sum]
    field_simp
    ring
  have hsum_z2 : (∑ C : cubesThrough F x, (z C) ^ 2) / N =
      ∑ y₁ ∈ Y, ∑ y₂ ∈ Y,
        (#(Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) /
          N := by
    have hzsq : ∀ C : cubesThrough F x, (z C) ^ 2 =
        ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, if y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier then (1 : ℝ) else 0 := fun C ↦ by
      have hz1 : z C = ∑ y ∈ Y, if y ∈ C.1.carrier then (1 : ℝ) else 0 := by
        simp [z, Finset.sum_boole]
      rw [sq, hz1, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
      by_cases h1 : y₁ ∈ C.1.carrier <;> by_cases h2 : y₂ ∈ C.1.carrier <;> simp [h1, h2]
    simp_rw [hzsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [← Finset.sum_div]
    simp [Finset.sum_boole]
  have hmean2 : mean ^ 2 = ∑ _y₁ ∈ Y, ∑ _y₂ ∈ Y, p1 ^ 2 := by
    have hmp : mean = (Y.card : ℝ) * p1 := by rw [hmean]; dsimp only [p1]; ring
    rw [hmp, mul_pow, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcov_noncollin : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      Submodule.span F ({y₁ - x} : Set (Fin n → F)) ≠ Submodule.span F {y₂ - x} →
      (#(Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) /
          N - p1 ^ 2 ≤ 0 := by
    intro y₁ hy₁ y₂ hy₂ hnc
    have hxy₁ : y₁ ≠ x := fun h ↦ hxY (h ▸ hy₁)
    have hxy₂ : y₂ ≠ x := fun h ↦ hxY (h ▸ hy₂)
    have hnat := card_cubesThrough_containing_two_mul (F := F) (by omega) hxy₁ hxy₂ hnc
    have h1 : 1 ≤ qN ^ n := Nat.one_le_pow n qN (by omega)
    have h2 : qN ≤ qN ^ n := by
      calc qN = qN ^ 1 := (pow_one qN).symm
        _ ≤ qN ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ qN ^ 3 := Nat.one_le_pow 3 qN (by omega)
    have h4 : qN ≤ qN ^ 3 := by
      calc qN = qN ^ 1 := (pow_one qN).symm
        _ ≤ qN ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hR : (#(Finset.univ.filter fun C : cubesThrough F x ↦
          y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) * (q ^ n - 1) * (q ^ n - q) =
        N * (q ^ 3 - 1) * (q ^ 3 - q) := by
      have hcast : ((#(Finset.univ.filter fun C : cubesThrough F x ↦
          y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) * (qN ^ n - 1) * (qN ^ n - qN) : ℕ) : ℝ) =
          ((Nnat * (qN ^ 3 - 1) * (qN ^ 3 - qN) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
        q, N] using hcast
    have hval : (#(Finset.univ.filter fun C : cubesThrough F x ↦
          y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) / N =
        ((q ^ 3 - 1) * (q ^ 3 - q)) / ((q ^ n - 1) * (q ^ n - q)) := by
      rw [div_eq_div_iff (ne_of_gt hNpos) (ne_of_gt (mul_pos hqn_sub_pos hqnq_pos))]
      linarith
    rw [hval, sub_nonpos]
    dsimp only [p1]
    rw [div_pow, div_le_div_iff₀ (mul_pos hqn_sub_pos hqnq_pos) (sq_pos_of_pos hqn_sub_pos)]
    have hq4 : q ^ 4 ≤ q ^ n := pow_le_pow_right₀ (by linarith) hn
    have hq3_le_qn : q ^ 3 ≤ q ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    have hstep : (q ^ 3 - q) * (q ^ n - 1) ≤ (q ^ 3 - 1) * (q ^ n - q) := by nlinarith
    have hfac : (q ^ 3 - 1) * (q ^ n - 1) ≥ 0 := by positivity
    calc
      (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ n - 1) ^ 2
          = ((q ^ 3 - 1) * (q ^ n - 1)) * ((q ^ 3 - q) * (q ^ n - 1)) := by ring
      _ ≤ ((q ^ 3 - 1) * (q ^ n - 1)) * ((q ^ 3 - 1) * (q ^ n - q)) :=
            mul_le_mul_of_nonneg_left hstep hfac
      _ = (q ^ 3 - 1) ^ 2 * ((q ^ n - 1) * (q ^ n - q)) := by ring
  have hcov_collin : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      (#(Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) /
          N - p1 ^ 2 ≤ p1 := by
    intro y₁ hy₁ y₂ _
    have hsub : (Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier ∧
      y₂ ∈ C.1.carrier) ⊆
        Finset.univ.filter fun C : cubesThrough F x ↦ y₁ ∈ C.1.carrier := by
      intro C hC; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢; exact hC.1
    have hle : (#(Finset.univ.filter fun C : cubesThrough F x ↦
        y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) / N ≤ p1 := by
      rw [div_le_iff₀ hNpos, mul_comm, ← hp1_eq y₁ hy₁]
      exact_mod_cast Finset.card_le_card hsub
    have hp1sq : 0 ≤ p1 ^ 2 := sq_nonneg _
    linarith
  have hcollin_card : ∀ y₁ ∈ Y,
      #(Y.filter fun y₂ ↦
        Submodule.span F ({y₁ - x} : Set (Fin n → F)) = Submodule.span F {y₂ - x}) ≤ qN - 1 := by
    intro y₁ hy₁
    have hxy₁ : y₁ ≠ x := fun h ↦ hxY (h ▸ hy₁)
    let S := Y.filter fun y₂ ↦
      Submodule.span F ({y₁ - x} : Set (Fin n → F)) = Submodule.span F {y₂ - x}
    let f : F → Fin n → F := fun c ↦ x + c • (y₁ - x)
    have hsub : S ⊆ (Finset.univ.erase (0 : F)).image f := by
      intro y₂ hy₂
      have ⟨hy₂Y, hspan⟩ := Finset.mem_filter.mp hy₂
      have hxy₂ : y₂ ≠ x := fun h ↦ hxY (h ▸ hy₂Y)
      have hmem : y₂ - x ∈ Submodule.span F ({y₁ - x} : Set (Fin n → F)) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 : c ≠ 0 := by
        intro h0; subst h0; simp only [zero_smul] at hc
        exact hxy₂ (sub_eq_zero.mp hc.symm)
      refine Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩, ?_⟩
      dsimp only [f]; rw [hc, add_sub_cancel]
    calc
      S.card ≤ ((Finset.univ.erase (0 : F)).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase (0 : F)).card := Finset.card_image_le
      _ = qN - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hvar_sharp : var ≤ ((Y.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1) := by
    rw [hvar_eq, hsum_z2, hmean2, ← Finset.sum_sub_distrib]
    have hterm : ∀ y₁ ∈ Y,
        ((∑ y₂ ∈ Y, (#(Finset.univ.filter fun C : cubesThrough F x ↦
            y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) / N) - ∑ _y₂ ∈ Y, p1 ^ 2) ≤
          (q - 1) * p1 := by
      intro y₁ hy₁
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ y₂ ∈ Y, ((#(Finset.univ.filter fun C : cubesThrough F x ↦
              y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) / N - p1 ^ 2)
            ≤ ∑ y₂ ∈ Y, if Submodule.span F ({y₁ - x} : Set (Fin n → F)) =
                Submodule.span F {y₂ - x} then p1 else 0 := by
              refine Finset.sum_le_sum fun y₂ hy₂ ↦ ?_
              split_ifs with hcol
              · exact hcov_collin y₁ hy₁ y₂ hy₂
              · exact hcov_noncollin y₁ hy₁ y₂ hy₂ hcol
        _ = (#(Y.filter fun y₂ ↦
              Submodule.span F ({y₁ - x} : Set (Fin n → F)) = Submodule.span F {y₂ - x}) : ℝ) *
              p1 := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        _ ≤ (q - 1) * p1 := by
              have hle : (#(Y.filter fun y₂ ↦
                  Submodule.span F ({y₁ - x} : Set (Fin n → F)) =
                    Submodule.span F {y₂ - x}) : ℝ) ≤ q - 1 := by
                have := hcollin_card y₁ hy₁
                have h1 : 1 ≤ qN := by omega
                have hcast : ((#(Y.filter fun y₂ ↦
                    Submodule.span F ({y₁ - x} : Set (Fin n → F)) =
                      Submodule.span F {y₂ - x}) : ℕ) : ℝ) ≤ ((qN - 1 : ℕ) : ℝ) := by
                  exact_mod_cast this
                simpa [Nat.cast_sub h1, q] using hcast
              exact mul_le_mul_of_nonneg_right hle (by dsimp only [p1]; positivity)
    calc
      ∑ y₁ ∈ Y, ((∑ y₂ ∈ Y, (#(Finset.univ.filter fun C : cubesThrough F x ↦
            y₁ ∈ C.1.carrier ∧ y₂ ∈ C.1.carrier) : ℝ) / N) - ∑ _y₂ ∈ Y, p1 ^ 2)
          ≤ ∑ _y₁ ∈ Y, (q - 1) * p1 := Finset.sum_le_sum hterm
      _ = (Y.card : ℝ) * ((q - 1) * p1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Y.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1) := by dsimp only [p1]; ring
  have hvar_paper : var ≤ 2 * ((Y.card : ℝ) / q ^ n) * q ^ 4 := by
    refine hvar_sharp.trans ?_
    have hqn_pos : (0 : ℝ) < q ^ n := by positivity
    have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
    have hratio : ((q - 1) * (q ^ 3 - 1)) / (q ^ n - 1) ≤ (2 * q ^ 4) / q ^ n := by
      rw [div_le_div_iff₀ hqn_sub_pos hqn_pos]
      have h1 : (q - 1) * (q ^ 3 - 1) ≤ q ^ 4 := by nlinarith
      have h2 : q ^ n ≤ 2 * (q ^ n - 1) := by linarith
      calc
        (q - 1) * (q ^ 3 - 1) * q ^ n
            ≤ q ^ 4 * (2 * (q ^ n - 1)) :=
              mul_le_mul h1 h2 (le_of_lt hqn_pos) (by positivity)
        _ = 2 * q ^ 4 * (q ^ n - 1) := by ring
    calc
      ((Y.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1)
          = (Y.card : ℝ) * (((q - 1) * (q ^ 3 - 1)) / (q ^ n - 1)) := by ring
      _ ≤ (Y.card : ℝ) * ((2 * q ^ 4) / q ^ n) := mul_le_mul_of_nonneg_left hratio hYnn
      _ = 2 * ((Y.card : ℝ) / q ^ n) * q ^ 4 := by ring
  exact ⟨hmean, hvar_sharp, hvar_paper⟩

/-! ### 3. Measure-Bump Bound (`lm: bump up`) -/

/-- Helper restriction of a family `F_x ⊆ C_x` to cubes also containing `y`. -/
noncomputable def restrictCubesThrough [Fintype F] {n : ℕ} {x : Fin n → F}
    (F_x : Finset (cubesThrough F x)) (y : Fin n → F) : Finset (cubesThroughPair F x y) := by
  classical
  exact Finset.univ.filter fun C : cubesThroughPair F x y ↦ ⟨C.1, C.2.1⟩ ∈ F_x

/-- Membership characterization for `restrictCubesThrough`. -/
theorem mem_restrictCubesThrough [Fintype F] {n : ℕ} {x : Fin n → F}
    (F_x : Finset (cubesThrough F x)) (y : Fin n → F) (C : cubesThroughPair F x y) :
    C ∈ restrictCubesThrough F_x y ↔ ⟨C.1, C.2.1⟩ ∈ F_x := by
  classical
  unfold restrictCubesThrough
  simp

/-- **Lemma `lm: bump up` (`main4.tex:742-789`)**:
for `4 ≤ n`, a family `F_x ⊆ C_x` with positive density `η = μ_x(F_x) > 0`, and `c > 1`,
let `Y_c = {y ≠ x | μ_{x,y}(F_x ∩ C_y) ≥ c * η}`. Then both the punctured measure
`|Y_c| / (q^n - 1)` and the ambient measure `|Y_c| / q^n` are at most
`1 / ((c - 1)^2 * η * q^2) ≤ 4 / ((c - 1)^2 * η * q^2)`. -/
theorem bump_up [Fintype F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n) (x : Fin n → F)
    (F_x : Finset (cubesThrough F x)) (hη : 0 < muThrough x F_x) {c : ℝ} (hc : 1 < c)
    [DecidablePred fun y : Fin n → F ↦
      c * muThrough x F_x ≤ muThroughPair x y (restrictCubesThrough F_x y)] :
    let q : ℝ := (Fintype.card F : ℝ)
    let η : ℝ := muThrough x F_x
    let Y_c : Finset (Fin n → F) := (Finset.univ.erase x).filter fun y ↦
      c * η ≤ muThroughPair x y (restrictCubesThrough F_x y)
    (Y_c.card : ℝ) / (q ^ n - 1) ≤ 1 / ((c - 1) ^ 2 * η * q ^ 2) ∧
    (Y_c.card : ℝ) / q ^ n ≤ 4 / ((c - 1) ^ 2 * η * q ^ 2) := by
  classical
  set qN := Fintype.card F
  set q : ℝ := (qN : ℝ)
  set η : ℝ := muThrough x F_x
  set Y_c : Finset (Fin n → F) := (Finset.univ.erase x).filter fun y ↦
    c * η ≤ muThroughPair x y (restrictCubesThrough F_x y)
  have hq : 2 ≤ qN := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqn_gt : (1 : ℝ) < q ^ n := by
    have h2 : 2 ≤ qN ^ n :=
      (by simpa using hq : 2 ≤ qN ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2R : (2 : ℝ) ≤ q ^ n := by dsimp only [q]; exact_mod_cast h2
    linarith
  have hqn_sub_pos : (0 : ℝ) < q ^ n - 1 := by linarith
  have hq3_sub_pos : (0 : ℝ) < q ^ 3 - 1 := by
    have : (2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hqR 3
    linarith
  have hden_pos : (0 : ℝ) < (c - 1) ^ 2 * η * q ^ 2 := by
    have hc1 : 0 < c - 1 := by linarith
    positivity
  have hfirst : (Y_c.card : ℝ) / (q ^ n - 1) ≤ 1 / ((c - 1) ^ 2 * η * q ^ 2) := by
    by_cases hY0 : Y_c.card = 0
    · rw [hY0, Nat.cast_zero, zero_div]; positivity
    have hYpos : (0 : ℝ) < (Y_c.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY0
    set Nnat := Fintype.card (cubesThrough F x)
    set N : ℝ := (Nnat : ℝ)
    set Mnat := Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)
    set M : ℝ := (Mnat : ℝ)
    have hNposNat : 0 < Nnat := by
      rw [show Nnat = Fintype.card (LinSubspace F (Fin n → F) 3) from card_cubesThrough x]
      exact card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    have hNpos : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hNposNat
    have hMposNat : 0 < Mnat :=
      card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    have hMpos : (0 : ℝ) < M := by dsimp only [M]; exact_mod_cast hMposNat
    have hMN : M * (q ^ n - 1) = N * (q ^ 3 - 1) := by
      have h1 : 1 ≤ qN ^ n := Nat.one_le_pow n qN (by omega)
      have h2 : 1 ≤ qN ^ 3 := Nat.one_le_pow 3 qN (by omega)
      have hstep := card_linSubspace_mul_pow_sub_one (F := F) (n := n) (k := 3)
        (by omega) (by omega)
      have hNeq : Nnat = Fintype.card (LinSubspace F (Fin n → F) 3) := card_cubesThrough x
      have hcast : ((Mnat * (qN ^ n - 1) : ℕ) : ℝ) = ((Nnat * (qN ^ 3 - 1) : ℕ) : ℝ) := by
        rw [hNeq]; exact_mod_cast hstep.symm
      simpa [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, q, N, M] using hcast
    have hxY : x ∉ Y_c := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have ⟨hmean, hvar, _⟩ := var_analysis hn x Y_c hxY
    let z : cubesThrough F x → ℝ := fun C ↦ (#(Y_c.filter fun y ↦ y ∈ C.1.carrier) : ℝ)
    let mean : ℝ := (∑ C : cubesThrough F x, z C) / N
    let ν : cubesThrough F x → ℝ := fun C ↦ z C / ((Y_c.card : ℝ) * M)
    -- `∑_{C ∈ F_x} ν(C) = (1/|Y_c|) ∑_{y ∈ Y_c} μ_{x,y}(F_x ∩ C_y) ≥ c * η`
    have hν_ge : c * η ≤ ∑ C ∈ F_x, ν C := by
      have hdouble : ∑ C ∈ F_x, z C =
          ∑ y ∈ Y_c, ((restrictCubesThrough F_x y).card : ℝ) := by
        have hz : ∀ C : cubesThrough F x,
            z C = ∑ y ∈ Y_c, if y ∈ C.1.carrier then (1 : ℝ) else 0 := fun C ↦ by
          simp [z, Finset.sum_boole]
        simp_rw [hz]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hbij : #(F_x.filter fun C ↦ y ∈ C.1.carrier) = (restrictCubesThrough F_x y).card := by
          refine Finset.card_bij (fun C hC ↦ ⟨C.1, C.2, (Finset.mem_filter.mp hC).2⟩)
            (fun C hC ↦ by
              simp only [restrictCubesThrough, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (Finset.mem_filter.mp hC).1)
            (fun C₁ _ C₂ _ h ↦ Subtype.ext (congrArg (fun C : cubesThroughPair F x y ↦ C.1) h))
            (fun C hC ↦ ⟨⟨C.1, C.2.1⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).2, C.2.2⟩, rfl⟩)
        rw [Finset.sum_boole]
        exact_mod_cast hbij
      have hsum_ν : ∑ C ∈ F_x, ν C =
          (∑ y ∈ Y_c, muThroughPair x y (restrictCubesThrough F_x y)) / (Y_c.card : ℝ) := by
        dsimp only [ν]
        rw [← Finset.sum_div, hdouble]
        have hcard_y : ∀ y ∈ Y_c,
            Fintype.card (cubesThroughPair F x y) = Mnat := fun y hy ↦
          card_cubesThroughPair_eq (by omega)
            (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
        have hrew : ∑ y ∈ Y_c, muThroughPair x y (restrictCubesThrough F_x y) =
            (∑ y ∈ Y_c, ((restrictCubesThrough F_x y).card : ℝ)) / M := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [muThroughPair_eq, hcard_y y hy]
        rw [hrew, div_div, mul_comm M]
      rw [hsum_ν, le_div_iff₀ hYpos]
      calc
        c * η * (Y_c.card : ℝ) = ∑ _y ∈ Y_c, c * η := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Y_c, muThroughPair x y (restrictCubesThrough F_x y) :=
          Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
    -- Express `1 / N = mean / (|Y_c| * M)`
    have hmean_div : mean / ((Y_c.card : ℝ) * M) = 1 / N := by
      have hme : mean = ((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1) := hmean
      rw [hme, div_eq_div_iff (ne_of_gt (mul_pos hYpos hMpos)) (ne_of_gt hNpos)]
      have h1 : ((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1) * N =
          (Y_c.card : ℝ) * (N * (q ^ 3 - 1)) / (q ^ n - 1) := by ring
      rw [h1, ← hMN]
      field_simp
    -- Cauchy–Schwarz on `∑_{C ∈ F_x} (ν C - 1 / N)`
    have hdiff_ge : (c - 1) * η ≤ ∑ C ∈ F_x, (ν C - 1 / N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hη_eq : (F_x.card : ℝ) * (1 / N) = η := by
        dsimp only [η]; rw [muThrough_eq]; ring
      rw [hη_eq]; linarith
    have hcs : ((c - 1) * η) ^ 2 ≤
        (F_x.card : ℝ) * ∑ C ∈ F_x, (ν C - 1 / N) ^ 2 := by
      have hc1η : 0 ≤ (c - 1) * η := by nlinarith
      have hsq1 : ((c - 1) * η) ^ 2 ≤ (∑ C ∈ F_x, (ν C - 1 / N)) ^ 2 :=
        pow_le_pow_left₀ hc1η hdiff_ge 2
      have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq F_x (fun _ ↦ (1 : ℝ)) (fun C ↦ ν C - 1 / N)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq2
      exact hsq1.trans hsq2
    have hsum_sq_le : ∑ C ∈ F_x, (ν C - 1 / N) ^ 2 ≤
        (∑ C : cubesThrough F x, (z C - mean) ^ 2) / ((Y_c.card : ℝ) * M) ^ 2 := by
      have hsub : ∑ C ∈ F_x, (ν C - 1 / N) ^ 2 ≤ ∑ C : cubesThrough F x, (ν C - 1 / N) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      refine hsub.trans_eq ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp only [ν]
      rw [← hmean_div, ← sub_div, div_pow]
    have hvar_bound : (∑ C : cubesThrough F x, (z C - mean) ^ 2) ≤
        N * (((Y_c.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1)) := by
      have hv : (∑ C : cubesThrough F x, (z C - mean) ^ 2) / N ≤
          ((Y_c.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1) := hvar
      rwa [div_le_iff₀ hNpos, mul_comm] at hv
    have hFx_eq : (F_x.card : ℝ) = η * N := by
      dsimp only [η]; rw [muThrough_eq]; exact (div_mul_cancel₀ _ (ne_of_gt hNpos)).symm
    have hM2 : M ^ 2 = (N * (q ^ 3 - 1) / (q ^ n - 1)) ^ 2 := by
      have hM_eq : M = N * (q ^ 3 - 1) / (q ^ n - 1) := by
        rw [eq_div_iff (ne_of_gt hqn_sub_pos)]; exact hMN
      rw [hM_eq]
    have hcomb : ((c - 1) * η) ^ 2 ≤
        η * (q - 1) / (((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1)) := by
      calc
        ((c - 1) * η) ^ 2
            ≤ (F_x.card : ℝ) *
                ((∑ C : cubesThrough F x, (z C - mean) ^ 2) / ((Y_c.card : ℝ) * M) ^ 2) :=
              hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _))
        _ ≤ (η * N) *
              ((N * (((Y_c.card : ℝ) / (q ^ n - 1)) * (q - 1) * (q ^ 3 - 1))) /
                ((Y_c.card : ℝ) * M) ^ 2) := by
              rw [hFx_eq]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hvar_bound (sq_nonneg _)) (by positivity)
        _ = η * (q - 1) / (((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 3 - 1)) := by
              rw [mul_pow, hM2]
              field_simp
    have hq3_fac : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by ring
    have hq1_pos : (0 : ℝ) < q - 1 := by linarith
    have hq2_le : q ^ 2 ≤ q ^ 2 + q + 1 := by linarith
    have hYc_pos : (0 : ℝ) < (Y_c.card : ℝ) / (q ^ n - 1) := div_pos hYpos hqn_sub_pos
    rw [hq3_fac] at hcomb
    have hcomb2 : ((c - 1) * η) ^ 2 * (((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 2 + q + 1)) ≤ η := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) <
        ((Y_c.card : ℝ) / (q ^ n - 1)) * ((q - 1) * (q ^ 2 + q + 1)))).mp hcomb
      have h2 : ((c - 1) * η) ^ 2 * (((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 2 + q + 1)) * (q - 1) ≤
          η * (q - 1) := by linarith
      exact le_of_mul_le_mul_right h2 hq1_pos
    rw [le_div_iff₀ hden_pos]
    have hstep : ((Y_c.card : ℝ) / (q ^ n - 1)) * ((c - 1) ^ 2 * η * q ^ 2) * η ≤ 1 * η := by
      have hmul : ((c - 1) * η) ^ 2 * (((Y_c.card : ℝ) / (q ^ n - 1)) * q ^ 2) ≤
          ((c - 1) * η) ^ 2 * (((Y_c.card : ℝ) / (q ^ n - 1)) * (q ^ 2 + q + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2_le (le_of_lt hYc_pos))
          (sq_nonneg _)
      nlinarith
    exact le_of_mul_le_mul_right hstep hη
  dsimp only
  refine ⟨by convert hfirst, ?_⟩
  have h1 : (Y_c.card : ℝ) / q ^ n ≤ (Y_c.card : ℝ) / (q ^ n - 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqn_sub_pos (by linarith)
  have h2 : 1 / ((c - 1) ^ 2 * η * q ^ 2) ≤ 4 / ((c - 1) ^ 2 * η * q ^ 2) :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hden_pos)
  convert h1.trans (hfirst.trans h2)

/-- Strict-inequality corollary of `bump_up` matching the literal wording of Lemma `lm: bump up`
(`main4.tex:743`): `{y ≠ x | μ_{x,y}(F_x ∩ C_y) > c * η}` has ambient measure
`≤ 4 / ((c - 1)^2 * η * q^2)`. -/
theorem bump_up_strict [Fintype F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n) (x : Fin n → F)
    (F_x : Finset (cubesThrough F x))
    (hη : 0 < muThrough x F_x) {c : ℝ} (hc : 1 < c)
    [DecidablePred fun y : Fin n → F ↦
      c * muThrough x F_x < muThroughPair x y (restrictCubesThrough F_x y)] :
    let q : ℝ := (Fintype.card F : ℝ)
    let η : ℝ := muThrough x F_x
    let Y_c : Finset (Fin n → F) := (Finset.univ.erase x).filter fun y ↦
      c * η < muThroughPair x y (restrictCubesThrough F_x y)
    (Y_c.card : ℝ) / q ^ n ≤ 4 / ((c - 1) ^ 2 * η * q ^ 2) := by
  classical
  dsimp only
  have hsub : ((Finset.univ.erase x).filter fun y ↦
      c * muThrough x F_x < muThroughPair x y (restrictCubesThrough F_x y)) ⊆
      (Finset.univ.erase x).filter fun y ↦
        c * muThrough x F_x ≤ muThroughPair x y (restrictCubesThrough F_x y) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, le_of_lt hy.2⟩
  have hle : ((#((Finset.univ.erase x).filter fun y ↦
        c * muThrough x F_x < muThroughPair x y (restrictCubesThrough F_x y)) : ℝ) /
        (Fintype.card F : ℝ) ^ n) ≤
      ((#((Finset.univ.erase x).filter fun y ↦
        c * muThrough x F_x ≤ muThroughPair x y (restrictCubesThrough F_x y)) : ℝ) /
        (Fintype.card F : ℝ) ^ n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact hle.trans (bump_up hn x F_x hη hc).2

end

end Papers.arxiv_2211_09341
