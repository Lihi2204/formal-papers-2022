/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Tinani, "Cryptanalysis of a System
   based on Twisted Dihedral Group Algebras", arXiv:2207.10979 (v1),
   https://arxiv.org/abs/2207.10979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantUnitCount
public import Papers.arxiv_2207_10979.CocycleAndProtocol

import Mathlib.Tactic

/-!
# Circulant Reduction, Linear Algebra Cryptanalysis, and Non-Injectivity

Formalizes Section 4 (Definitions 9–10, Lemma 7, Proposition 2, Corollary 1) and Section 5
(Lemmas 8–9, Propositions 3–4, Corollary 2, Algorithm 1, failure probability `1 - (1 - 1/q)^2`,
non-injectivity of the two-sided action, and keyspace cardinalities) of Simran Tinani,
"Cryptanalysis of a System based on Twisted Dihedral Group Algebras" (`arXiv:2207.10979v1`).

## Main declarations

* `Papers.arxiv_2207_10979.zConst`, `Papers.arxiv_2207_10979.zVec`,
  `Papers.arxiv_2207_10979.zVec_eq_circulant_mulVec`,
  `Papers.arxiv_2207_10979.circulant_zVec_eq_mul`: cyclic convolution vector `z_{b,c}` and
  multiplicative circulant identity `M_z(b, c) = M_c * M_b` (Definition 10 and Lemma 7).
* `Papers.arxiv_2207_10979.card_isUnit_circulant_zmod_eq_prod`,
  `Papers.arxiv_2207_10979.prob_isUnit_circulant_of_prime_pow_zmod`,
  `Papers.arxiv_2207_10979.prob_isUnit_circulant_zmod_eq_prod`,
  `Papers.arxiv_2207_10979.prob_isUnit_circulant_zmod_ge`,
  `Papers.arxiv_2207_10979.prob_isUnit_circulant_zmod_le`: bridge from
  `PaperLib.LinearAlgebra.Matrix.CirculantUnitCount` to `ZMod n`-indexed circulant matrices
  (Proposition 2, universal bounds, and Corollary 1 for `n = p ^ k`).
* `Papers.arxiv_2207_10979.eq_acw_iff_matrix`, `Papers.arxiv_2207_10979.eq_adv_iff_matrix`:
  equivalence of the two twisted dihedral algebra equations with circulant linear systems
  `M_z(b, c) *ᵥ a = w` and `λ • (M_z(b, d) *ᵥ a) = v` (Lemmas 8 and 9).
* `Papers.arxiv_2207_10979.isDPDSolution_of_matrix_eqns`,
  `Papers.arxiv_2207_10979.simultaneous_sol_of_isUnit_circulant`,
  `Papers.arxiv_2207_10979.simultaneous_sol_eq_inv_d`,
  `Papers.arxiv_2207_10979.cryptanalysisRecover`,
  `Papers.arxiv_2207_10979.isDPDSolution_cryptanalysisRecover`,
  `Papers.arxiv_2207_10979.exists_isDPDSolution_of_isUnit_circulant`,
  `Papers.arxiv_2207_10979.unique_rot_of_isDPDSolution`: reduction of DPD to linear
  algebra over `F_q`, independence of `b` when `M_c, M_d, M_b` are invertible, soundness of
  Algorithm 1, and uniqueness of `s` given `t` (Propositions 3–4, Corollary 2, Algorithm 1).
* `Papers.arxiv_2207_10979.attackFailureProb`,
  `Papers.arxiv_2207_10979.prob_both_isUnit_circulant_of_prime_pow_zmod`,
  `Papers.arxiv_2207_10979.prob_not_both_isUnit_circulant_of_prime_pow_zmod`,
  `Papers.arxiv_2207_10979.attackSuccessProb_ge_nine_tenths`,
  `Papers.arxiv_2207_10979.not_injective_twoSidedAction`,
  `Papers.arxiv_2207_10979.not_injective_dpdMap`,
  `Papers.arxiv_2207_10979.card_rotationSubmodule`,
  `Papers.arxiv_2207_10979.card_reversibleSubmodule`,
  `Papers.arxiv_2207_10979.card_reversibleSubmodule_of_odd`,
  `Papers.arxiv_2207_10979.card_keyspace`: failure probability `1 - (1 - 1/q)^2`,
  > 90% success rate for `q ≥ 20` (exact `324/361` at `q = 19`), non-injectivity of the
  two-sided action and DPD map, and exact cardinalities `|F^α C_n| = q^n` and
  `|Γ_α| = q^(n / 2 + 1)`.

## Source correspondence

* `main.tex` (lines 398–583).

## Formalization Notes

See `README.md#formalization-notes` for Corollary 1 (`p ∣ n` vs `n = p ^ k`) and Section 5.2
(`⌊(n + 1) / 2⌋` vs `n / 2 + 1` for even `n`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2207_10979

open TauCeti
open scoped Papers.arxiv_2207_10979

section CirculantReduction

/-- The `ℓ`-th cyclic convolution entry `z_ℓ(b, c) = ∑_{i : ZMod n} b i * c (ℓ - i)`
(Definition 10). -/
def zConst {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (b c : ZMod n → F) (ℓ : ZMod n) : F :=
  ∑ i : ZMod n, b i * c (ℓ - i)

/-- The cyclic convolution vector `z_{b, c} = (z_0(b, c), …, z_{n-1}(b, c))` (Definition 10). -/
def zVec {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (b c : ZMod n → F) : ZMod n → F :=
  fun ℓ ↦ zConst b c ℓ

/-- `zVec b c` equals the circulant matrix-vector product `Matrix.circulant c *ᵥ b`
(Definition 10). -/
theorem zVec_eq_circulant_mulVec {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (b c : ZMod n → F) :
    zVec b c = Matrix.circulant c *ᵥ b := by
  ext ℓ
  simp only [zVec, zConst, Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The circulant matrix `M_z(b, c)` of `zVec b c` equals `M_c * M_b` (Lemma 7). -/
theorem circulant_zVec_eq_mul {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (b c : ZMod n → F) :
    Matrix.circulant (zVec b c) = Matrix.circulant c * Matrix.circulant b := by
  rw [zVec_eq_circulant_mulVec, Matrix.circulant_mul]

/-- Canonical equivalence `ZMod n ≃ Fin n` for `[NeZero n]`. -/
def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun i := ⟨ZMod.val i, ZMod.val_lt i⟩
  invFun k := (k.1 : ZMod n)
  left_inv i := ZMod.natCast_zmod_val i
  right_inv k := Fin.ext (ZMod.val_cast_of_lt k.2)

private theorem natCast_fin_sub (n : ℕ) (a b : Fin n) :
    ((a - b : Fin n).1 : ZMod n) = (a.1 : ZMod n) - (b.1 : ZMod n) := by
  have hb : b.1 ≤ n := le_of_lt b.2
  have hneg : ((n - b.1 : ℕ) : ZMod n) = -(b.1 : ZMod n) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel hb, ZMod.natCast_self]
  rw [Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, hneg, sub_eq_add_neg, add_comm]

private theorem reindex_circulant_zmodEquivFin {F : Type*} (n : ℕ) [NeZero n]
    (c : ZMod n → F) :
    Matrix.reindex (zmodEquivFin n) (zmodEquivFin n) (Matrix.circulant c) =
      Matrix.circulant (fun k : Fin n ↦ c (k.1 : ZMod n)) := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.circulant_apply,
    zmodEquivFin, Equiv.coe_fn_symm_mk]
  rw [natCast_fin_sub]

/-- A `ZMod n`-indexed circulant matrix is invertible iff its `Fin n`-indexed reindexing is
invertible. -/
theorem isUnit_circulant_zmod_iff {F : Type*} [CommRing F] (n : ℕ) [NeZero n] (c : ZMod n → F) :
    IsUnit (Matrix.circulant c) ↔
      IsUnit (Matrix.circulant (fun k : Fin n ↦ c (k.1 : ZMod n))) := by
  rw [← reindex_circulant_zmodEquivFin n c]
  exact (MulEquiv.isUnit_map
    (Matrix.reindexAlgEquiv F F (zmodEquivFin n)).toRingEquiv.toMulEquiv).symm

private def circulantUnitZModEquivFin (F : Type*) [CommRing F] (n : ℕ) [NeZero n] :
    {c : ZMod n → F // IsUnit (Matrix.circulant c)} ≃
      {a : Fin n → F // IsUnit (Matrix.circulant a)} where
  toFun c := ⟨fun k ↦ c.1 (k.1 : ZMod n), (isUnit_circulant_zmod_iff n c.1).mp c.2⟩
  invFun a := ⟨fun i ↦ a.1 (zmodEquivFin n i),
    (isUnit_circulant_zmod_iff n _).mpr (by
      convert a.2 using 2
      ext k
      simp [zmodEquivFin, Nat.mod_eq_of_lt k.2])⟩
  left_inv c := Subtype.ext <| funext fun i ↦ by
    simp [zmodEquivFin]
  right_inv a := Subtype.ext <| funext fun k ↦ by
    simp [zmodEquivFin, Nat.mod_eq_of_lt k.2]

/-- Exact count of invertible `ZMod n`-indexed circulant matrices over a finite field `F` from
a prime-power factorization `X ^ n - 1 = ∏ i ∈ s, f i ^ e i` (Proposition 2). -/
theorem card_isUnit_circulant_zmod_eq_prod {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (e : ι → ℕ)
    (h_irred : ∀ i ∈ s, Irreducible (f i))
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_pos : ∀ i ∈ s, 1 ≤ e i)
    (h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j))
    (h_prod : Polynomial.X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    Nat.card {c : ZMod n → F // IsUnit (Matrix.circulant c)} =
      ∏ i ∈ s,
        ((Fintype.card F) ^ ((f i).natDegree * e i) -
          (Fintype.card F) ^ ((f i).natDegree * (e i - 1))) := by
  rw [Nat.card_congr (circulantUnitZModEquivFin F n)]
  exact Matrix.card_isUnit_circulant_eq_prod s f e h_irred h_monic h_pos h_pairwise h_prod

/-- When `n = p ^ k` (`k ≥ 1`) with `p = ringChar F`, the proportion of invertible `ZMod n`-indexed
circulant matrices over a finite field `F` is `1 - 1 / q` (Corollary 1 for prime powers). -/
theorem prob_isUnit_circulant_of_prime_pow_zmod {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [CharP F p] (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (Nat.card {c : ZMod (p ^ k) → F // IsUnit (Matrix.circulant c)} : ℚ) /
        (Fintype.card F : ℚ) ^ (p ^ k) =
      1 - 1 / (Fintype.card F : ℚ) := by
  intro
  rw [Nat.card_congr (circulantUnitZModEquivFin F (p ^ k))]
  exact Matrix.prob_isUnit_circulant_of_prime_pow hp hk

/-- Proportion of invertible `ZMod n`-indexed circulant matrices over a finite field `F` from
a prime-power factorization `X ^ n - 1 = ∏ i ∈ s, f i ^ e i` (Proposition 2). -/
theorem prob_isUnit_circulant_zmod_eq_prod {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (e : ι → ℕ)
    (h_irred : ∀ i ∈ s, Irreducible (f i))
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_pos : ∀ i ∈ s, 1 ≤ e i)
    (h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j))
    (h_prod : Polynomial.X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    (Nat.card {c : ZMod n → F // IsUnit (Matrix.circulant c)} : ℚ) /
        (Fintype.card F : ℚ) ^ n =
      ∏ i ∈ s, (1 - 1 / (Fintype.card F : ℚ) ^ (f i).natDegree) := by
  rw [Nat.card_congr (circulantUnitZModEquivFin F n)]
  exact Matrix.prob_isUnit_circulant_eq_prod s f e h_irred h_monic h_pos h_pairwise h_prod

/-- Universal lower bound `(1 - 1 / q) ^ n` on the proportion of invertible `ZMod n`-indexed
circulant matrices over a finite field `F` of size `q` (Section 4.1). -/
theorem prob_isUnit_circulant_zmod_ge {F : Type*} [Field F] [Fintype F]
    (n : ℕ) [NeZero n] :
    (1 - 1 / (Fintype.card F : ℚ)) ^ n ≤
      (Nat.card {c : ZMod n → F // IsUnit (Matrix.circulant c)} : ℚ) /
        (Fintype.card F : ℚ) ^ n := by
  rw [Nat.card_congr (circulantUnitZModEquivFin F n)]
  exact Matrix.prob_isUnit_circulant_ge n

/-- Universal upper bound `1 - 1 / q` on the proportion of invertible `ZMod n`-indexed
circulant matrices over a finite field `F` of size `q` (Section 4.1). -/
theorem prob_isUnit_circulant_zmod_le {F : Type*} [Field F] [Fintype F]
    (n : ℕ) [NeZero n] :
    (Nat.card {c : ZMod n → F // IsUnit (Matrix.circulant c)} : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤
      1 - 1 / (Fintype.card F : ℚ) := by
  rw [Nat.card_congr (circulantUnitZModEquivFin F n)]
  exact Matrix.prob_isUnit_circulant_le n

end CirculantReduction

section MatrixReduction

variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (lam : Fˣ)

/-- Dihedral group element `x^i = DihedralGroup.r i` in the paper's presentation. -/
abbrev paperR (n : ℕ) (i : ZMod n) : DihedralGroup n := DihedralGroup.r i

/-- Dihedral group element `x^i y = r i * sr 0 = DihedralGroup.sr (-i)` in the paper's
presentation. -/
abbrev paperRY (n : ℕ) (i : ZMod n) : DihedralGroup n := DihedralGroup.sr (-i)

/-- Coefficient vector `(a_0, …, a_{n-1}) : ZMod n → F` of the rotation component `∑ a_i x^i`
of `u ∈ F^{α_λ} D_{2n}`. -/
noncomputable def rotVec (u : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    ZMod n → F :=
  fun i ↦ coord (cocycleAlpha n lam) u (paperR n i)

/-- Coefficient vector `(b_0, …, b_{n-1}) : ZMod n → F` of the reflection component `∑ b_i x^i y`
of `u ∈ F^{α_λ} D_{2n}` (using `x^i y = sr (-i)`). -/
noncomputable def reflVec (u : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    ZMod n → F :=
  fun i ↦ coord (cocycleAlpha n lam) u (paperRY n i)

/-- Construct the rotation element `∑ i, a i • x^i ∈ F^{α_λ} C_n` from a coefficient vector
`a : ZMod n → F`. -/
noncomputable def rotOfVec (a : ZMod n → F) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  ∑ i : ZMod n, a i • basisElem (cocycleAlpha n lam) (paperR n i)

/-- Construct the reflection element `∑ i, b i • x^i y ∈ F^{α_λ} C_n y` from a coefficient vector
`b : ZMod n → F` (using `x^i y = sr (-i)`). -/
noncomputable def reflOfVec (b : ZMod n → F) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  ∑ i : ZMod n, b i • basisElem (cocycleAlpha n lam) (paperRY n i)

theorem rotOfVec_mem_rotationSubmodule (a : ZMod n → F) :
    rotOfVec lam a ∈ rotationSubmodule (cocycleAlpha n lam) :=
  Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (basisElem_r_mem_rotationSubmodule (cocycleAlpha n lam) i)

theorem reflOfVec_mem_reflectionSubmodule (b : ZMod n → F) :
    reflOfVec lam b ∈ reflectionSubmodule (cocycleAlpha n lam) :=
  Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (basisElem_sr_mem_reflectionSubmodule (cocycleAlpha n lam) (-i))

theorem reflOfVec_mem_reversibleSubmodule {b : ZMod n → F}
    (hb : ∀ i : ZMod n, b i = b (-i)) :
    reflOfVec lam b ∈ reversibleSubmodule (cocycleAlpha n lam) := by
  classical
  rw [mem_reversibleSubmodule_iff]
  refine ⟨reflOfVec_mem_reflectionSubmodule lam b, fun i ↦ ?_⟩
  simp only [reflOfVec, paperRY, coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one, mul_zero,
    DihedralGroup.sr.injEq, neg_eq_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_neg]
  exact (hb i).symm

omit [NeZero n] in
@[simp]
theorem rotVec_add (u v : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    rotVec lam (u + v) = rotVec lam u + rotVec lam v := by
  ext i
  simp [rotVec, coord_add]

omit [NeZero n] in
@[simp]
theorem reflVec_add (u v : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    reflVec lam (u + v) = reflVec lam u + reflVec lam v := by
  ext i
  simp [reflVec, coord_add]

@[simp]
theorem rotVec_rotOfVec (a : ZMod n → F) : rotVec lam (rotOfVec lam a) = a := by
  classical
  ext i
  simp [rotVec, rotOfVec, paperR, coord_sum, coord_smul, coord_basisElem]

@[simp]
theorem reflVec_rotOfVec (a : ZMod n → F) : reflVec lam (rotOfVec lam a) = 0 := by
  classical
  ext i
  have hne : ∀ j : ZMod n, DihedralGroup.r j ≠ DihedralGroup.sr (-i) := by
    intro j h
    cases h
  simp [reflVec, rotOfVec, paperR, paperRY, coord_sum, coord_smul, coord_basisElem, hne]

@[simp]
theorem rotVec_reflOfVec (b : ZMod n → F) : rotVec lam (reflOfVec lam b) = 0 := by
  classical
  ext i
  have hne : ∀ j : ZMod n, DihedralGroup.sr (-j) ≠ DihedralGroup.r i := by
    intro j h
    cases h
  simp [rotVec, reflOfVec, paperR, paperRY, coord_sum, coord_smul, coord_basisElem, hne]

@[simp]
theorem reflVec_reflOfVec (b : ZMod n → F) : reflVec lam (reflOfVec lam b) = b := by
  classical
  ext i
  simp [reflVec, reflOfVec, paperRY, coord_sum, coord_smul, coord_basisElem]

theorem eq_rotOfVec_add_reflOfVec
    (u : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    u = rotOfVec lam (rotVec lam u) + reflOfVec lam (reflVec lam u) := by
  conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) u]
  congr 1
  refine (Equiv.sum_comp (Equiv.neg (ZMod n)) fun i ↦
    coord (cocycleAlpha n lam) u (DihedralGroup.sr i) •
      basisElem (cocycleAlpha n lam) (DihedralGroup.sr i)).symm.trans ?_
  rfl

theorem rotOfVec_rotVec_of_mem {s : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hs : s ∈ rotationSubmodule (cocycleAlpha n lam)) :
    rotOfVec lam (rotVec lam s) = s := by
  have hrefl : reflVec lam s = 0 := funext fun i ↦
    coord_sr_eq_zero_of_mem_rotation (cocycleAlpha n lam) hs (-i)
  conv_rhs => rw [eq_rotOfVec_add_reflOfVec lam s, hrefl]
  simp [reflOfVec]

theorem reflOfVec_reflVec_of_mem
    {t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht : t ∈ reflectionSubmodule (cocycleAlpha n lam)) :
    reflOfVec lam (reflVec lam t) = t := by
  have hrot : rotVec lam t = 0 := funext fun i ↦
    coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) ht i
  conv_rhs => rw [eq_rotOfVec_add_reflOfVec lam t, hrot]
  simp [rotOfVec]

private theorem mul_triple_rot_rot_refl (a c b : ZMod n → F) :
    rotOfVec lam a * rotOfVec lam c * reflOfVec lam b =
      reflOfVec lam (Matrix.circulant (zVec b c) *ᵥ a) := by
  classical
  ext g
  have hlhs : rotOfVec lam a * rotOfVec lam c * reflOfVec lam b =
      ∑ j : ZMod n, ∑ i : ZMod n, ∑ k : ZMod n,
        (a i * c j * b k) • basisElem (cocycleAlpha n lam) (paperRY n (i + j + k)) := by
    simp only [rotOfVec, reflOfVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      basisElem_mul, DihedralGroup.r_mul_r, cocycleAlpha_r_left,
      Units.val_one, one_smul, basisElem_mul, DihedralGroup.r_mul_sr, cocycleAlpha_r_left,
      Units.val_one, one_smul, smul_smul, smul_smul]
    simp only [paperRY]
    ring_nf
  have hlhs' : rotOfVec lam a * rotOfVec lam c * reflOfVec lam b =
      ∑ i : ZMod n, ∑ j : ZMod n, ∑ k : ZMod n,
        (a i * c j * b k) • basisElem (cocycleAlpha n lam) (paperRY n (i + j + k)) := by
    rw [hlhs, Finset.sum_comm]
  rw [hlhs']
  rcases g with ℓ | ℓ
  · have hne : ∀ x : ZMod n, paperRY n x ≠ DihedralGroup.r ℓ := by
      intro x h
      cases h
    simp [reflOfVec, paperRY, coord_sum, coord_smul, coord_basisElem, hne]
  · simp only [reflOfVec, paperRY, coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one,
      mul_zero, DihedralGroup.sr.injEq, neg_eq_iff_eq_neg, zVec_eq_circulant_mulVec,
      Matrix.mulVec, dotProduct, Matrix.circulant_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k : ZMod n,
        (∑ j : ZMod n, if i + j + k = -ℓ then a i * c j * b k else 0) =
          a i * (c (-ℓ - i - k) * b k) := by
      intro k
      have heq : ∀ j : ZMod n, (i + j + k = -ℓ) ↔ j = -ℓ - i - k := by
        intro j
        constructor <;> intro h <;> linear_combination h
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
    simp_rw [hinner]
    rw [← Finset.mul_sum, mul_comm]

private theorem mul_triple_rot_refl_refl (a d b : ZMod n → F)
    (hb : ∀ i : ZMod n, b i = b (-i)) :
    rotOfVec lam a * reflOfVec lam d * reflOfVec lam b =
      rotOfVec lam ((lam : F) • (Matrix.circulant (zVec b d) *ᵥ a)) := by
  classical
  ext g
  have hlhs : rotOfVec lam a * reflOfVec lam d * reflOfVec lam b =
      ∑ j : ZMod n, ∑ i : ZMod n, ∑ k : ZMod n,
        ((lam : F) * (a i * d j * b k)) •
          basisElem (cocycleAlpha n lam) (paperR n (i + j - k)) := by
    simp only [rotOfVec, reflOfVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      basisElem_mul, DihedralGroup.r_mul_sr, cocycleAlpha_r_left,
      Units.val_one, one_smul, basisElem_mul, DihedralGroup.sr_mul_sr, cocycleAlpha_sr_sr,
      smul_smul, smul_smul, smul_smul]
    simp only [paperR]
    ring_nf
  have hlhs' : rotOfVec lam a * reflOfVec lam d * reflOfVec lam b =
      ∑ i : ZMod n, ∑ j : ZMod n, ∑ k : ZMod n,
        ((lam : F) * (a i * d j * b k)) •
          basisElem (cocycleAlpha n lam) (paperR n (i + j - k)) := by
    rw [hlhs, Finset.sum_comm]
  rw [hlhs']
  rcases g with ℓ | ℓ
  · simp only [rotOfVec, paperR, coord_sum, coord_smul, coord_basisElem, mul_ite, mul_one,
      mul_zero, DihedralGroup.r.injEq, Pi.smul_apply, smul_eq_mul, zVec_eq_circulant_mulVec,
      Matrix.mulVec, dotProduct, Matrix.circulant_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hswap : (∑ j : ZMod n, ∑ k : ZMod n,
        if i + j - k = ℓ then (lam : F) * (a i * d j * b k) else 0) =
        ∑ k : ZMod n, ∑ j : ZMod n,
          if i + j + k = ℓ then (lam : F) * (a i * d j * b k) else 0 := by
      rw [Finset.sum_comm]
      refine (Equiv.sum_comp (Equiv.neg (ZMod n)) fun k ↦
        ∑ j : ZMod n, if i + j - k = ℓ then (lam : F) * (a i * d j * b k) else 0).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Equiv.neg_apply, ← hb k, sub_eq_add_neg, neg_neg]
    rw [hswap]
    have hinner : ∀ k : ZMod n,
        (∑ j : ZMod n, if i + j + k = ℓ then (lam : F) * (a i * d j * b k) else 0) =
          (lam : F) * (d (ℓ - i - k) * b k * a i) := by
      intro k
      have heq : ∀ j : ZMod n, (i + j + k = ℓ) ↔ j = ℓ - i - k := by
        intro j
        constructor <;> intro h <;> linear_combination h
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  · have hne : ∀ x : ZMod n, paperR n x ≠ DihedralGroup.sr ℓ := by
      intro x h
      cases h
    simp [rotOfVec, paperR, coord_sum, coord_smul, coord_basisElem, hne]

/-- Exact expansion of `rotOfVec a * h * reflOfVec b` into rotation and reflection parts for
symmetric `b`. -/
theorem triple_mul_rotOfVec_reflOfVec
    (h : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
    (a b : ZMod n → F) (hb : ∀ i : ZMod n, b i = b (-i)) :
    rotOfVec lam a * h * reflOfVec lam b =
      rotOfVec lam ((lam : F) • (Matrix.circulant (zVec b (reflVec lam h)) *ᵥ a)) +
        reflOfVec lam (Matrix.circulant (zVec b (rotVec lam h)) *ᵥ a) := by
  conv_lhs => rw [eq_rotOfVec_add_reflOfVec lam h]
  rw [mul_add, add_mul, mul_triple_rot_rot_refl, mul_triple_rot_refl_refl lam a _ b hb, add_comm]

/-- Equivalence of the reflection component of `s * h * t = γ` with the circulant matrix equation
`M_z(b, c) *ᵥ a = w` (Lemma 8). -/
theorem eq_acw_iff_matrix
    {h γ s t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hs : s ∈ rotationSubmodule (cocycleAlpha n lam))
    (ht : t ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    reflVec lam (s * h * t) = reflVec lam γ ↔
      Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)) *ᵥ (rotVec lam s) =
        reflVec lam γ := by
  have hb : ∀ i : ZMod n, reflVec lam t i = reflVec lam t (-i) := by
    intro i
    have hsym := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).2 (-i)
    simpa [reflVec, paperRY] using hsym
  have ht_refl := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).1
  have hexp : s * h * t =
      rotOfVec lam ((lam : F) •
        (Matrix.circulant (zVec (reflVec lam t) (reflVec lam h)) *ᵥ (rotVec lam s))) +
      reflOfVec lam
        (Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)) *ᵥ (rotVec lam s)) := by
    conv_lhs =>
      rw [← rotOfVec_rotVec_of_mem lam hs, ← reflOfVec_reflVec_of_mem lam ht_refl]
    exact triple_mul_rotOfVec_reflOfVec lam h (rotVec lam s) (reflVec lam t) hb
  rw [hexp, reflVec_add, reflVec_rotOfVec, reflVec_reflOfVec, zero_add]

/-- Equivalence of the rotation component of `s * h * t = γ` with the circulant matrix equation
`λ • (M_z(b, d) *ᵥ a) = v` (Lemma 9). -/
theorem eq_adv_iff_matrix
    {h γ s t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hs : s ∈ rotationSubmodule (cocycleAlpha n lam))
    (ht : t ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    rotVec lam (s * h * t) = rotVec lam γ ↔
      (lam : F) •
        (Matrix.circulant (zVec (reflVec lam t) (reflVec lam h)) *ᵥ (rotVec lam s)) =
        rotVec lam γ := by
  have hb : ∀ i : ZMod n, reflVec lam t i = reflVec lam t (-i) := by
    intro i
    have hsym := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).2 (-i)
    simpa [reflVec, paperRY] using hsym
  have ht_refl := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).1
  have hexp : s * h * t =
      rotOfVec lam ((lam : F) •
        (Matrix.circulant (zVec (reflVec lam t) (reflVec lam h)) *ᵥ (rotVec lam s))) +
      reflOfVec lam
        (Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)) *ᵥ (rotVec lam s)) := by
    conv_lhs =>
      rw [← rotOfVec_rotVec_of_mem lam hs, ← reflOfVec_reflVec_of_mem lam ht_refl]
    exact triple_mul_rotOfVec_reflOfVec lam h (rotVec lam s) (reflVec lam t) hb
  rw [hexp, rotVec_add, rotVec_rotOfVec, rotVec_reflOfVec, add_zero]

/-- Any simultaneous solution `(a, b)` with `b` symmetric (`b_i = b_{-i}`) to
`λ • (M_z(b, d) *ᵥ a) = v` and `M_z(b, c) *ᵥ a = w` yields a valid DPD solution
`s = ∑ a_i x^i ∈ F^{α_λ} C_n`, `t = ∑ b_i x^i y ∈ Γ_{α_λ}` satisfying `s * h * t = γ`
(Proposition 3). -/
theorem isDPDSolution_of_matrix_eqns
    {h γ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    {a b : ZMod n → F} (hb : ∀ i : ZMod n, b i = b (-i))
    (hv : (lam : F) • (Matrix.circulant (zVec b (reflVec lam h)) *ᵥ a) = rotVec lam γ)
    (hw : Matrix.circulant (zVec b (rotVec lam h)) *ᵥ a = reflVec lam γ) :
    IsDPDSolution lam h γ (rotOfVec lam a) (reflOfVec lam b) := by
  refine ⟨rotOfVec_mem_rotationSubmodule lam a, reflOfVec_mem_reversibleSubmodule lam hb, ?_⟩
  rw [triple_mul_rotOfVec_reflOfVec lam h a b hb, hv, hw, ← eq_rotOfVec_add_reflOfVec lam γ]

end MatrixReduction

section CryptanalysisAttack

variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (lam : Fˣ)

/-- When `M_c` is invertible and `(a₀, b₀)` satisfies `λ • (M_z(b₀, d) *ᵥ a₀) = v` and
`M_z(b₀, c) *ᵥ a₀ = w`, for ANY `b` such that `M_b` is invertible, `a := M_z(b, c)⁻¹ *ᵥ w`
simultaneously solves both matrix equations `λ • (M_z(b, d) *ᵥ a) = v` and `M_z(b, c) *ᵥ a = w`
(generalizing Proposition 4, which also assumes `M_d` and `M_{b₀}` invertible). -/
theorem simultaneous_sol_of_isUnit_circulant
    {c d v w a₀ b₀ b : ZMod n → F}
    (hc : IsUnit (Matrix.circulant c))
    (hb : IsUnit (Matrix.circulant b))
    (hv₀ : (lam : F) • (Matrix.circulant (zVec b₀ d) *ᵥ a₀) = v)
    (hw₀ : Matrix.circulant (zVec b₀ c) *ᵥ a₀ = w) :
    let a := (Matrix.circulant (zVec b c))⁻¹ *ᵥ w
    (lam : F) • (Matrix.circulant (zVec b d) *ᵥ a) = v ∧
      Matrix.circulant (zVec b c) *ᵥ a = w := by
  dsimp only
  have hzc : IsUnit (Matrix.circulant (zVec b c)) := by
    rw [circulant_zVec_eq_mul]
    exact hc.mul hb
  have hzc_det : IsUnit (Matrix.circulant (zVec b c)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hzc
  have hc_det : IsUnit (Matrix.circulant c).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hc
  have hw : Matrix.circulant (zVec b c) *ᵥ ((Matrix.circulant (zVec b c))⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hzc_det, Matrix.one_mulVec]
  refine ⟨?_, hw⟩
  have hba₀ : Matrix.circulant b *ᵥ ((Matrix.circulant (zVec b c))⁻¹ *ᵥ w) =
      Matrix.circulant b₀ *ᵥ a₀ := by
    have h1 : Matrix.circulant c *ᵥ
        (Matrix.circulant b *ᵥ ((Matrix.circulant (zVec b c))⁻¹ *ᵥ w)) =
        Matrix.circulant c *ᵥ (Matrix.circulant b₀ *ᵥ a₀) := by
      rw [Matrix.mulVec_mulVec, ← circulant_zVec_eq_mul, hw, ← hw₀,
        circulant_zVec_eq_mul, ← Matrix.mulVec_mulVec]
    have h2 := congrArg (fun x ↦ (Matrix.circulant c)⁻¹ *ᵥ x) h1
    simpa [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.nonsing_inv_mul _ hc_det] using h2
  have hzd_mul : Matrix.circulant (zVec b d) *ᵥ ((Matrix.circulant (zVec b c))⁻¹ *ᵥ w) =
      Matrix.circulant (zVec b₀ d) *ᵥ a₀ := by
    conv_lhs => rw [circulant_zVec_eq_mul, ← Matrix.mulVec_mulVec, hba₀]
    conv_rhs => rw [circulant_zVec_eq_mul, ← Matrix.mulVec_mulVec]
  rw [hzd_mul, hv₀]

/-- When `M_c`, `M_d`, and `M_b` are all invertible, the recovered vector `M_z(b, c)⁻¹ *ᵥ w`
agrees with `λ⁻¹ • (M_z(b, d)⁻¹ *ᵥ v)` (Proposition 4). -/
theorem simultaneous_sol_eq_inv_d
    {c d v w a₀ b₀ b : ZMod n → F}
    (hc : IsUnit (Matrix.circulant c))
    (hd : IsUnit (Matrix.circulant d))
    (hb : IsUnit (Matrix.circulant b))
    (hv₀ : (lam : F) • (Matrix.circulant (zVec b₀ d) *ᵥ a₀) = v)
    (hw₀ : Matrix.circulant (zVec b₀ c) *ᵥ a₀ = w) :
    (Matrix.circulant (zVec b c))⁻¹ *ᵥ w =
      ((lam⁻¹ : Fˣ) : F) • ((Matrix.circulant (zVec b d))⁻¹ *ᵥ v) := by
  have hv := (simultaneous_sol_of_isUnit_circulant lam hc hb hv₀ hw₀).1
  have hzd : IsUnit (Matrix.circulant (zVec b d)) := by
    rw [circulant_zVec_eq_mul]
    exact hd.mul hb
  have hzd_det : IsUnit (Matrix.circulant (zVec b d)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hzd
  rw [← hv, Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hzd_det, Matrix.one_mulVec]

/-- Algorithm 1 (`cryptanalysis`): given public element `h`, public key `pk`, and any candidate
symmetric vector `b : ZMod n → F`, compute `a = M_z(b, c)⁻¹ *ᵥ w` and return
`(s̃, t̃) = (∑ a_i x^i, ∑ b_i x^i y)`. -/
noncomputable def cryptanalysisRecover
    (h pk : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
    (b : ZMod n → F) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) ×
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  (rotOfVec lam ((Matrix.circulant (zVec b (rotVec lam h)))⁻¹ *ᵥ reflVec lam pk),
    reflOfVec lam b)

/-- Soundness of Algorithm 1 (generalizing Corollary 2): whenever `M_c` is invertible for a valid
public key `pk = s₀ * h * t₀`, any symmetric `b` (`b_i = b_{-i}`) with `M_b` invertible causes
`cryptanalysisRecover` to output a valid DPD solution `(s̃, t̃)`. -/
theorem isDPDSolution_cryptanalysisRecover
    {h pk s₀ t₀ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hsol₀ : IsDPDSolution lam h pk s₀ t₀)
    (hc : IsUnit (Matrix.circulant (rotVec lam h)))
    {b : ZMod n → F} (hb_sym : ∀ i : ZMod n, b i = b (-i))
    (hb : IsUnit (Matrix.circulant b)) :
    IsDPDSolution lam h pk
      (cryptanalysisRecover lam h pk b).1 (cryptanalysisRecover lam h pk b).2 := by
  have hw₀ : Matrix.circulant (zVec (reflVec lam t₀) (rotVec lam h)) *ᵥ (rotVec lam s₀) =
      reflVec lam pk := by
    rw [← eq_acw_iff_matrix lam hsol₀.1 hsol₀.2.1, hsol₀.2.2]
  have hv₀ : (lam : F) •
      (Matrix.circulant (zVec (reflVec lam t₀) (reflVec lam h)) *ᵥ (rotVec lam s₀)) =
      rotVec lam pk := by
    rw [← eq_adv_iff_matrix lam hsol₀.1 hsol₀.2.1, hsol₀.2.2]
  obtain ⟨hv, hw⟩ := simultaneous_sol_of_isUnit_circulant lam hc hb hv₀ hw₀
  exact isDPDSolution_of_matrix_eqns lam hb_sym hv hw

/-- Existential form of Corollary 2: whenever `M_c` is invertible for a valid public key
`pk = s₀ * h * t₀`, a DPD solution `(s', t')` can be explicitly recovered (e.g., via
`b = Pi.single 0 1`, whose circulant matrix is `1`). -/
theorem exists_isDPDSolution_of_isUnit_circulant
    {h pk s₀ t₀ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hsol₀ : IsDPDSolution lam h pk s₀ t₀)
    (hc : IsUnit (Matrix.circulant (rotVec lam h))) :
    ∃ s' t', IsDPDSolution lam h pk s' t' := by
  let b : ZMod n → F := Pi.single 0 1
  have hb_sym : ∀ i : ZMod n, b i = b (-i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp [b]
    · have hni : -i ≠ 0 := neg_ne_zero.mpr hi
      simp [b, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hni]
  have hb : IsUnit (Matrix.circulant b) := by
    change IsUnit (Matrix.circulant (Pi.single (0 : ZMod n) (1 : F)))
    rw [Matrix.circulant_single_one]
    exact isUnit_one
  exact ⟨(cryptanalysisRecover lam h pk b).1, (cryptanalysisRecover lam h pk b).2,
    isDPDSolution_cryptanalysisRecover lam hsol₀ hc hb_sym hb⟩

/-- Uniqueness of the rotation secret `s` for a fixed reflection secret `t` when `M_c` and `M_b`
are invertible (Section 5.2). -/
theorem unique_rot_of_isDPDSolution
    {h pk s₁ s₂ t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (hsol₁ : IsDPDSolution lam h pk s₁ t)
    (hsol₂ : IsDPDSolution lam h pk s₂ t)
    (hc : IsUnit (Matrix.circulant (rotVec lam h)))
    (ht : IsUnit (Matrix.circulant (reflVec lam t))) :
    s₁ = s₂ := by
  have h1 : Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)) *ᵥ (rotVec lam s₁) =
      reflVec lam pk := by
    rw [← eq_acw_iff_matrix lam hsol₁.1 hsol₁.2.1, hsol₁.2.2]
  have h2 : Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)) *ᵥ (rotVec lam s₂) =
      reflVec lam pk := by
    rw [← eq_acw_iff_matrix lam hsol₂.1 hsol₂.2.1, hsol₂.2.2]
  have hzc : IsUnit (Matrix.circulant (zVec (reflVec lam t) (rotVec lam h))) := by
    rw [circulant_zVec_eq_mul]
    exact hc.mul ht
  have hzc_det : IsUnit (Matrix.circulant (zVec (reflVec lam t) (rotVec lam h))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hzc
  have hrot : rotVec lam s₁ = rotVec lam s₂ := by
    have heq := congrArg
      (fun x ↦ (Matrix.circulant (zVec (reflVec lam t) (rotVec lam h)))⁻¹ *ᵥ x)
      (h1.trans h2.symm)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hzc_det] using heq
  rw [← rotOfVec_rotVec_of_mem lam hsol₁.1, ← rotOfVec_rotVec_of_mem lam hsol₂.1, hrot]

/-- Failure probability `1 - (1 - 1 / q)^2` of Algorithm 1 when `M_c` and `M_d` are independent
random `n × n` circulant matrices over `F_q` with `n = p ^ k` (Section 5.2). -/
def attackFailureProb (q : ℚ) : ℚ :=
  1 - (1 - 1 / q) ^ 2

/-- Exact proportion `(1 - 1 / q) ^ 2 = 1 - attackFailureProb q` of pairs `(c, d)` of
`ZMod (p ^ k)`-indexed vectors over `K` (of characteristic `p`) for which both circulant matrices
`M_c` and `M_d` are invertible (Section 5.2). -/
theorem prob_both_isUnit_circulant_of_prime_pow_zmod {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [CharP K p] (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (Nat.card {cd : (ZMod (p ^ k) → K) × (ZMod (p ^ k) → K) //
        IsUnit (Matrix.circulant cd.1) ∧ IsUnit (Matrix.circulant cd.2)} : ℚ) /
        ((Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k)) =
      1 - attackFailureProb (Fintype.card K) := by
  intro
  let eqProd :
      {cd : (ZMod (p ^ k) → K) × (ZMod (p ^ k) → K) //
        IsUnit (Matrix.circulant cd.1) ∧ IsUnit (Matrix.circulant cd.2)} ≃
        {c : ZMod (p ^ k) → K // IsUnit (Matrix.circulant c)} ×
          {d : ZMod (p ^ k) → K // IsUnit (Matrix.circulant d)} :=
    { toFun := fun cd ↦ (⟨cd.1.1, cd.2.1⟩, ⟨cd.1.2, cd.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsingle := prob_isUnit_circulant_of_prime_pow_zmod (F := K) hp hk
  rw [Nat.card_congr eqProd, Nat.card_prod, Nat.cast_mul, mul_div_mul_comm, hsingle]
  unfold attackFailureProb
  ring

/-- Exact proportion `attackFailureProb q = 1 - (1 - 1 / q) ^ 2` of pairs `(c, d)` of
`ZMod (p ^ k)`-indexed vectors over `K` (of characteristic `p`) for which at least one of the
circulant matrices `M_c`, `M_d` is not invertible (Section 5.2). -/
theorem prob_not_both_isUnit_circulant_of_prime_pow_zmod {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [CharP K p] (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (Nat.card {cd : (ZMod (p ^ k) → K) × (ZMod (p ^ k) → K) //
        ¬ (IsUnit (Matrix.circulant cd.1) ∧ IsUnit (Matrix.circulant cd.2))} : ℚ) /
        ((Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k)) =
      attackFailureProb (Fintype.card K) := by
  intro
  classical
  let T := (ZMod (p ^ k) → K) × (ZMod (p ^ k) → K)
  let P : T → Prop := fun cd ↦ IsUnit (Matrix.circulant cd.1) ∧ IsUnit (Matrix.circulant cd.2)
  have hsum_nat : Nat.card {cd : T // P cd} + Nat.card {cd : T // ¬ P cd} = Nat.card T := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P)
  have hcardT : Nat.card T = (Fintype.card K) ^ (p ^ k) * (Fintype.card K) ^ (p ^ k) := by
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
      Nat.card_eq_fintype_card (α := ZMod (p ^ k)), ZMod.card]
  have hD_ne : (Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k) ≠ 0 := by
    have hq : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    exact mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq)
  have hsum_q : (Nat.card {cd : T // P cd} : ℚ) + (Nat.card {cd : T // ¬ P cd} : ℚ) =
      (Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k) := by
    have hnat : Nat.card {cd : T // P cd} + Nat.card {cd : T // ¬ P cd} =
        (Fintype.card K) ^ (p ^ k) * (Fintype.card K) ^ (p ^ k) := hsum_nat.trans hcardT
    exact_mod_cast hnat
  have hboth := prob_both_isUnit_circulant_of_prime_pow_zmod (K := K) hp hk
  have hdiv : (Nat.card {cd : T // P cd} : ℚ) /
        ((Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k)) +
      (Nat.card {cd : T // ¬ P cd} : ℚ) /
        ((Fintype.card K : ℚ) ^ (p ^ k) * (Fintype.card K : ℚ) ^ (p ^ k)) = 1 := by
    rw [← add_div, hsum_q, div_self hD_ne]
  dsimp only [T, P] at hdiv
  linarith

/-- Exact failure probability `37 / 361` (so success probability `324 / 361 ≈ 0.8975`) at
`q = 19` (Section 5.2). -/
theorem attackFailureProb_nineteen : attackFailureProb 19 = 37 / 361 := by
  unfold attackFailureProb
  norm_num

/-- For all field sizes `q ≥ 20`, the success probability `1 - attackFailureProb q` is strictly
greater than `9 / 10` (Section 5.2; for `q = 19`,
`1 - attackFailureProb 19 = 324 / 361 ≈ 0.8975`). -/
theorem attackSuccessProb_ge_nine_tenths {q : ℚ} (hq : 20 ≤ q) :
    (9 : ℚ) / 10 ≤ 1 - attackFailureProb q := by
  unfold attackFailureProb
  have h1 : (19 : ℚ) / 20 ≤ 1 - 1 / q := by
    rw [le_sub_iff_add_le, one_div]
    have hinv : q⁻¹ ≤ 20⁻¹ := inv_anti₀ (by norm_num) hq
    linarith
  have h2 : ((19 : ℚ) / 20) ^ 2 ≤ (1 - 1 / q) ^ 2 := by
    nlinarith
  have h3 : (9 : ℚ) / 10 ≤ ((19 : ℚ) / 20) ^ 2 := by norm_num
  linarith

/-- Non-injectivity of the two-sided multiplication action
`(F^{α_λ} C_n × ψ(Γ_{α_λ})) × F^{α_λ} D_{2n} → F^{α_λ} D_{2n}` whenever `(-1 : F) ≠ 1`
(Section 5.2, contradicting the injectivity claim of the protocol authors). -/
theorem not_injective_twoSidedAction (hneg : (-1 : F) ≠ 1) :
    ¬ Function.Injective (fun p : rotationSubalgebra (cocycleAlpha n lam) ×
      ReversibleSemigroup F n lam ↦
      (instMulActionDPD lam).smul p
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))) := by
  intro hinj
  let negOne : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) := -1
  let sNeg : rotationSubalgebra (cocycleAlpha n lam) :=
    ⟨negOne, neg_mem (one_mem (rotationSubalgebra (cocycleAlpha n lam)))⟩
  let uNeg : ReversibleSemigroup F n lam :=
    ⟨⟨negOne, neg_mem ((mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp
      (one_mem (rotationSubalgebra (cocycleAlpha n lam))))⟩, by
      rw [mem_reversibleSubmodule_iff]
      refine ⟨((psi (cocycleAlpha n lam)).symm _).2, fun i ↦ ?_⟩
      conv_lhs => rw [← neg_neg i]
      rw [coord_psi_symm, coord_psi_symm]
      dsimp only [negOne]
      rw [coord_neg, coord_neg, ← basisElem_one (cocycleAlpha n lam), ← DihedralGroup.r_zero]
      simp only [coord_basisElem, DihedralGroup.r.injEq, eq_comm (a := (0 : ZMod n)), neg_eq_zero]⟩
  have heq : (instMulActionDPD lam).smul (sNeg, uNeg)
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) =
      (instMulActionDPD lam).smul
        (1 : rotationSubalgebra (cocycleAlpha n lam) × ReversibleSemigroup F n lam)
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) := by
    change negOne * 1 * negOne =
      (1 : rotationSubalgebra (cocycleAlpha n lam)).1 * 1 * (1 : ReversibleSemigroup F n lam).1.1
    change (-1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) * 1 * (-1) =
      1 * 1 * 1
    simp
  have hp := hinj heq
  have hs1 : negOne = 1 := congrArg (fun p ↦ p.1.1) hp
  have hc := congrArg (fun x ↦ coord (cocycleAlpha n lam) x 1) hs1
  dsimp only [negOne] at hc
  rw [← basisElem_one (cocycleAlpha n lam)] at hc
  simp only [coord_neg, coord_basisElem, ↓reduceIte] at hc
  exact hneg hc

/-- Non-injectivity of the DPD map `(s, t) ↦ s * h * t` on
`F^{α_λ} C_n × Γ_{α_λ}` for any `h ∈ F^{α_λ} D_{2n}` whenever `(-1 : F) ≠ 1` (Section 5.2). -/
theorem not_injective_dpdMap (hneg : (-1 : F) ≠ 1)
    (h : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    ¬ Function.Injective
      (fun p : rotationSubmodule (cocycleAlpha n lam) ×
        reversibleSubmodule (cocycleAlpha n lam) ↦ p.1.1 * h * p.2.1) := by
  intro hinj
  have h1_mem : (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) ∈
      rotationSubmodule (cocycleAlpha n lam) :=
    (mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp
      (one_mem (rotationSubalgebra (cocycleAlpha n lam)))
  let sPos : rotationSubmodule (cocycleAlpha n lam) := ⟨1, h1_mem⟩
  let sNeg : rotationSubmodule (cocycleAlpha n lam) := ⟨-1, neg_mem h1_mem⟩
  let b : ZMod n → F := Pi.single 0 1
  have hb_sym : ∀ i : ZMod n, b i = b (-i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp [b]
    · have hni : -i ≠ 0 := neg_ne_zero.mpr hi
      simp [b, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hni]
  let tPos : reversibleSubmodule (cocycleAlpha n lam) :=
    ⟨reflOfVec lam b, reflOfVec_mem_reversibleSubmodule lam hb_sym⟩
  let tNeg : reversibleSubmodule (cocycleAlpha n lam) := -tPos
  have heq : sNeg.1 * h * tNeg.1 = sPos.1 * h * tPos.1 := by
    change (-1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) * h * (-tPos.1) =
      1 * h * tPos.1
    simp
  have hp : (sNeg, tNeg) = (sPos, tPos) := hinj heq
  have hs1 : (-1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) = 1 :=
    congrArg (fun p ↦ p.1.1) hp
  have hc := congrArg (fun x ↦ coord (cocycleAlpha n lam) x 1) hs1
  rw [← basisElem_one (cocycleAlpha n lam)] at hc
  simp only [coord_neg, coord_basisElem, ↓reduceIte] at hc
  exact hneg hc

end CryptanalysisAttack

section KeyspaceCardinalities

/-- Cardinality `|F^{α_λ} C_n| = q ^ n` over a finite field `F` of cardinality `q`
(Section 5.2). -/
theorem card_rotationSubmodule {K : Type*} [Field K] [Fintype K] (n : ℕ) [NeZero n] (lam : Kˣ) :
    Nat.card (rotationSubmodule (cocycleAlpha n lam)) = (Fintype.card K) ^ n := by
  let eqFun : rotationSubmodule (cocycleAlpha n lam) ≃ (ZMod n → K) :=
    { toFun := fun s ↦ rotVec lam s.1
      invFun := fun a ↦ ⟨rotOfVec lam a, rotOfVec_mem_rotationSubmodule lam a⟩
      left_inv := fun s ↦ Subtype.ext (rotOfVec_rotVec_of_mem lam s.2)
      right_inv := fun a ↦ rotVec_rotOfVec lam a }
  rw [Nat.card_congr eqFun, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := ZMod n), ZMod.card]

/-- Cardinality `|Γ_{α_λ}| = q ^ (n / 2 + 1)` over a finite field `F` of cardinality `q`
(Section 5.2; equals `q ^ ((n + 1) / 2)` for odd `n` and `q ^ (n / 2 + 1)` for even `n`). -/
theorem card_reversibleSubmodule {K : Type*} [Field K] [Fintype K] (n : ℕ) [NeZero n] (lam : Kˣ) :
    Nat.card (reversibleSubmodule (cocycleAlpha n lam)) = (Fintype.card K) ^ (n / 2 + 1) := by
  let idx := Fin (n / 2 + 1)
  have hlt : ∀ j : idx, j.1 < n := by
    intro j
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  let eqFun : reversibleSubmodule (cocycleAlpha n lam) ≃ (idx → K) :=
    { toFun := fun t j ↦ reflVec lam t.1 (j.1 : ZMod n)
      invFun := fun f ↦
        let b : ZMod n → K := fun i ↦
          if h : ZMod.val i ≤ n / 2 then f ⟨ZMod.val i, Nat.lt_succ_of_le h⟩
          else f ⟨n - ZMod.val i, by
            have hv := ZMod.val_lt i
            omega⟩
        ⟨reflOfVec lam b, reflOfVec_mem_reversibleSubmodule lam (fun i ↦ by
          dsimp only [b]
          by_cases hi0 : ZMod.val i = 0
          · have hi : i = 0 := (ZMod.val_eq_zero i).mp hi0
            subst hi
            simp
          · have hv_lt : ZMod.val i < n := ZMod.val_lt i
            have hi_ne : i ≠ 0 := fun h ↦ hi0 (by simp [h])
            have hneg_val : ZMod.val (-i) = n - ZMod.val i := by
              rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne)]
            split_ifs with h1 h2 h3
            · rw [hneg_val] at h2
              congr 1
              apply Fin.ext
              dsimp only
              omega
            · congr 1
              apply Fin.ext
              dsimp only
              omega
            · congr 1
              apply Fin.ext
              dsimp only
              omega
            · rw [hneg_val] at h3
              omega)⟩
      left_inv := fun t ↦ by
        apply Subtype.ext
        have ht_refl : t.1 ∈ reflectionSubmodule (cocycleAlpha n lam) :=
          ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t.1).mp t.2).1
        have hsym : ∀ i : ZMod n, reflVec lam t.1 i = reflVec lam t.1 (-i) := by
          intro i
          have h := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t.1).mp t.2).2 (-i)
          simpa [reflVec, paperRY] using h
        conv_rhs => rw [← reflOfVec_reflVec_of_mem lam ht_refl]
        refine congrArg (reflOfVec lam) (funext fun i ↦ ?_)
        dsimp only
        split_ifs with h1
        · simp
        · rw [hsym i]
          have hneg_cast : ((n - ZMod.val i : ℕ) : ZMod n) = -i := by
            rw [eq_neg_iff_add_eq_zero]
            conv_lhs => rhs; rw [← ZMod.natCast_zmod_val i]
            rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt (ZMod.val_lt i)), ZMod.natCast_self]
          rw [hneg_cast]
      right_inv := fun f ↦ by
        ext j
        change reflVec lam (reflOfVec lam _) (j.1 : ZMod n) = f j
        rw [reflVec_reflOfVec]
        have hv : ZMod.val (j.1 : ZMod n) = j.1 := ZMod.val_cast_of_lt (hlt j)
        have hle : ZMod.val (j.1 : ZMod n) ≤ n / 2 := by
          have hj := j.2
          omega
        rw [dite_eq_left hle]
        congr 1
        ext
        exact hv }
  rw [Nat.card_congr eqFun, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := idx), Fintype.card_fin]

/-- For odd `n`, the cardinality `|Γ_{α_λ}|` equals `q ^ ((n + 1) / 2)` (Section 5.2). -/
theorem card_reversibleSubmodule_of_odd {K : Type*} [Field K] [Fintype K]
    (n : ℕ) [NeZero n] (hn : Odd n) (lam : Kˣ) :
    Nat.card (reversibleSubmodule (cocycleAlpha n lam)) =
      (Fintype.card K) ^ ((n + 1) / 2) := by
  rw [card_reversibleSubmodule]
  congr 1
  rcases hn with ⟨m, rfl⟩
  omega

/-- Keyspace product cardinality `|F^{α_λ} C_n × Γ_{α_λ}| = q ^ n * q ^ (n / 2 + 1)`
(Section 5.2). -/
theorem card_keyspace {K : Type*} [Field K] [Fintype K] (n : ℕ) [NeZero n] (lam : Kˣ) :
    Nat.card (rotationSubmodule (cocycleAlpha n lam) ×
        reversibleSubmodule (cocycleAlpha n lam)) =
      (Fintype.card K) ^ n * (Fintype.card K) ^ (n / 2 + 1) := by
  rw [Nat.card_prod, card_rotationSubmodule, card_reversibleSubmodule]

end KeyspaceCardinalities

end Papers.arxiv_2207_10979

end
