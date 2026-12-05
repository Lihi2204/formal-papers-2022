module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10635.CodimensionOne
public import Papers.arxiv_2203_10635.Quaternions

import Mathlib.NumberTheory.SumFourSquares

/-!
# Dimension Four and Four-Block Construction (`arXiv:2203.10635`, Section 5)

Formalization of Section 5 (`main.tex`, lines 135–137, 567–658)
and the four-block helper lemmas for Section 6 (`main.tex` lines 675–682, 719–723) of
Fernando Chamizo and Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*:
1. Extension from size $1$ to $4$ in dimension $4$ (`extendableNormSet_four_one_four`) via left
   multiplication by the quaternion basis $\{1, \mathbf{i}, \mathbf{j}, \mathbf{k}\}$.
2. Codimension-one extension from size $3$ to $4$ (`extendableNormSet_four_three_four`) from
   the even-dimension codimension-one theorem.
3. Extension from size $2$ to $3$ (`extendableNormSet_four_two_three`) and hence to $4$
   (`extendableNormSet_four_two_four`) using Cremona–Spira representation and quaternion right
   Bézout divisibility, proved purely over `ℤ` without rational denominators.
4. Full dimension-$4$ theorem (, `extendableNormSet_four_eq`), affirmative resolution
   of the $4$-dimensional basis extension problem (`hasExtendableOrthoBasis_four`), proof of the
   Lacalle–Gatti conjecture (, `fourDimExtendableConjecture_true`), and a
   concrete composite-norm witness at $N = 126$.
5. Four-block constructions (`exists_four_mem_orthogonalIntSet`,
   `exists_four_block_orthogonalIntSet`) via Lagrange's four-square theorem for Section 6.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `extendableNormSet_four_one_four`
- `extendableNormSet_four_three_four`
- `extendableNormSet_four_two_three`
- `extendableNormSet_four_two_four`
- `extendableNormSet_four_eq`
- `hasExtendableOrthoBasis_four`
- `fourDimExtendableConjecture_true`
- `hundredTwentySix_two_mem_orthogonalIntSet`
- `hundredTwentySix_two_extends_basis`
- `exists_four_mem_orthogonalIntSet`
- `exists_four_block_orthogonalIntSet`

## Source correspondence

Specification file: `main.tex`:
-  (lines 135–137): `fourDimExtendableConjecture_true`.
- Concrete witness at $N = 126$ (lines 140–148):
  `hundredTwentySix_two_mem_orthogonalIntSet`,
  `hundredTwentySix_two_extends_basis`.
-  (lines 571–573): `extendableNormSet_four_eq`,
  `hasExtendableOrthoBasis_four`.
- Case $n_1 = 1$ (lines 578–585): `extendableNormSet_four_one_four`.
- Case $n_1 = 3$ (line 587): `extendableNormSet_four_three_four`.
- Case $n_1 = 2$ (lines 590–658): `extendableNormSet_four_two_three`,
  `extendableNormSet_four_two_four`.
- Four-block construction for Section 6 (lines 675–682, 719–723):
  `exists_four_mem_orthogonalIntSet`,
  `exists_four_block_orthogonalIntSet`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion

namespace Papers.arxiv_2203_10635

/-! ### Cases `n₁ = 1` and `n₁ = 3` in dimension `4` -/

section CasesOneAndThree

/-- In dimension $d = 4$, every singleton orthogonal integral set of positive norm extends to an
orthogonal basis of size $4$: $\mathcal{C}_4(1, 4) = \mathbb{Z}^+$. -/
theorem extendableNormSet_four_one_four : extendableNormSet 4 1 4 = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
  have hNpos : 0 < N := hN
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSdot.1
  have hvsq : v ⬝ᵥ v = (N : ℤ) := hSdot.2.1 v (Finset.mem_singleton_self v)
  refine ⟨_, leftMulBasis_mem_orthogonalIntSet hNpos hvsq, ?_⟩
  rw [Finset.singleton_subset_iff]
  simp [quatToVec4_vec4ToQuat]

/-- In dimension $d = 4$, codimension-one orthogonal sets of positive norm extend to size $4$:
$\mathcal{C}_4(3, 4) = \mathbb{Z}^+$. -/
theorem extendableNormSet_four_three_four : extendableNormSet 4 3 4 = Set.Ici 1 :=
  extendableNormSet_pred_self_of_even (show Even 4 from ⟨2, rfl⟩)

end CasesOneAndThree

/-! ### Case `n₁ = 2` in dimension `4` (`main.tex` lines 590–658) -/

section CaseTwo

private lemma singleton_mem_orthogonalIntSet {d N : ℕ} {w : Fin d → ℤ}
    (hw : w ⬝ᵥ w = (N : ℤ)) :
    ({w} : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N 1 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_singleton w, fun v hv ↦ (Finset.mem_singleton.mp hv) ▸ hw, ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
  exact False.elim (huv (hu.trans hv.symm))

private lemma quat_zsmul_left_cancel {c : ℤ} (hc : c ≠ 0) {x y : ℍ[ℤ]}
    (h : c • x = c • y) : x = y := by
  ext
  · exact mul_left_cancel₀ hc (by simpa using congrArg QuaternionAlgebra.re h)
  · exact mul_left_cancel₀ hc (by simpa using congrArg QuaternionAlgebra.imI h)
  · exact mul_left_cancel₀ hc (by simpa using congrArg QuaternionAlgebra.imJ h)
  · exact mul_left_cancel₀ hc (by simpa using congrArg QuaternionAlgebra.imK h)

private lemma odd_of_dotProduct_eq_sq_of_isPrimitive {ℓ : Fin 3 → ℤ} {Q : ℕ}
    (hℓ : ℓ ⬝ᵥ ℓ = (Q : ℤ) ^ 2) (hprim : IsPrimitive (vecToQuat ℓ)) :
    Odd (Q : ℤ) := by
  by_contra hne
  have hQe : Even (Q : ℤ) := Int.not_odd_iff_even.mp hne
  have hmod : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x ↦ by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk]; ring_nf; omega
    · right; rw [hk]; ring_nf; omega
  have hpar0 : ∀ x : ℤ, x ^ 2 % 4 = 0 → Even x := fun x hx ↦ by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, hk⟩
    · exfalso; rw [hk] at hx; ring_nf at hx; omega
  have hQ4 : ((Q : ℤ) ^ 2) % 4 = 0 := by
    rcases hQe with ⟨k, hk⟩
    rw [hk]; ring_nf; omega
  have hsum : ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2 = (Q : ℤ) ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hℓ
  have h0 := hmod (ℓ 0)
  have h1 := hmod (ℓ 1)
  have h2 := hmod (ℓ 2)
  have hsum4 : (ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2) % 4 = 0 := by rw [hsum, hQ4]
  have hall : ℓ 0 ^ 2 % 4 = 0 ∧ ℓ 1 ^ 2 % 4 = 0 ∧ ℓ 2 ^ 2 % 4 = 0 := by omega
  obtain ⟨b0, hb0⟩ := hpar0 _ hall.1
  obtain ⟨b1, hb1⟩ := hpar0 _ hall.2.1
  obtain ⟨b2, hb2⟩ := hpar0 _ hall.2.2
  have hdiv := isPrimitive_iff_dvd.mp hprim 2 (by omega)
    ⟨⟨0, by simp⟩, ⟨b0, by simp; omega⟩, ⟨b1, by simp; omega⟩, ⟨b2, by simp; omega⟩⟩
  omega

private lemma quat_self_mul_star (q : ℍ[ℤ]) : q * star q = q.normSq • (1 : ℍ[ℤ]) := by
  rw [Quaternion.self_mul_star]
  ext <;> simp

private lemma quat_star_mul_self (q : ℍ[ℤ]) : star q * q = q.normSq • (1 : ℍ[ℤ]) := by
  rw [Quaternion.star_mul_self]
  ext <;> simp

private lemma exists_ortho_vec_of_conj_unit {N Q : ℕ} (hQ : 0 < Q) (hQodd : Odd (Q : ℤ))
    {qv qw q u u' : ℍ[ℤ]} (hqv : qv.normSq = (N : ℤ)) (hq : q.normSq = (Q : ℤ))
    (hu : u = Quaternion.basisI ℤ ∨ u = Quaternion.basisJ ℤ ∨ u = Quaternion.basisK ℤ)
    (hu'_re : u'.re = 0) (hu'_norm : u'.normSq = 1) (huu' : (u * star u').re = 0)
    (hprim : IsPrimitive (q * u * star q))
    (hmul : (q * u * star q) * qv = (Q : ℤ) • qw) :
    ∃ uVec : Fin 4 → ℤ,
      uVec ⬝ᵥ uVec = (N : ℤ) ∧
      quatToVec4 qv ⬝ᵥ uVec = 0 ∧
      quatToVec4 qw ⬝ᵥ uVec = 0 := by
  obtain ⟨q₁, q₂, hbez⟩ := exists_quat_bezout_two hu hprim
  let s : ℍ[ℤ] := star q * qv
  let t : ℍ[ℤ] := q₁ * qv + q₂ * qw
  have h2s : (2 : ℤ) • s = (Q : ℤ) • t := by
    calc
      (2 : ℤ) • s = s + s := two_smul ℤ s
      _ = ((1 : ℍ[ℤ]) + 1) * s := by rw [add_mul, one_mul]
      _ = (2 : ℍ[ℤ]) * (star q * qv) := by rw [one_add_one_eq_two]
      _ = (q₁ * q + q₂ * q * u) * (star q * qv) := by rw [hbez]
      _ = q₁ * (q * star q) * qv + q₂ * ((q * u * star q) * qv) := by
        rw [add_mul]
        simp only [mul_assoc]
      _ = q₁ * ((Q : ℤ) • (1 : ℍ[ℤ])) * qv + q₂ * ((Q : ℤ) • qw) := by
        rw [quat_self_mul_star, hq, hmul]
      _ = (Q : ℤ) • (q₁ * qv) + (Q : ℤ) • (q₂ * qw) := by
        rw [mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm]
      _ = (Q : ℤ) • t := (smul_add (Q : ℤ) (q₁ * qv) (q₂ * qw)).symm
  obtain ⟨k, hk⟩ := hQodd
  let r : ℍ[ℤ] := ⟨s.re - k * t.re, s.imI - k * t.imI, s.imJ - k * t.imJ, s.imK - k * t.imK⟩
  have hQr : (Q : ℤ) • r = s := by
    have hre : 2 * s.re = (Q : ℤ) * t.re := by
      simpa only [QuaternionAlgebra.re_smul, smul_eq_mul] using congrArg QuaternionAlgebra.re h2s
    have himI : 2 * s.imI = (Q : ℤ) * t.imI := by
      simpa only [QuaternionAlgebra.imI_smul, smul_eq_mul] using
        congrArg QuaternionAlgebra.imI h2s
    have himJ : 2 * s.imJ = (Q : ℤ) * t.imJ := by
      simpa only [QuaternionAlgebra.imJ_smul, smul_eq_mul] using
        congrArg QuaternionAlgebra.imJ h2s
    have himK : 2 * s.imK = (Q : ℤ) * t.imK := by
      simpa only [QuaternionAlgebra.imK_smul, smul_eq_mul] using
        congrArg QuaternionAlgebra.imK h2s
    ext
    · calc
        (Q : ℤ) * (s.re - k * t.re) = (Q : ℤ) * s.re - k * ((Q : ℤ) * t.re) := by ring
        _ = (2 * k + 1) * s.re - k * (2 * s.re) := by rw [← hre, hk]
        _ = s.re := by ring
    · calc
        (Q : ℤ) * (s.imI - k * t.imI) = (Q : ℤ) * s.imI - k * ((Q : ℤ) * t.imI) := by ring
        _ = (2 * k + 1) * s.imI - k * (2 * s.imI) := by rw [← himI, hk]
        _ = s.imI := by ring
    · calc
        (Q : ℤ) * (s.imJ - k * t.imJ) = (Q : ℤ) * s.imJ - k * ((Q : ℤ) * t.imJ) := by ring
        _ = (2 * k + 1) * s.imJ - k * (2 * s.imJ) := by rw [← himJ, hk]
        _ = s.imJ := by ring
    · calc
        (Q : ℤ) * (s.imK - k * t.imK) = (Q : ℤ) * s.imK - k * ((Q : ℤ) * t.imK) := by ring
        _ = (2 * k + 1) * s.imK - k * (2 * s.imK) := by rw [← himK, hk]
        _ = s.imK := by ring
  let qu : ℍ[ℤ] := q * u' * r
  let uVec : Fin 4 → ℤ := quatToVec4 qu
  have hQqu : (Q : ℤ) • qu = (q * u' * star q) * qv := by
    calc
      (Q : ℤ) • qu = (q * u') * ((Q : ℤ) • r) := by
        dsimp [qu]
        rw [mul_smul_comm]
      _ = (q * u') * (star q * qv) := by rw [hQr]
      _ = (q * u' * star q) * qv := by simp only [mul_assoc]
  have hQne : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
  have hQ2ne : (Q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hQne
  refine ⟨uVec, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ hQ2ne ?_
    calc
      (Q : ℤ) ^ 2 * (uVec ⬝ᵥ uVec) = (Q : ℤ) ^ 2 * qu.normSq := by
        rw [dotProduct_self_quatToVec4]
      _ = ((Q : ℤ) • qu).normSq := by rw [Quaternion.normSq_smul]
      _ = ((q * u' * star q) * qv).normSq := by rw [hQqu]
      _ = q.normSq * u'.normSq * (star q).normSq * qv.normSq := by
        simp only [map_mul Quaternion.normSq]
      _ = (Q : ℤ) ^ 2 * (N : ℤ) := by
        rw [Quaternion.normSq_star, hq, hu'_norm, hqv]
        ring
  · refine mul_left_cancel₀ hQne ?_
    have hpure : q * u' * star q =
        vecToQuat (conjVec q (quatToVec3 u')) := by
      rw [vecToQuat_conjVec, vecToQuat_quatToVec3_of_re_eq_zero hu'_re]
    calc
      (Q : ℤ) * (quatToVec4 qv ⬝ᵥ uVec)
          = quatToVec4 qv ⬝ᵥ ((Q : ℤ) • uVec) := by
        rw [dotProduct_smul, smul_eq_mul]
      _ = quatToVec4 qv ⬝ᵥ quatToVec4 ((Q : ℤ) • qu) := by
        dsimp [uVec]
        rw [quatToVec4_smul]
      _ = quatToVec4 qv ⬝ᵥ quatToVec4 ((q * u' * star q) * qv) := by
        rw [hQqu]
      _ = 0 := by
        rw [hpure, dotProduct_quatToVec4_vecToQuat_mul]
      _ = (Q : ℤ) * 0 := by rw [mul_zero]
  · refine mul_left_cancel₀ hQ2ne ?_
    have hre0 : ((q * u * star q) * star (q * u' * star q)).re = 0 := by
      have hstar : star (q * u' * star q) = q * star u' * star q := by
        simp only [star_mul, star_star, mul_assoc]
      have hprod : (q * u * star q) * (q * star u' * star q) =
          q.normSq • (q * (u * star u') * star q) := by
        calc
          (q * u * star q) * (q * star u' * star q)
              = q * u * (star q * q) * star u' * star q := by simp only [mul_assoc]
          _ = q * u * (q.normSq • (1 : ℍ[ℤ])) * star u' * star q := by
            rw [quat_star_mul_self]
          _ = q.normSq • (q * (u * star u') * star q) := by
            rw [mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc]
            simp only [mul_assoc]
      have hpure : u * star u' = vecToQuat (quatToVec3 (u * star u')) :=
        (vecToQuat_quatToVec3_of_re_eq_zero huu').symm
      rw [hstar, hprod, Quaternion.re_smul, smul_eq_mul, hpure,
        re_mul_vecToQuat_mul_star, mul_zero]
    calc
      (Q : ℤ) ^ 2 * (quatToVec4 qw ⬝ᵥ uVec)
          = ((Q : ℤ) • quatToVec4 qw) ⬝ᵥ ((Q : ℤ) • uVec) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      _ = quatToVec4 ((Q : ℤ) • qw) ⬝ᵥ quatToVec4 ((Q : ℤ) • qu) := by
        dsimp [uVec]
        rw [quatToVec4_smul, quatToVec4_smul]
      _ = quatToVec4 ((q * u * star q) * qv) ⬝ᵥ
            quatToVec4 ((q * u' * star q) * qv) := by
        rw [hmul, hQqu]
      _ = qv.normSq *
            (quatToVec4 (q * u * star q) ⬝ᵥ
              quatToVec4 (q * u' * star q)) :=
        dotProduct_quatToVec4_mul_right _ _ qv
      _ = qv.normSq * ((q * u * star q) * star (q * u' * star q)).re := by
        rw [dotProduct_quatToVec4]
      _ = 0 := by rw [hre0, mul_zero]
      _ = (Q : ℤ) ^ 2 * 0 := by rw [mul_zero]

/-- In dimension $d = 4$, every orthogonal pair of integral vectors of positive norm extends to
an orthogonal triple of the same norm: $\mathcal{C}_4(2, 3) = \mathbb{Z}^+$. -/
theorem extendableNormSet_four_two_three : extendableNormSet 4 2 3 = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
  have hNpos : 0 < N := hN
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
  obtain ⟨v, w, hvw_ne, hSeq⟩ := Finset.card_eq_two.mp hSdot.1
  have hvmem : v ∈ S := hSeq ▸ Finset.mem_insert_self v {w}
  have hwmem : w ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have hvsq : v ⬝ᵥ v = (N : ℤ) := hSdot.2.1 v hvmem
  have hwsq : w ⬝ᵥ w = (N : ℤ) := hSdot.2.1 w hwmem
  have hvw : v ⬝ᵥ w = 0 := hSdot.2.2 hvmem hwmem hvw_ne
  have hwv : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvw]
  let qv : ℍ[ℤ] := vec4ToQuat v
  let qw : ℍ[ℤ] := vec4ToQuat w
  have hqv_norm : qv.normSq = (N : ℤ) := by rw [normSq_vec4ToQuat, hvsq]
  have hqw_norm : qw.normSq = (N : ℤ) := by rw [normSq_vec4ToQuat, hwsq]
  let p : ℍ[ℤ] := qw * star qv
  have hp_re : p.re = 0 := by
    have hre : p.re = quatToVec4 qw ⬝ᵥ quatToVec4 qv :=
      (dotProduct_quatToVec4 qw qv).symm
    simpa [qv, qw, quatToVec4_vec4ToQuat, hwv] using hre
  let m : Fin 3 → ℤ := quatToVec3 p
  have hm_quat : vecToQuat m = p := vecToQuat_quatToVec3_of_re_eq_zero hp_re
  have hm_mul : vecToQuat m * qv = (N : ℤ) • qw := by
    calc
      vecToQuat m * qv = (qw * star qv) * qv := by rw [hm_quat]
      _ = qw * (star qv * qv) := mul_assoc qw (star qv) qv
      _ = qw * (qv.normSq • (1 : ℍ[ℤ])) := by rw [quat_star_mul_self]
      _ = (N : ℤ) • qw := by rw [hqv_norm, mul_smul_comm, mul_one]
  have hm_sq : m ⬝ᵥ m = (N : ℤ) ^ 2 := by
    calc
      m ⬝ᵥ m = (vecToQuat m).normSq := (normSq_vecToQuat m).symm
      _ = (qw * star qv).normSq := by rw [hm_quat]
      _ = qw.normSq * qv.normSq := by rw [map_mul Quaternion.normSq, Quaternion.normSq_star]
      _ = (N : ℤ) ^ 2 := by rw [hqw_norm, hqv_norm, sq]
  obtain ⟨g, Q, ℓ, hgpos, hQpos, hNQ, hprim, hm_smul, hℓ_sq⟩ :=
    exists_primitive_div_of_dotProduct_eq_sq hNpos hm_sq
  have hℓ_mul : vecToQuat ℓ * qv = (Q : ℤ) • qw := by
    have hgne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hgpos.ne'
    refine quat_zsmul_left_cancel hgne ?_
    calc
      (g : ℤ) • (vecToQuat ℓ * qv)
          = ((g : ℤ) • vecToQuat ℓ) * qv := (smul_mul_assoc _ _ _).symm
      _ = vecToQuat m * qv := by rw [hm_smul, vecToQuat_smul]
      _ = (N : ℤ) • qw := hm_mul
      _ = (g : ℤ) • ((Q : ℤ) • qw) := by rw [hNQ, Nat.cast_mul, mul_smul]
  have hQodd : Odd (Q : ℤ) := odd_of_dotProduct_eq_sq_of_isPrimitive hℓ_sq hprim
  obtain ⟨q, hq_norm, hq_mem⟩ :=
    exists_conj_unit_eq_vecToQuat_of_dotProduct hQpos hℓ_sq hprim
  have hq_cases : vecToQuat ℓ = q * Quaternion.basisI ℤ * star q ∨
      vecToQuat ℓ = q * Quaternion.basisJ ℤ * star q ∨
      vecToQuat ℓ = q * Quaternion.basisK ℤ * star q := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hq_mem
  have hex_uVec : ∃ uVec : Fin 4 → ℤ,
      uVec ⬝ᵥ uVec = (N : ℤ) ∧ v ⬝ᵥ uVec = 0 ∧ w ⬝ᵥ uVec = 0 := by
    have hqv4 : quatToVec4 qv = v := quatToVec4_vec4ToQuat v
    have hqw4 : quatToVec4 qw = w := quatToVec4_vec4ToQuat w
    rcases hq_cases with hℓ_eq | hℓ_eq | hℓ_eq
    · obtain ⟨uVec, hu1, hu2, hu3⟩ := exists_ortho_vec_of_conj_unit hQpos hQodd hqv_norm hq_norm
        (Or.inl rfl) rfl Quaternion.normSq_basisJ (by simp)
        (hℓ_eq ▸ hprim) (hℓ_eq ▸ hℓ_mul)
      exact ⟨uVec, hu1, hqv4 ▸ hu2, hqw4 ▸ hu3⟩
    · obtain ⟨uVec, hu1, hu2, hu3⟩ := exists_ortho_vec_of_conj_unit hQpos hQodd hqv_norm hq_norm
        (Or.inr (Or.inl rfl)) rfl Quaternion.normSq_basisK (by simp)
        (hℓ_eq ▸ hprim) (hℓ_eq ▸ hℓ_mul)
      exact ⟨uVec, hu1, hqv4 ▸ hu2, hqw4 ▸ hu3⟩
    · obtain ⟨uVec, hu1, hu2, hu3⟩ := exists_ortho_vec_of_conj_unit hQpos hQodd hqv_norm hq_norm
        (Or.inr (Or.inr rfl)) rfl Quaternion.normSq_basisI (by simp)
        (hℓ_eq ▸ hprim) (hℓ_eq ▸ hℓ_mul)
      exact ⟨uVec, hu1, hqv4 ▸ hu2, hqw4 ▸ hu3⟩
  obtain ⟨uVec, huVec_norm, hvu, hwu⟩ := hex_uVec
  have horth : ∀ x ∈ S, ∀ y ∈ ({uVec} : Finset (Fin 4 → ℤ)), x ⬝ᵥ y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hy]
    rw [hSeq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hvu
    · rw [Finset.mem_singleton.mp hx']
      exact hwu
  have hU := orthogonalIntSet_disjoint_union_of_pos hNpos hS
    (singleton_mem_orthogonalIntSet huVec_norm) horth
  exact ⟨S ∪ {uVec}, hU, Finset.subset_union_left⟩

/-- In dimension $d = 4$, every orthogonal pair of integral vectors of positive norm extends to
an orthogonal basis of size $4$: $\mathcal{C}_4(2, 4) = \mathbb{Z}^+$. -/
theorem extendableNormSet_four_two_four : extendableNormSet 4 2 4 = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
  have h23 : N ∈ extendableNormSet 4 2 3 := by
    rw [extendableNormSet_four_two_three]
    exact hN
  have h34 : N ∈ extendableNormSet 4 3 4 := by
    rw [extendableNormSet_four_three_four]
    exact hN
  exact extendableNormSet_trans h23 h34

end CaseTwo

/-! ### Dimension-4 theorem, conjecture, and witness -/

section DimensionFourMain

/-- Theorem  (`main.tex` lines 571–573): for all $1 \le n_1 < n_2 \le 4$,
$\mathcal{C}_4(n_1, n_2) = \mathbb{Z}^+$. -/
theorem extendableNormSet_four_eq {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h12 : n₁ < n₂) (h24 : n₂ ≤ 4) :
    extendableNormSet 4 n₁ n₂ = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) ?_
  have hsub : extendableNormSet 4 n₁ 4 ⊆ extendableNormSet 4 n₁ n₂ :=
    extendableNormSet_subset_mono_right h12.le h24
  have h13 : n₁ ≤ 3 := by omega
  have hfull : extendableNormSet 4 n₁ 4 = Set.Ici 1 := by
    interval_cases n₁
    · exact extendableNormSet_four_one_four
    · exact extendableNormSet_four_two_four
    · exact extendableNormSet_four_three_four
  rwa [hfull] at hsub

/-- Dimension $4$ unconditionally satisfies `HasExtendableOrthoBasis 4`. -/
theorem hasExtendableOrthoBasis_four : HasExtendableOrthoBasis 4 := by
  rw [hasExtendableOrthoBasis_iff_extendableNormSet_eq]
  intro n₁ n₂ h1 h12 h24
  exact extendableNormSet_four_eq h1 h12 h24

/-- Resolution of Conjecture  (`main.tex` lines 135–137):
`FourDimExtendableConjecture` holds unconditionally. -/
theorem fourDimExtendableConjecture_true : FourDimExtendableConjecture := by
  rw [fourDimExtendableConjecture_iff]
  exact hasExtendableOrthoBasis_four

/-- Section 1 non-prime witness: `{(4, 5, 6, 7), (-7, -2, -3, 8)} ∈ O_4(126, 2)`. -/
theorem hundredTwentySix_two_mem_orthogonalIntSet :
    ({![4, 5, 6, 7], ![-7, -2, -3, 8]} : Finset (Fin 4 → ℤ)) ∈ orthogonalIntSet 4 126 2 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact False.elim (huv rfl) | decide

/-- Witness verification of `hasExtendableOrthoBasis_four` and `extendableNormSet_four_eq` at the
composite norm $N = 126$: `{(4, 5, 6, 7), (-7, -2, -3, 8)} ∈ O_4(126, 2)` extends to an
orthogonal integral basis of `EuclideanSpace ℝ (Fin 4)` of norm $\sqrt{126}$. -/
theorem hundredTwentySix_two_extends_basis :
    126 ∈ extendableNormSet 4 2 4 ∧
      ({![4, 5, 6, 7], ![-7, -2, -3, 8]} : Finset (Fin 4 → ℤ)) ∈ orthogonalIntSet 4 126 2 ∧
      ∃ b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
        intVecToEuclidean '' (({![4, 5, 6, 7], ![-7, -2, -3, 8]} : Finset (Fin 4 → ℤ)) :
            Set (Fin 4 → ℤ)) ⊆ Set.range b ∧
          Set.range b =
            intVecToEuclidean ''
              (({![4, 5, 6, 7], ![-7, -2, -3, 8], ![-5, -4, 9, -2], ![-6, 9, 0, -3]} :
                Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) ∧
          (∀ i, b i ∈ Set.range intVecToEuclidean) ∧
          (∀ i, ‖b i‖ = Real.sqrt 126) ∧
          Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0 := by
  have h126 : 126 ∈ extendableNormSet 4 2 4 := by
    rw [extendableNormSet_four_eq (by omega) (by omega) (by omega)]
    decide
  have hfull := hundredTwentySix_basis_mem_orthogonalIntSet
  have hsub : ({![4, 5, 6, 7], ![-7, -2, -3, 8]} : Finset (Fin 4 → ℤ)) ⊆
      {![4, 5, 6, 7], ![-7, -2, -3, 8], ![-5, -4, 9, -2], ![-6, 9, 0, -3]} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  obtain ⟨b, hrange, hint, hnorm, horth⟩ := exists_basis_of_mem_orthogonalIntSet (by omega) hfull
  refine ⟨h126, hundredTwentySix_two_mem_orthogonalIntSet, b, ?_, hrange, hint, hnorm, horth⟩
  rw [hrange]
  exact Set.image_mono (Finset.coe_subset.mpr hsub)

end DimensionFourMain

/-! ### Four-block construction for Section 6 (`main.tex` lines 675–682, 719–723) -/

section FourBlockConstruction

/-- For every positive integer $N$, there exists a full $4$-element orthogonal integral basis
set in $\mathcal{O}_4(N, 4)$. -/
theorem exists_four_mem_orthogonalIntSet {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset (Fin 4 → ℤ), S ∈ orthogonalIntSet 4 N 4 := by
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares N
  let v : Fin 4 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]
  have hv : v ⬝ᵥ v = (N : ℤ) := by
    have hsumZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (N : ℤ) := by
      exact_mod_cast hsum
    simpa [v, dotProduct, Fin.sum_univ_four, sq] using hsumZ
  exact ⟨_, leftMulBasis_mem_orthogonalIntSet hN hv⟩

/-- Four-block orthogonal construction: whenever $4k \le d$ and $N > 0$, there exists an
orthogonal set $S \in \mathcal{O}_d(N, 4k)$ all of whose vectors are supported on the first $4k$
coordinates. -/
theorem exists_four_block_orthogonalIntSet {k d N : ℕ} (hk : 4 * k ≤ d) (hN : 0 < N) :
    ∃ S ∈ orthogonalIntSet d N (4 * k),
      ∀ v ∈ S, ∀ j : Fin d, 4 * k ≤ j.1 → v j = 0 := by
  induction k with
  | zero =>
    refine ⟨∅, ?_, fun _ h _ _ ↦ False.elim (Finset.notMem_empty _ h)⟩
    rw [mem_orthogonalIntSet_iff_dotProduct]
    simp
  | succ k ih =>
    obtain ⟨S₀, hS₀, hS₀_supp⟩ := ih (by omega)
    obtain ⟨B, hB⟩ := exists_four_mem_orthogonalIntSet hN
    let ι : Fin 4 ↪ Fin d :=
      ⟨fun i ↦ ⟨4 * k + i.1, by omega⟩, fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val hab
        dsimp at this
        omega)⟩
    let S₁ : Finset (Fin d → ℤ) := B.image (embedIntVec ι)
    have hS₁ : S₁ ∈ orthogonalIntSet d N 4 := embedIntVec_image_mem_orthogonalIntSet ι hB
    have hrange : ∀ j : Fin d, j.1 < 4 * k → j ∉ Set.range ι := by
      rintro j hj ⟨i, rfl⟩
      have hval : (ι i).1 = 4 * k + i.1 := rfl
      rw [hval] at hj
      omega
    have hrange_ge : ∀ j : Fin d, 4 * (k + 1) ≤ j.1 → j ∉ Set.range ι := by
      rintro j hj ⟨i, rfl⟩
      have hval : (ι i).1 = 4 * k + i.1 := rfl
      rw [hval] at hj
      omega
    have horth : ∀ u ∈ S₀, ∀ v ∈ S₁, u ⬝ᵥ v = 0 := by
      intro u hu v hv
      rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < 4 * k
      · rw [embedIntVec_apply_not_mem_range ι b (hrange j hj), mul_zero]
      · rw [hS₀_supp u hu j (by omega), zero_mul]
    have hU := orthogonalIntSet_disjoint_union_of_pos hN hS₀ hS₁ horth
    rw [show 4 * k + 4 = 4 * (k + 1) by omega] at hU
    refine ⟨S₀ ∪ S₁, hU, fun v hv j hj ↦ ?_⟩
    rcases Finset.mem_union.mp hv with hv₀ | hv₁
    · exact hS₀_supp v hv₀ j (by omega)
    · rcases Finset.mem_image.mp hv₁ with ⟨b, _, rfl⟩
      exact embedIntVec_apply_not_mem_range ι b (hrange_ge j hj)

end FourBlockConstruction

end Papers.arxiv_2203_10635

end
