/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "The
   g-Drazin invertibility in a Banach algebra", arXiv:2203.07568,
   https://arxiv.org/abs/2203.07568. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07568.AntiTriangular

/-!
# Quadratic Conditions for Anti-Triangular Matrices over a Banach Algebra

Formalization of the second half of Section 2 (`Theorem 2.6` and `Corollaries 2.7--2.8`) of
Huanyin Chen and Marjan Sheibani, *"The g-Drazin invertibility in a Banach algebra"*
(`arXiv:2203.07568`).

## Main declarations

* `Papers.arxiv_2203_07568.theorem_2_6`: Theorem 2.6 (g-Drazin invertibility of
  $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ when $a, b, b^{\pi} a \in \mathcal{A}^d$,
  $b^{\pi}(a b^2) = 0$, and $b^{\pi}(a b a) = 0$).
* `Papers.arxiv_2203_07568.corollary_2_7`: Corollary 2.7 (case $a b^2 = 0$ and $a b a = 0$).
* `Papers.arxiv_2203_07568.corollary_2_8`: Corollary 2.8 (case $b^{\pi} a b = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter Topology

section Section2Quadratic

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- **Theorem 2.6** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$. If $b^{\pi}(a b^2) = 0$ and $b^{\pi}(a b a) = 0$, then
$\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem theorem_2_6 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (h1 : gDrazinSpectralIdempotent b * (a * b ^ 2) = 0)
    (h2 : gDrazinSpectralIdempotent b * (a * b * a) = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let bd := gDrazinInverse b
  let bp := gDrazinSpectralIdempotent b
  have hbp_idem : IsIdempotentElem bp := isIdempotentElem_gDrazinSpectralIdempotent b
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have hbpabd : bp * a * bd = 0 := by
    dsimp [bd]
    have hbd1 : gDrazinInverse b = b * gDrazinInverse b ^ 2 := by
      calc gDrazinInverse b = gDrazinInverse b * b * gDrazinInverse b :=
            (gDrazinInverse_mul_self b).symm
        _ = (b * gDrazinInverse b) * gDrazinInverse b := by rw [← (commute_gDrazinInverse b).eq]
        _ = b * gDrazinInverse b ^ 2 := by rw [mul_assoc, ← _root_.sq]
    have hbd2 : gDrazinInverse b ^ 2 = b * gDrazinInverse b ^ 3 := by
      calc gDrazinInverse b ^ 2 = gDrazinInverse b * gDrazinInverse b := _root_.sq _
        _ = (b * gDrazinInverse b ^ 2) * gDrazinInverse b := by rw [← hbd1]
        _ = b * gDrazinInverse b ^ 3 := by rw [mul_assoc, ← pow_succ]
    have hbd3 : gDrazinInverse b = b ^ 2 * gDrazinInverse b ^ 3 := by
      calc gDrazinInverse b = b * gDrazinInverse b ^ 2 := hbd1
        _ = b * (b * gDrazinInverse b ^ 3) := congrArg (b * ·) hbd2
        _ = b ^ 2 * gDrazinInverse b ^ 3 := by rw [← mul_assoc, ← _root_.sq]
    calc bp * a * gDrazinInverse b
        = bp * a * (b ^ 2 * gDrazinInverse b ^ 3) := congrArg (bp * a * ·) hbd3
      _ = (bp * (a * b ^ 2)) * gDrazinInverse b ^ 3 := by simp only [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  rw [(theorem_2_2 ha hb hbpa hbpabd).1]
  let u := bp * a
  let v := bp * b
  have huv2 : u * v ^ 2 = 0 := by
    dsimp [u, v]; rw [_root_.sq]
    calc bp * a * (bp * b * (bp * b))
        = bp * a * (b * bp * (b * bp)) := by rw [← hbp_comm.eq]
      _ = bp * a * (b * (bp * b) * bp) := by simp only [mul_assoc]
      _ = bp * a * (b * (b * bp) * bp) := by rw [← hbp_comm.eq]
      _ = (bp * (a * b ^ 2)) * (bp * bp) := by rw [_root_.sq]; simp only [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  have huvu : u * v * u = 0 := by
    dsimp [u, v]
    have hmid : bp * a * (b * bp) * (bp * a) = bp * a * b * bp * a := by
      calc bp * a * (b * bp) * (bp * a) = bp * a * b * (bp * bp) * a := by simp only [mul_assoc]
        _ = bp * a * b * bp * a := by rw [hbp_idem.eq]
    rw [← hbp_comm.eq, hmid]
    dsimp [bp]; rw [gDrazinSpectralIdempotent_def, mul_sub, sub_mul, mul_one]
    have ht1 : (1 - b * gDrazinInverse b) * a * b * a = 0 := by
      rw [gDrazinSpectralIdempotent_def] at h2; simpa [mul_assoc] using h2
    have ht2 : (1 - b * gDrazinInverse b) * a * b * (b * gDrazinInverse b) * a = 0 := by
      calc (1 - b * gDrazinInverse b) * a * b * (b * gDrazinInverse b) * a
          = ((1 - b * gDrazinInverse b) * (a * b ^ 2)) * (gDrazinInverse b * a) := by
              rw [_root_.sq]; simp only [mul_assoc]
        _ = 0 := by
              rw [gDrazinSpectralIdempotent_def] at h1; rw [h1, zero_mul]
    rw [ht1, ht2, sub_zero]
  let N := antiTriangularMatrix u v
  refine isGDrazinInvertible_of_sq ?_
  have hN2 : N ^ 2 = mat2 (u ^ 2 + v) u (v * u) v := by
    rw [_root_.sq]; dsimp [N]; rw [antiTriangularMatrix_def, mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, mul_one,
      one_mul, _root_.sq]
  let P := mat2 (u ^ 2) u 0 0
  let Q := mat2 v 0 (v * u) v
  have hN2_split : N ^ 2 = P + Q := by
    rw [hN2]; dsimp [P, Q]; rw [mat2_add]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hP_inv : IsGDrazinInvertible P := by
    dsimp [P]
    exact isGDrazinInvertible_upperTriangular_of_bottomRight_qnil
      hbpa.pow_two isQuasinilpotent_zero
  have hQ_inv : IsGDrazinInvertible Q := by
    have hv_qnil : IsQuasinilpotent v := by
      dsimp [v]; rw [← hbp_comm.eq]; exact hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent
    dsimp [Q]
    exact isGDrazinInvertible_lowerTriangular_of_bottomRight_qnil
      ⟨0, hv_qnil.isGDrazinInverseOf_zero⟩ hv_qnil
  have hPQ : P * Q = mat2 (u ^ 2 * v + u * (v * u)) (u * v) 0 0 := by
    dsimp [P, Q]; rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hPQ2 : P * Q ^ 2 = 0 := by
    have h1' : u ^ 2 * v ^ 2 = 0 := by
      rw [_root_.sq (u : A), mul_assoc u u (v ^ 2), huv2, mul_zero]
    have h2' : u * (v * u) * v = 0 := by
      calc u * (v * u) * v = (u * v * u) * v := by simp only [mul_assoc]
        _ = 0 := by rw [huvu, zero_mul]
    rw [_root_.sq, ← mul_assoc, hPQ]; dsimp [Q]; rw [mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_
    · calc (u ^ 2 * v + u * (v * u)) * v + u * v * (v * u)
          = u ^ 2 * v ^ 2 + u * (v * u) * v + (u * v ^ 2) * u := by
              rw [_root_.sq (v : A)]; noncomm_ring
        _ = 0 := by rw [h1', h2', huv2, zero_mul, add_zero, add_zero]
    · simp only [mul_zero, zero_add]; rw [mul_assoc u v v, ← _root_.sq, huv2]
    · simp
    · simp
  have hPQP : P * Q * P = 0 := by
    rw [hPQ]; dsimp [P]; rw [mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero]
    · have h1' : u ^ 2 * v * u ^ 2 = 0 := by
        rw [_root_.sq (u : A)]
        calc u * u * v * (u * u) = u * (u * v * u) * u := by simp only [mul_assoc]
          _ = 0 := by rw [huvu, mul_zero, zero_mul]
      have h2' : u * (v * u) * u ^ 2 = 0 := by
        calc u * (v * u) * u ^ 2 = (u * v * u) * u ^ 2 := by simp only [mul_assoc]
          _ = 0 := by rw [huvu, zero_mul]
      rw [add_mul, h1', h2', add_zero]
    · have h1' : u ^ 2 * v * u = 0 := by
        rw [_root_.sq (u : A)]; calc u * u * v * u = u * (u * v * u) := by simp only [mul_assoc]
          _ = 0 := by rw [huvu, mul_zero]
      have h2' : u * (v * u) * u = 0 := by
        calc u * (v * u) * u = (u * v * u) * u := by simp only [mul_assoc]
          _ = 0 := by rw [huvu, zero_mul]
      rw [add_mul, h1', h2', add_zero]
  rw [hN2_split]
  exact hP_inv.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero hQ_inv hPQ2 hPQP

/-- **Corollary 2.7** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b \in \mathcal{A}^d$. If $a b^2 = 0$ and $a b a = 0$, then
$\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem corollary_2_7 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab2 : a * b ^ 2 = 0) (haba : a * b * a = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  have hbd := hb.isGDrazinInverseOf_gDrazinInverse
  have habp : a * gDrazinSpectralIdempotent b = a := by
    rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one]
    have h0 : a * (b * gDrazinInverse b) = 0 := by
      calc a * (b * gDrazinInverse b) = a * (b * (gDrazinInverse b * b * gDrazinInverse b)) := by
            rw [hbd.2.1]
        _ = (a * b ^ 2) * gDrazinInverse b ^ 2 := by
            rw [← hbd.1.eq, _root_.sq, _root_.sq]; simp only [mul_assoc]
        _ = 0 := by rw [hab2, zero_mul]
    rw [h0, sub_zero]
  have hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a) := by
    rw [isGDrazinInvertible_mul_comm, habp]; exact ha
  exact theorem_2_6 ha hb hbpa (by rw [hab2, mul_zero]) (by rw [haba, mul_zero])

/-- **Corollary 2.8** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$. If $b^{\pi} a b = 0$, then
$\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem corollary_2_8 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (hbpab : gDrazinSpectralIdempotent b * a * b = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  have h1 : gDrazinSpectralIdempotent b * (a * b ^ 2) = 0 := by
    rw [_root_.sq, ← mul_assoc, ← mul_assoc, hbpab, zero_mul]
  have h2 : gDrazinSpectralIdempotent b * (a * b * a) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hbpab, zero_mul]
  exact theorem_2_6 ha hb hbpa h1 h2

end Section2Quadratic

end Papers.arxiv_2203_07568
