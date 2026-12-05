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

public import Papers.arxiv_2203_07568.AntiTriangularQuadratic

/-!
# Additive Properties of Generalized Drazin Inverses in a Banach Algebra

Formalization of Section 3 (`Theorem 3.1`, `Corollary 3.2`, `Theorem 3.3`, `Corollary 3.4`, and
`Corollary 3.5`) of Huanyin Chen and Marjan Sheibani, *"The g-Drazin invertibility in a Banach
algebra"* (`arXiv:2203.07568`).

## Main declarations

* `Papers.arxiv_2203_07568.theorem_3_1`: additive g-Drazin invertibility of $a + b$ under
  $a b^2 = 0$, $(a b)^{\pi} a (a b)^d = 0$, $(a b)^{\pi} (a b a) = 0$, and
  $(a b)^{\pi} a \in \mathcal{A}^d$.
* `Papers.arxiv_2203_07568.corollary_3_2`: dual additive criterion via the opposite algebra.
* `Papers.arxiv_2203_07568.theorem_3_3`: generalized additive criterion under $a b^2 = 0$,
  $(a b)^{\pi} (a^2 b a) = 0$, and $(a b)^{\pi} a \in \mathcal{A}^d$.
* `Papers.arxiv_2203_07568.corollary_3_4` and `corollary_3_5`: dual and unprojected corollaries.
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter MulOpposite Topology

section Section3

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
private lemma norm_entry_zero_zero_le (M : Matrix (Fin 2) (Fin 2) A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖M 0 0‖ ≤ ‖M‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  change ‖M 0 0‖ ≤ @Norm.norm _ Matrix.linftyOpNormedRing.toNorm M
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M 0 0‖₊ ≤ ∑ j : Fin 2, ‖M 0 j‖₊ := by
    rw [Fin.sum_univ_two]
    exact le_self_add
  have h2 : (∑ j : Fin 2, ‖M 0 j‖₊) ≤
      Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊ :=
    Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (0 : Fin 2))
  exact_mod_cast h1.trans h2

omit [CompleteSpace A] in
/-- If the top-left corner embedding $\begin{pmatrix} z & 0 \\ 0 & 0 \end{pmatrix}$ is g-Drazin
invertible in $M_2(\mathcal{A})$, then $z$ is g-Drazin invertible in $\mathcal{A}$. -/
private lemma isGDrazinInvertible_of_topLeft {z : A}
    (hz : let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
      IsGDrazinInvertible (mat2 z 0 0 0)) :
    IsGDrazinInvertible z := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  rcases hz with ⟨W, hcomm, hWMW, hqn⟩
  let Z := mat2 z 0 0 0
  let w := W 0 0
  have hZW00 : (Z * W) 0 0 = z * w := by
    simp [Z, w, Matrix.mul_apply, Fin.sum_univ_two]
  have hWZ00 : (W * Z) 0 0 = w * z := by
    simp [Z, w, Matrix.mul_apply, Fin.sum_univ_two]
  have hWZ01 : (W * Z) 0 1 = 0 := by
    simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, ← hZW00, ← hWZ00, hcomm.eq]
  · calc w * z * w = (W * Z) 0 0 * W 0 0 + (W * Z) 0 1 * W 1 0 := by
          rw [hWZ00, hWZ01, zero_mul, add_zero]
      _ = (W * Z * W) 0 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
      _ = w := congrFun (congrFun hWMW 0) 0
  · let D := Z - Z ^ 2 * W
    have hD00 : D 0 0 = z - z ^ 2 * w := by
      dsimp [D]
      rw [_root_.sq]
      simp [Z, w, Matrix.mul_apply, Fin.sum_univ_two, _root_.sq]
    have hD10 : D 1 0 = 0 := by
      dsimp [D]
      rw [_root_.sq]
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    have hpow : ∀ n : ℕ, (D ^ n) 0 0 = (D 0 0) ^ n ∧ (D ^ n) 1 0 = 0 := by
      intro n
      induction n with
      | zero =>
        simp
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ]
          simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, hD10, ← pow_succ]
        · rw [pow_succ]
          simp [Matrix.mul_apply, Fin.sum_univ_two, ih.2, hD10]
    refine hqn.of_eventually_norm_pow_le (C := 1) ?_
    refine Eventually.of_forall fun n ↦ ?_
    rw [one_mul, ← hD00, ← (hpow n).1]
    exact norm_entry_zero_zero_le (D ^ n)

/-- Embedding of a g-Drazin invertible element into the bottom-right corner of a $2 \times 2$
matrix preserves g-Drazin invertibility. -/
private lemma isGDrazinInvertible_bottomRight {z : A} (hz : IsGDrazinInvertible z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (mat2 0 0 0 z) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let J := mat2 (0 : A) 1 1 0
  have hJJ : J * J = 1 := by
    dsimp [J]; rw [mat2_mul, mat2_one]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hconj : J * (mat2 z 0 0 0 * J) = mat2 0 0 0 z := by
    dsimp [J]; rw [mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hright : mat2 z 0 0 0 * J * J = mat2 z 0 0 0 := by
    rw [mul_assoc, hJJ, mul_one]
  rw [← hconj, isGDrazinInvertible_mul_comm, hright]
  exact isGDrazinInvertible_topLeft hz

/-- Reduction of $a + b \in \mathcal{A}^d$ to the g-Drazin invertibility of the anti-triangular
matrix $\begin{pmatrix} a & 1 \\ a b & 0 \end{pmatrix}$ when $b \in \mathcal{A}^d$ and
$a b^2 = 0$, following Cline's formula and the orthogonal splitting $M = K + L$. -/
private lemma isGDrazinInvertible_add_of_antiTriangular {a b : A}
    (hb : IsGDrazinInvertible b) (hab2 : a * b ^ 2 = 0)
    (hH : let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
      IsGDrazinInvertible (antiTriangularMatrix a (a * b))) :
    IsGDrazinInvertible (a + b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let H := antiTriangularMatrix a (a * b)
  let K := mat2 a (a * b) 1 0
  let L := mat2 (0 : A) 0 0 b
  let M := mat2 a (a * b) 1 b
  let U := mat2 (1 : A) 0 0 (a * b)
  let V := mat2 a 1 1 0
  have hUV : U * V = H := by
    change mat2 (1 : A) 0 0 (a * b) * mat2 a 1 1 0 = mat2 a 1 (a * b) 0
    rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hVU : V * U = K := by
    dsimp [U, V, K]
    rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hK : IsGDrazinInvertible K := by
    rw [← hVU, ← isGDrazinInvertible_mul_comm, hUV]
    exact hH
  have hL : IsGDrazinInvertible L := isGDrazinInvertible_bottomRight hb
  have hKL : K * L = 0 := by
    dsimp [K, L]
    rw [mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [mul_assoc, ← _root_.sq, hab2]
  have hM_eq : K + L = M := by
    dsimp [K, L, M]; rw [mat2_add]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hM : IsGDrazinInvertible M := by
    rw [← hM_eq]
    exact hK.add_of_mul_eq_zero hL hKL
  let X := mat2 (1 : A) b 0 0
  let Y := mat2 a 0 1 0
  have hXY : X * Y = mat2 (a + b) 0 0 0 := by
    dsimp [X, Y]; rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hYX : Y * X = M := by
    dsimp [X, Y, M]; rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  refine isGDrazinInvertible_of_topLeft ?_
  rw [← hXY, isGDrazinInvertible_mul_comm, hYX]
  exact hM

/-- Additive g-Drazin invertibility criterion in a Banach algebra (Chen--Sheibani,
`arXiv:2203.07568`, Section 3): if $a, b, a b, (a b)^{\pi} a \in \mathcal{A}^d$ satisfy
$a b^2 = 0$, $(a b)^{\pi} a (a b)^d = 0$, and $(a b)^{\pi} (a b a) = 0$, then
$a + b \in \mathcal{A}^d$. The hypothesis $(a b)^{\pi} a \in \mathcal{A}^d$ is required when
applying the quadratic anti-triangular criterion to
$\begin{pmatrix} (a b)^{\pi} a & 1 \\ (a b)^{\pi} a b & 0 \end{pmatrix}$. -/
theorem theorem_3_1 {a b : A}
    (_ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : IsGDrazinInvertible (a * b))
    (habpa : IsGDrazinInvertible (gDrazinSpectralIdempotent (a * b) * a))
    (hab2 : a * b ^ 2 = 0)
    (habpabd : gDrazinSpectralIdempotent (a * b) * a * gDrazinInverse (a * b) = 0)
    (habpaba : gDrazinSpectralIdempotent (a * b) * (a * b * a) = 0) :
    IsGDrazinInvertible (a + b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let p := gDrazinSpectralIdempotent (a * b)
  let u := p * a
  let v := p * (a * b)
  have hp_idem : IsIdempotentElem p := isIdempotentElem_gDrazinSpectralIdempotent (a * b)
  have hp_comm : Commute (a * b) p := commute_gDrazinSpectralIdempotent (a * b)
  have hv_qnil : IsQuasinilpotent v := by
    dsimp [v, p]
    rw [← hp_comm.eq]
    exact hab.isQuasinilpotent_mul_gDrazinSpectralIdempotent
  have hv : IsGDrazinInvertible v := ⟨0, hv_qnil.isGDrazinInverseOf_zero⟩
  have huv2 : u * v ^ 2 = 0 := by
    dsimp [u, v]
    rw [_root_.sq]
    calc p * a * (p * (a * b) * (p * (a * b)))
        = p * a * ((a * b) * p * ((a * b) * p)) := by rw [← hp_comm.eq]
      _ = p * a * ((a * b) * (p * (a * b)) * p) := by simp only [mul_assoc]
      _ = p * a * ((a * b) * ((a * b) * p) * p) := by rw [← hp_comm.eq]
      _ = p * a * ((a * b) * ((a * b) * (p * p))) := by simp only [mul_assoc]
      _ = p * a * ((a * b) * ((a * b) * p)) := by rw [hp_idem.eq]
      _ = p * a * ((a * b) * (p * (a * b))) := by rw [hp_comm.eq]
      _ = p * a * ((p * (a * b)) * (a * b)) := by
          rw [← mul_assoc (a * b) p (a * b), hp_comm.eq]
      _ = p * a * (p * (a * b * a)) * b := by simp only [mul_assoc]
      _ = 0 := by rw [habpaba, mul_zero, zero_mul]
  have huvu : u * v * u = 0 := by
    dsimp [u, v]
    calc p * a * (p * (a * b)) * (p * a)
        = p * a * ((a * b) * p) * (p * a) := by rw [← hp_comm.eq]
      _ = p * a * (a * b) * (p * p) * a := by simp only [mul_assoc]
      _ = p * a * ((a * b) * p) * a := by rw [hp_idem.eq]; simp only [mul_assoc]
      _ = p * a * (p * (a * b)) * a := by rw [hp_comm.eq]
      _ = p * a * (p * (a * b * a)) := by simp only [mul_assoc]
      _ = 0 := by rw [habpaba, mul_zero]
  have hN : IsGDrazinInvertible (antiTriangularMatrix u v) :=
    corollary_2_7 habpa hv huv2 huvu
  have hH : IsGDrazinInvertible (antiTriangularMatrix a (a * b)) :=
    (isGDrazinInvertible_antiTriangular_iff_spectral hab habpabd).1.mpr hN
  exact isGDrazinInvertible_add_of_antiTriangular hb hab2 hH

/-- Dual additive g-Drazin invertibility criterion obtained by applying the primary additive
criterion in the opposite Banach algebra $\mathcal{A}^{\mathrm{op}}$. -/
theorem corollary_3_2 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : IsGDrazinInvertible (a * b))
    (habpb : IsGDrazinInvertible (b * gDrazinSpectralIdempotent (a * b)))
    (ha2b : a ^ 2 * b = 0)
    (habdbabp : gDrazinInverse (a * b) * b * gDrazinSpectralIdempotent (a * b) = 0)
    (hbababp : b * a * b * gDrazinSpectralIdempotent (a * b) = 0) :
    IsGDrazinInvertible (a + b) := by
  have ha' : IsGDrazinInvertible (op b) := MulOpposite.isGDrazinInvertible_op_iff.mpr hb
  have hb' : IsGDrazinInvertible (op a) := MulOpposite.isGDrazinInvertible_op_iff.mpr ha
  have hab' : IsGDrazinInvertible (op b * op a) := by
    rw [← op_mul]
    exact MulOpposite.isGDrazinInvertible_op_iff.mpr hab
  have habpa' : IsGDrazinInvertible (gDrazinSpectralIdempotent (op b * op a) * op b) := by
    rw [← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_mul]
    exact MulOpposite.isGDrazinInvertible_op_iff.mpr habpb
  have hab2' : op b * op a ^ 2 = 0 := by
    rw [← op_pow, ← op_mul, ha2b, op_zero]
  have habpabd' :
      gDrazinSpectralIdempotent (op b * op a) * op b * gDrazinInverse (op b * op a) = 0 := by
    rw [← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, MulOpposite.gDrazinInverse_op,
      ← op_mul, ← op_mul]
    simp only [mul_assoc] at habdbabp ⊢
    rw [habdbabp, op_zero]
  have habpaba' :
      gDrazinSpectralIdempotent (op b * op a) * (op b * op a * op b) = 0 := by
    rw [← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_mul, ← op_mul]
    simp only [mul_assoc] at hbababp ⊢
    rw [hbababp, op_zero]
  have hop : IsGDrazinInvertible (op b + op a) :=
    theorem_3_1 ha' hb' hab' habpa' hab2' habpabd' habpaba'
  rw [← op_add, add_comm] at hop
  exact MulOpposite.isGDrazinInvertible_op_iff.mp hop

/-- Generalized additive g-Drazin invertibility criterion in a Banach algebra (Chen--Sheibani,
`arXiv:2203.07568`, Section 3): if $a, b, a b, (a b)^{\pi} a \in \mathcal{A}^d$ satisfy
$a b^2 = 0$ and $(a b)^{\pi} (a^2 b a) = 0$, then $a + b \in \mathcal{A}^d$. -/
theorem theorem_3_3 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : IsGDrazinInvertible (a * b))
    (habpa : IsGDrazinInvertible (gDrazinSpectralIdempotent (a * b) * a))
    (hab2 : a * b ^ 2 = 0)
    (habpa2ba : gDrazinSpectralIdempotent (a * b) * (a ^ 2 * b * a) = 0) :
    IsGDrazinInvertible (a + b) := by
  have h1 : gDrazinSpectralIdempotent (a * b) * (a * (a * b) ^ 2) = 0 := by
    have heq : a * (a * b) ^ 2 = (a ^ 2 * b * a) * b := by
      rw [_root_.sq (a * b), _root_.sq a]
      simp only [mul_assoc]
    rw [heq, ← mul_assoc, habpa2ba, zero_mul]
  have h2 : gDrazinSpectralIdempotent (a * b) * (a * (a * b) * a) = 0 := by
    have heq : a * (a * b) * a = a ^ 2 * b * a := by
      rw [_root_.sq a]
      simp only [mul_assoc]
    rw [heq, habpa2ba]
  have hH : let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
      IsGDrazinInvertible (antiTriangularMatrix a (a * b)) :=
    theorem_2_6 ha hab habpa h1 h2
  exact isGDrazinInvertible_add_of_antiTriangular hb hab2 hH

/-- Dual generalized additive g-Drazin invertibility criterion obtained via the opposite Banach
algebra $\mathcal{A}^{\mathrm{op}}$. -/
theorem corollary_3_4 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : IsGDrazinInvertible (a * b))
    (habpb : IsGDrazinInvertible (b * gDrazinSpectralIdempotent (a * b)))
    (ha2b : a ^ 2 * b = 0)
    (hbab2abp : b * a * b ^ 2 * gDrazinSpectralIdempotent (a * b) = 0) :
    IsGDrazinInvertible (a + b) := by
  have ha' : IsGDrazinInvertible (op b) := MulOpposite.isGDrazinInvertible_op_iff.mpr hb
  have hb' : IsGDrazinInvertible (op a) := MulOpposite.isGDrazinInvertible_op_iff.mpr ha
  have hab' : IsGDrazinInvertible (op b * op a) := by
    rw [← op_mul]
    exact MulOpposite.isGDrazinInvertible_op_iff.mpr hab
  have habpa' : IsGDrazinInvertible (gDrazinSpectralIdempotent (op b * op a) * op b) := by
    rw [← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_mul]
    exact MulOpposite.isGDrazinInvertible_op_iff.mpr habpb
  have hab2' : op b * op a ^ 2 = 0 := by
    rw [← op_pow, ← op_mul, ha2b, op_zero]
  have habpa2ba' :
      gDrazinSpectralIdempotent (op b * op a) * (op b ^ 2 * op a * op b) = 0 := by
    rw [← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_pow, ← op_mul, ← op_mul,
      ← op_mul]
    simp only [mul_assoc] at hbab2abp ⊢
    rw [hbab2abp, op_zero]
  have hop : IsGDrazinInvertible (op b + op a) :=
    theorem_3_3 ha' hb' hab' habpa' hab2' habpa2ba'
  rw [← op_add, add_comm] at hop
  exact MulOpposite.isGDrazinInvertible_op_iff.mp hop

/-- Immediate specialization of the generalized additive criterion when $a^2 b a = 0$ without
left multiplication by $(a b)^{\pi}$ or assuming $(a b)^{\pi} a \in \mathcal{A}^d$. -/
theorem corollary_3_5 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : IsGDrazinInvertible (a * b))
    (hab2 : a * b ^ 2 = 0)
    (ha2ba : a ^ 2 * b * a = 0) :
    IsGDrazinInvertible (a + b) := by
  have h1 : a * (a * b) ^ 2 = 0 := by
    have heq : a * (a * b) ^ 2 = (a ^ 2 * b * a) * b := by
      rw [_root_.sq (a * b), _root_.sq a]
      simp only [mul_assoc]
    rw [heq, ha2ba, zero_mul]
  have h2 : a * (a * b) * a = 0 := by
    have heq : a * (a * b) * a = a ^ 2 * b * a := by
      rw [_root_.sq a]
      simp only [mul_assoc]
    rw [heq, ha2ba]
  have hH : let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
      IsGDrazinInvertible (antiTriangularMatrix a (a * b)) :=
    corollary_2_7 ha hab h1 h2
  exact isGDrazinInvertible_add_of_antiTriangular hb hab2 hH

end Section3

end Papers.arxiv_2203_07568
