module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06574.MomentSolution
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Analysis.SpecialFunctions.MeijerG.BarnesMellin
public import PaperLib.Analysis.SpecialFunctions.MeijerG.RightContour

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

/-!
# Ordinary Generating Function and Stieltjes--Meijer G Integral Relation

Section 4 (together with the Mellin--Barnes identities of Section 2) of Penson, Górska, Horzela,
and Duchamp (`arXiv:2209.06574`, *Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15):

1. **Ordinary generating function $G(M, z)$ as a ${}_4 F_3$ hypergeometric series**
   (Eqs. `\label{30/06-1}`):
   - `tutteOGF` $G(M, z) = \sum_{n=0}^\infty A(M, n) z^n$ and real specialization `tutteOGFReal`.
   - `brownTutte_mul_pow_eq_generalizedCoeff`: termwise Pochhammer factorization
     $$A(M, n) z^n = \frac{2(2M + 1)!}{(M + 2)! M!} \,
       \mathrm{generalizedCoeff}\big(\Delta(4, 2M + 2),\ \Delta(3, 2M + 4),\ R z,\ n\big).$$
   - `summable_brownTutte_mul_pow` and `tutteOGF_eq_hypergeometric`: convergence and exact
     ${}_4 F_3$ evaluation on the open disk $\|z\| < 1 / R$.
2. **Stieltjes Cauchy-kernel integral representations** (Eqs. `\label{30/06-2}`):
   - `tutteOGF_eq_integral_div_one_sub`:
     $G(M, z) = \int_0^R \frac{W_M(x)}{1 - z x}\,dx$ for $\|z\| < 1 / R$.
   - `inv_mul_tutteOGF_inv_eq_integral_div_sub` and `inv_mul_tutteOGFReal_inv_eq_integral_div_sub`:
     $\frac{1}{z} G(M, \frac{1}{z}) = \int_0^R \frac{W_M(x)}{z - x}\,dx$ for $\|z\| > R$
     (and $z > R$).
3. **Exact Barnes--Mellin contour representations, Meijer G transformations, and
   Stieltjes--Hilbert Meijer G integral relations** (Eqs. `\label{15/06-12}`--`\label{15/06-13b}`,
   `\label{1/07-1}`--`\label{2/07-6}`):
   - `meijerGKernel_inv_eq`, `meijerGKernel_shift_eq`, `meijerGKernel_hypergeometric_residue`:
     parameter inversion, shift, and Mellin--Barnes residue bridge between ${}_p F_q$ and
     $G^{1, p}_{p, q+1}$.
   - `generalized_eq_meijerG_one_p`: exact Barnes--Mellin contour-integral representation of
     ${}_p F_q(a; b; z)$ as $G^{1, p}_{p, q+1}(-z \mid 1 - a; 0, 1 - b)$
     (Eq. `\label{15/06-12}`).
   - `tutteOGF_eq_meijerG_one_four`: exact $G^{1, 4}_{4, 4}$ contour-integral representation
     $G(M, z) = r_G(M) G^{1, 4}_{4, 4}(-R z \mid \Delta(4, -2M - 1); 0, \Delta(3, -2M - 3))$ for
     all nonzero $z$ with $\|z\| < R^{-1}$ (Eqs. `\label{1/07-1}` and `\label{1/07-2}`).
   - `ogf_meijerG_one_four_to_four_one`: Meijer G transformation chain (Eqs. `\label{2/07-1}`--
     `\label{2/07-5}`) converting $z^{-1} r_G(M) G^{1, 4}_{4, 4}(-R z^{-1} \mid \dots)$ via
     `meijerG_inv_eq` and `cpow_mul_meijerG_eq` into
     $-\frac{r_G(M)}{R} G^{4, 1}_{4, 4}(-z / R \mid 0, \Delta(3, 2M+1); \Delta(4, 2M-2))$.
   - `meijerGKernel_ogf_four_one_eq_reflection_mul_four_zero`: exact parameter-reshuffling identity
     linking $G^{4, 1}_{4, 4}$ (`tutteUpperParam M`, `tutteLowerParam M`) to $G^{4, 0}_{4, 4}$
     (`tutteUpperParam M`, `tutteLowerParam M`) via $\Gamma(1 - s) \Gamma(s)$.
   - `ogf_meijerG_residue_eq_brownTutte` and `inv_mul_tutteOGF_inv_eq_meijerG_four_one`: exact
     right-contour residue evaluation proving $\frac{1}{z} G(M, \frac{1}{z}) =
     -\frac{r_G(M)}{R} G^{4, 1}_{4, 4}(-z / R \mid 0, \Delta(3, 2M+1); \Delta(4, 2M-2))$ for all
     $\|z\| > R$ including the real ray $z > R$ (Eq. `\label{2/07-5}`).
   - `stieltjes_meijerG_integral_relation`, `stieltjes_meijerG_integral_relation_eq_sub`, and
     `stieltjes_meijerG_bare_relation`: exact Stieltjes--Hilbert Meijer G integral equations for
     all $z > R$, both with the normalizing constants $r_G(M), r_W(M)$ and in bare simplified
     form after cancelling $r_G(M) / r_W(M) = R$ (Eqs. `\label{2/07-6}`, and the bare relation
     on line 372).
   - `inv_mul_generalized_inv_eq_meijerG_p_one`: general reciprocal hypergeometric-to-Meijer G
     transformation $\frac{1}{z} {}_p F_q(a; b; R / z)$ into $G^{p, 1}_{q+1, p}(-z / R)$ for
     $p \le q + 1$ (Eq. `\label{5/07-2}`).

## Main declarations

* `Papers.arxiv_2209_06574.tutteOGF`, `Papers.arxiv_2209_06574.tutteOGFReal`,
  `Papers.arxiv_2209_06574.ogfUpperParam`, `Papers.arxiv_2209_06574.ogfLowerParam`.
* `Papers.arxiv_2209_06574.brownTutte_mul_pow_eq_generalizedCoeff`,
  `Papers.arxiv_2209_06574.summable_brownTutte_mul_pow`,
  `Papers.arxiv_2209_06574.tutteOGF_eq_hypergeometric`.
* `Papers.arxiv_2209_06574.tutteOGF_eq_integral_div_one_sub`,
  `Papers.arxiv_2209_06574.inv_mul_tutteOGF_inv_eq_integral_div_sub`,
  `Papers.arxiv_2209_06574.inv_mul_tutteOGFReal_inv_eq_integral_div_sub`.
* `Papers.arxiv_2209_06574.meijerGKernel_inv_eq`,
  `Papers.arxiv_2209_06574.meijerGKernel_shift_eq`,
  `Papers.arxiv_2209_06574.meijerGKernel_hypergeometric_residue`,
  `Papers.arxiv_2209_06574.generalized_eq_meijerG_one_p`,
  `Papers.arxiv_2209_06574.tutteOGF_eq_meijerG_one_four`,
  `Papers.arxiv_2209_06574.ogf_meijerG_one_four_to_four_one`,
  `Papers.arxiv_2209_06574.meijerGKernel_ogf_four_one_eq_reflection_mul_four_zero`,
  `Papers.arxiv_2209_06574.ogf_meijerG_residue_eq_brownTutte`,
  `Papers.arxiv_2209_06574.inv_mul_tutteOGF_inv_eq_meijerG_four_one`,
  `Papers.arxiv_2209_06574.stieltjes_meijerG_integral_relation`,
  `Papers.arxiv_2209_06574.stieltjes_meijerG_integral_relation_eq_sub`,
  `Papers.arxiv_2209_06574.stieltjes_meijerG_bare_relation`,
  `Papers.arxiv_2209_06574.inv_mul_generalized_inv_eq_meijerG_p_one`.

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Eqs. `\label{30/06-1}`, `\label{30/06-4a}`:
    `tutteOGF`, `brownTutte_mul_pow_eq_generalizedCoeff`, `summable_brownTutte_mul_pow`,
    `tutteOGF_eq_hypergeometric`.
  - Eqs. `\label{30/06-2}`, `\label{30/06-3}`:
    `tutteOGF_eq_integral_div_one_sub`, `inv_mul_tutteOGF_inv_eq_integral_div_sub`,
    `inv_mul_tutteOGFReal_inv_eq_integral_div_sub`.
  - Eqs. `\label{15/06-12}`--`\label{15/06-13b}`:
    `meijerGKernel_inv_eq`, `meijerGKernel_shift_eq`, `meijerGKernel_hypergeometric_residue`,
    `generalized_eq_meijerG_one_p`.
  - Eqs. `\label{1/07-1}`--`\label{2/07-5}`:
    `tutteOGF_eq_meijerG_one_four`, `ogf_meijerG_one_four_to_four_one`,
    `ogf_meijerG_residue_eq_brownTutte`, `inv_mul_tutteOGF_inv_eq_meijerG_four_one`.
  - Eqs. `\label{2/07-6}`,
    `\label{5/07-11}`:
    `meijerGKernel_ogf_four_one_eq_reflection_mul_four_zero`,
    `stieltjes_meijerG_integral_relation`, `stieltjes_meijerG_integral_relation_eq_sub`,
    `stieltjes_meijerG_bare_relation`.
  - Eq. `\label{5/07-2}`: `inv_mul_generalized_inv_eq_meijerG_p_one`.

## Formalization Notes

* Eq. `\label{30/06-4a}` in `Tutte-arXiv-cor.tex` writes $z < R$ for the convergence domain of
  $G(M, z)$ instead of $|z| < 1 / R$ (correctly stated on lines 301 and 309).
  `summable_brownTutte_mul_pow` and `tutteOGF_eq_hypergeometric` state the exact disk
  $\|z\| < R^{-1} = 3^3 / 4^4$.
-/

@[expose] public section

namespace Papers.arxiv_2209_06574

open Complex Filter Finset MeasureTheory Real Set
open scoped Topology Nat

/-! ### 1. Ordinary Generating Function $G(M, z)$ and ${}_4 F_3$ Closed Form -/

/-- Ordinary generating function of the Brown--Tutte numbers (Eq. `\label{30/06-1}`):
$$G(M, z) = \sum_{n=0}^\infty A(M, n) z^n.$$ -/
noncomputable def tutteOGF (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (brownTutte M n : ℂ) * z ^ n

/-- Real-valued ordinary generating function $G(M, z)$ for $z \in \mathbb{R}$. -/
noncomputable def tutteOGFReal (M : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (brownTutte M n : ℝ) * z ^ n

/-- Upper parameter tuple $\Delta(4, 2M + 2)$ of the ${}_4 F_3$ generating function
(Eq. `\label{30/06-4}`). -/
noncomputable def ogfUpperParam (M : ℕ) : Fin 4 → ℂ :=
  deltaTuple 4 (2 * (M : ℂ) + 2)

/-- Lower parameter tuple $\Delta(3, 2M + 4)$ of the ${}_4 F_3$ generating function
(Eq. `\label{30/06-4}`). -/
noncomputable def ogfLowerParam (M : ℕ) : Fin 3 → ℂ :=
  deltaTuple 3 (2 * (M : ℂ) + 4)

private lemma real_ascPochhammer_eq_Gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  induction n with
  | zero => simp [div_self hGa]
  | succ n ih =>
    have han : 0 < a + (n : ℝ) := by positivity
    rw [ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one han.ne', div_mul_eq_mul_div, mul_comm (a + (n : ℝ))]

private lemma prod_four_ascPochhammer_tutte (M n : ℕ) :
    (∏ j : Fin 4, (ascPochhammer ℝ n).eval (((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4)) *
      ((4 : ℝ) ^ 4) ^ n =
    ((4 * n + 2 * M + 1).factorial : ℝ) / ((2 * M + 1).factorial : ℝ) := by
  have hGamma_prod : ∀ k : ℕ,
      (∏ j : Fin 4, Real.Gamma ((((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4) + (k : ℝ))) =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * (k : ℝ) + 2 * (M : ℝ) + 2))) *
        (((4 * k + 2 * M + 1).factorial : ℝ)) := by
    intro k
    let x : ℝ := (k : ℝ) + (2 * (M : ℝ) + 2) / 4
    have hmul := real_Gamma_four_mul x
    have h4x : 4 * x = (((4 * k + 2 * M + 1) + 1 : ℕ) : ℝ) := by
      dsimp [x]; push_cast; ring
    have hshift : ∀ j : Fin 4,
        x + (j.val : ℝ) / 4 = (((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4) + (k : ℝ) := by
      intro j; dsimp [x]; ring
    simp_rw [← hshift]
    have hprod_fin :
        (∏ j : Fin 4, Real.Gamma (x + (j.val : ℝ) / 4)) =
        Real.Gamma x * Real.Gamma (x + 1 / 4) *
          Real.Gamma (x + 1 / 2) * Real.Gamma (x + 3 / 4) := by
      rw [Fin.prod_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_div, add_zero]
      have h24 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
      have h34 : ((3 : Fin 4).val : ℝ) / 4 = 3 / 4 := by norm_num
      rw [h24, h34]
    rw [hprod_fin]
    have h2pi_ne : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h4_ne : (4 : ℝ) ^ (4 * x - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsolve :
        Real.Gamma x * Real.Gamma (x + 1 / 4) * Real.Gamma (x + 1 / 2) * Real.Gamma (x + 3 / 4) =
        ((2 * Real.pi) ^ (-(3 : ℝ) / 2))⁻¹ * ((4 : ℝ) ^ (4 * x - 1 / 2))⁻¹ *
          Real.Gamma (4 * x) := by
      rw [hmul]
      field_simp [h2pi_ne, h4_ne]
    rw [hsolve, h4x, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by norm_num)]
    congr 1
    have hexp1 : -(-(3 : ℝ) / 2) = (3 : ℝ) / 2 := by ring
    have hexp2 : -(((4 * k + 2 * M + 1 : ℕ) : ℝ) + 1 - 1 / 2) =
        (1 : ℝ) / 2 - (4 * (k : ℝ) + 2 * (M : ℝ) + 2) := by push_cast; ring
    rw [hexp1, hexp2]
  have hpoch :
      (∏ j : Fin 4, (ascPochhammer ℝ n).eval (((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4)) =
      (∏ j : Fin 4, Real.Gamma ((((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4) + (n : ℝ))) /
      (∏ j : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_pos : 0 < ((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4 := by positivity
    exact real_ascPochhammer_eq_Gamma_div hj_pos n
  have h0_eq :
      (∏ j : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4)) =
      (∏ j : Fin 4, Real.Gamma ((((2 * (M : ℝ) + 2) + (j.val : ℝ)) / 4) + ((0 : ℕ) : ℝ))) := by
    simp
  rw [hpoch, h0_eq, hGamma_prod n, hGamma_prod 0]
  have h2pi_ne : (2 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h4_0_ne : (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hfac0_ne : (((4 * 0 + 2 * M + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4n_eq : ((4 : ℝ) ^ 4) ^ n = (4 : ℝ) ^ (4 * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
  rw [h4n_eq]
  have h4_comb :
      (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * (n : ℝ) + 2 * (M : ℝ) + 2)) * (4 : ℝ) ^ (4 * (n : ℝ)) =
      (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 2)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; simp; ring
  have h4_4_ne : (4 : ℝ) ^ (4 * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  calc (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * (n : ℝ) + 2 * (M : ℝ) + 2))) *
          (((4 * n + 2 * M + 1).factorial : ℝ))) /
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 2))) *
          (((4 * 0 + 2 * M + 1).factorial : ℝ))) *
        (4 : ℝ) ^ (4 * (n : ℝ))
      = (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          ((4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * (n : ℝ) + 2 * (M : ℝ) + 2)) * (4 : ℝ) ^ (4 * (n : ℝ)))) *
          (((4 * n + 2 * M + 1).factorial : ℝ))) /
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (4 : ℝ) ^ ((1 : ℝ) / 2 - (4 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 2))) *
          (((2 * M + 1).factorial : ℝ))) := by
        simp only [Nat.mul_zero, zero_add]
        ring
    _ = ((4 * n + 2 * M + 1).factorial : ℝ) / ((2 * M + 1).factorial : ℝ) := by
        rw [h4_comb]
        field_simp [h2pi_ne, h4_0_ne, hfac0_ne]

private lemma prod_three_ascPochhammer_tutte (M n : ℕ) :
    (∏ j : Fin 3, (ascPochhammer ℝ n).eval (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) *
      ((3 : ℝ) ^ 3) ^ n =
    ((3 * n + 2 * M + 3).factorial : ℝ) / ((2 * M + 3).factorial : ℝ) := by
  have hGamma_prod : ∀ k : ℕ,
      (∏ j : Fin 3, Real.Gamma ((((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3) + (k : ℝ))) =
      ((2 * Real.pi) * (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * (k : ℝ) + 2 * (M : ℝ) + 4))) *
        (((3 * k + 2 * M + 3).factorial : ℝ)) := by
    intro k
    let y : ℝ := (k : ℝ) + (2 * (M : ℝ) + 4) / 3
    have hmul := real_Gamma_three_mul y
    have h3y : 3 * y = (((3 * k + 2 * M + 3) + 1 : ℕ) : ℝ) := by
      dsimp [y]; push_cast; ring
    have hshift : ∀ j : Fin 3,
        y + (j.val : ℝ) / 3 = (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3) + (k : ℝ) := by
      intro j; dsimp [y]; ring
    simp_rw [← hshift]
    have hprod_fin :
        (∏ j : Fin 3, Real.Gamma (y + (j.val : ℝ) / 3)) =
        Real.Gamma y * Real.Gamma (y + 1 / 3) * Real.Gamma (y + 2 / 3) := by
      rw [Fin.prod_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_div, add_zero]
    rw [hprod_fin]
    have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have h3_ne : (3 : ℝ) ^ (3 * y - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsolve :
        Real.Gamma y * Real.Gamma (y + 1 / 3) * Real.Gamma (y + 2 / 3) =
        (2 * Real.pi) * ((3 : ℝ) ^ (3 * y - 1 / 2))⁻¹ * Real.Gamma (3 * y) := by
      rw [hmul]
      field_simp [h2pi_ne, h3_ne]
    rw [hsolve, h3y, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
      ← Real.rpow_neg (by norm_num)]
    congr 1; congr 1
    have hexp : -(((3 * k + 2 * M + 3 : ℕ) : ℝ) + 1 - 1 / 2) =
        (1 : ℝ) / 2 - (3 * (k : ℝ) + 2 * (M : ℝ) + 4) := by push_cast; ring
    rw [hexp]
  have hpoch :
      (∏ j : Fin 3, (ascPochhammer ℝ n).eval (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) =
      (∏ j : Fin 3, Real.Gamma ((((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3) + (n : ℝ))) /
      (∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_pos : 0 < ((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3 := by positivity
    exact real_ascPochhammer_eq_Gamma_div hj_pos n
  have h0_eq :
      (∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) =
      (∏ j : Fin 3, Real.Gamma ((((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3) + ((0 : ℕ) : ℝ))) := by
    simp
  rw [hpoch, h0_eq, hGamma_prod n, hGamma_prod 0]
  have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have h3_0_ne : (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 4)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hfac0_ne : (((3 * 0 + 2 * M + 3).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3n_eq : ((3 : ℝ) ^ 3) ^ n = (3 : ℝ) ^ (3 * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
  rw [h3n_eq]
  have h3_comb :
      (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * (n : ℝ) + 2 * (M : ℝ) + 4)) * (3 : ℝ) ^ (3 * (n : ℝ)) =
      (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 4)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; simp; ring
  calc (((2 * Real.pi) *
          (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * (n : ℝ) + 2 * (M : ℝ) + 4))) *
          (((3 * n + 2 * M + 3).factorial : ℝ))) /
        (((2 * Real.pi) *
          (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 4))) *
          (((3 * 0 + 2 * M + 3).factorial : ℝ))) *
        (3 : ℝ) ^ (3 * (n : ℝ))
      = (((2 * Real.pi) *
          ((3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * (n : ℝ) + 2 * (M : ℝ) + 4)) * (3 : ℝ) ^ (3 * (n : ℝ)))) *
          (((3 * n + 2 * M + 3).factorial : ℝ))) /
        (((2 * Real.pi) *
          (3 : ℝ) ^ ((1 : ℝ) / 2 - (3 * ((0 : ℕ) : ℝ) + 2 * (M : ℝ) + 4))) *
          (((2 * M + 3).factorial : ℝ))) := by
        simp only [Nat.mul_zero, zero_add]
        ring
    _ = ((3 * n + 2 * M + 3).factorial : ℝ) / ((2 * M + 3).factorial : ℝ) := by
        rw [h3_comb]
        field_simp [h2pi_ne, h3_0_ne, hfac0_ne]

private lemma ofReal_ascPochhammer_eval (x : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [ascPochhammer_succ_eval, ih, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast]

/-- **Termwise hypergeometric coefficient identity for $A(M, n) z^n$** (Eq. `\label{30/06-4}`):
$$A(M, n) z^n = \frac{2(2M + 1)!}{(M + 2)! M!} \,
  \mathrm{generalizedCoeff}\big(\Delta(4, 2M + 2),\ \Delta(3, 2M + 4),\ R z,\ n\big)$$
for all $M, n \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem brownTutte_mul_pow_eq_generalizedCoeff (M n : ℕ) (z : ℂ) :
    (brownTutte M n : ℂ) * z ^ n =
      ((2 * ((2 * M + 1).factorial : ℝ) /
        (((M + 2).factorial * M.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      Hypergeometric.generalizedCoeff (ogfUpperParam M) (ogfLowerParam M)
        ((tutteRadius : ℝ) * z) n := by
  have hreal_coeff :
      (brownTutte M n : ℝ) =
      (2 * ((2 * M + 1).factorial : ℝ) / (((M + 2).factorial * M.factorial : ℕ) : ℝ)) *
      Hypergeometric.generalizedCoeff
        (deltaTupleReal 4 (2 * (M : ℝ) + 2)) (deltaTupleReal 3 (2 * (M : ℝ) + 4))
        tutteRadius n := by
    rw [brownTutte_def, Hypergeometric.generalizedCoeff_def]
    have h4 := prod_four_ascPochhammer_tutte M n
    have h3 := prod_three_ascPochhammer_tutte M n
    have hnum_split :
        (∏ i : Fin 4, (ascPochhammer ℝ n).eval (deltaTupleReal 4 (2 * (M : ℝ) + 2) i)) *
          tutteRadius ^ n =
        ((∏ i : Fin 4, (ascPochhammer ℝ n).eval (((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4)) *
          ((4 : ℝ) ^ 4) ^ n) / (((3 : ℝ) ^ 3) ^ n) := by
      simp only [deltaTupleReal_apply]
      push_cast
      rw [tutteRadius_eq, show (256 : ℝ) / 27 = (4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 by norm_num,
        div_pow, mul_div_assoc]
    rw [hnum_split, h4]
    have h3pow_ne : (((3 : ℝ) ^ 3) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac21 : ((2 * M + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac23 : ((2 * M + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac3n : ((3 * n + 2 * M + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacM : (((M + 2).factorial * M.factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    have hfac_ratio :
        ((2 * M + 3).factorial : ℝ) =
        ((2 * M + 3 : ℕ) : ℝ) * ((2 * M + 2 : ℕ) : ℝ) * ((2 * M + 1).factorial : ℝ) := by
      have hnat : (2 * M + 3).factorial = (2 * M + 3) * (2 * M + 2) * (2 * M + 1).factorial := by
        rw [show 2 * M + 3 = (2 * M + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * M + 2 = (2 * M + 1) + 1 by omega, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hprod3_val :
        (∏ j : Fin 3, (ascPochhammer ℝ n).eval (deltaTupleReal 3 (2 * (M : ℝ) + 4) j)) =
        (((3 * n + 2 * M + 3).factorial : ℝ) / ((2 * M + 3).factorial : ℝ)) /
          (((3 : ℝ) ^ 3) ^ n) := by
      simp only [deltaTupleReal_apply]
      exact eq_div_of_mul_eq h3pow_ne h3
    rw [hprod3_val, hfac_ratio, tuttePrefactor_def]
    push_cast
    field_simp [h3pow_ne, hfac21, hfac23, hfac3n, hfacn, hfacM]
    rw [hfac_ratio]
    push_cast
    ring
  have hcomplex_coeff :
      ((Hypergeometric.generalizedCoeff
        (deltaTupleReal 4 (2 * (M : ℝ) + 2)) (deltaTupleReal 3 (2 * (M : ℝ) + 4))
        tutteRadius n : ℝ) : ℂ) * z ^ n =
      Hypergeometric.generalizedCoeff (ogfUpperParam M) (ogfLowerParam M)
        ((tutteRadius : ℝ) * z) n := by
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_prod, Complex.ofReal_prod, mul_pow]
    have hup :
        (∏ i : Fin 4, (((ascPochhammer ℝ n).eval (deltaTupleReal 4 (2 * (M : ℝ) + 2) i) : ℝ) : ℂ)) =
        ∏ i : Fin 4, (ascPochhammer ℂ n).eval (ogfUpperParam M i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ofReal_ascPochhammer_eval]
      congr 1; simp [ogfUpperParam, deltaTuple_apply, deltaTupleReal_apply]
    have hlo :
        (∏ j : Fin 3, (((ascPochhammer ℝ n).eval (deltaTupleReal 3 (2 * (M : ℝ) + 4) j) : ℝ) : ℂ)) =
        ∏ j : Fin 3, (ascPochhammer ℂ n).eval (ogfLowerParam M j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ofReal_ascPochhammer_eval]
      congr 1; simp [ogfLowerParam, deltaTuple_apply, deltaTupleReal_apply]
    rw [hup, hlo]
    ring
  calc (brownTutte M n : ℂ) * z ^ n
      = (((brownTutte M n : ℝ) : ℂ)) * z ^ n := by norm_cast
    _ = ((2 * ((2 * M + 1).factorial : ℝ) /
          (((M + 2).factorial * M.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
          (((Hypergeometric.generalizedCoeff
            (deltaTupleReal 4 (2 * (M : ℝ) + 2)) (deltaTupleReal 3 (2 * (M : ℝ) + 4))
            tutteRadius n : ℝ) : ℂ) * z ^ n) := by
        rw [hreal_coeff, Complex.ofReal_mul, mul_assoc]
    _ = ((2 * ((2 * M + 1).factorial : ℝ) /
          (((M + 2).factorial * M.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
        Hypergeometric.generalizedCoeff (ogfUpperParam M) (ogfLowerParam M)
          ((tutteRadius : ℝ) * z) n := by
        rw [hcomplex_coeff]

private lemma nonResonantLower_ogfLowerParam (M : ℕ) :
    Hypergeometric.NonResonantLower (ogfLowerParam M) := by
  intro j m h
  have hpos : (0 : ℝ) < (2 * (M : ℝ) + 4 + (j.val : ℝ)) / 3 + (m : ℝ) := by positivity
  have hre := congrArg Complex.re h
  simp [ogfLowerParam, deltaTuple_apply] at hre
  linarith

/-- **Radius of convergence of the ordinary generating function** (Eqs. `\label{30/06-1}`):
$\sum_{n=0}^\infty A(M, n) z^n$ converges for all $\|z\| < R^{-1} = 3^3 / 4^4$. -/
theorem summable_brownTutte_mul_pow (M : ℕ) {z : ℂ} (hz : ‖z‖ < tutteRadius⁻¹) :
    Summable (fun n : ℕ ↦ (brownTutte M n : ℂ) * z ^ n) := by
  have hRz : ‖(tutteRadius : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg tutteRadius_pos.le,
      ← lt_div_iff₀' tutteRadius_pos, one_div]
    exact hz
  have hsum := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one
    (p := 4) (q := 3) (by omega) (ogfUpperParam M) (nonResonantLower_ogfLowerParam M) hRz
  refine (hsum.mul_left (((2 * ((2 * M + 1).factorial : ℝ) /
    (((M + 2).factorial * M.factorial : ℕ) : ℝ) : ℝ) : ℂ))).congr fun n ↦ ?_
  exact (brownTutte_mul_pow_eq_generalizedCoeff M n z).symm

/-- **Exact ${}_4 F_3$ closed form of the ordinary generating function** (Eqs.
`\label{30/06-4}`): for all $\|z\| < R^{-1}$,
$$G(M, z) = \frac{2(2M + 1)!}{(M + 2)! M!} \,
  {}_4 F_3\left({\Delta(4, 2M + 2) \atop \Delta(3, 2M + 4)}; R z\right).$$ -/
theorem tutteOGF_eq_hypergeometric (M : ℕ) {z : ℂ} (hz : ‖z‖ < tutteRadius⁻¹) :
    tutteOGF M z =
      ((2 * ((2 * M + 1).factorial : ℝ) /
        (((M + 2).factorial * M.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      Hypergeometric.generalized (ogfUpperParam M) (ogfLowerParam M)
        ((tutteRadius : ℝ) * z) := by
  have hRz : ‖(tutteRadius : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg tutteRadius_pos.le,
      ← lt_div_iff₀' tutteRadius_pos, one_div]
    exact hz
  have hsum := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one
    (p := 4) (q := 3) (by omega) (ogfUpperParam M) (nonResonantLower_ogfLowerParam M) hRz
  rw [tutteOGF, Hypergeometric.generalized_def, ← hsum.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  exact brownTutte_mul_pow_eq_generalizedCoeff M n z

/-! ### 2. Stieltjes Cauchy-Kernel Integral Representations
(Eqs. `\label{30/06-2}`--`\label{30/06-3}`) -/

/-- **Stieltjes Cauchy-kernel integral representation of $G(M, z)$** (Eq. `\label{30/06-2}`):
for all $\|z\| < R^{-1}$,
$$G(M, z) = \int_0^R \frac{W_M(x)}{1 - z x}\,dx.$$ -/
theorem tutteOGF_eq_integral_div_one_sub (M : ℕ) {z : ℂ} (hz : ‖z‖ < tutteRadius⁻¹) :
    tutteOGF M z =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, (tutteWeight M x : ℂ) / (1 - z * (x : ℂ)) := by
  have hR_pos : 0 < tutteRadius := tutteRadius_pos
  have hr_lt : tutteRadius * ‖z‖ < 1 := by
    rw [← lt_div_iff₀' hR_pos, one_div]; exact hz
  have hr_nonneg : 0 ≤ tutteRadius * ‖z‖ := mul_nonneg hR_pos.le (norm_nonneg z)
  have hW_int : IntegrableOn (fun x : ℝ ↦ |tutteWeight M x|) (Set.Ioo 0 tutteRadius) :=
    (integrableOn_pow_mul_tutteWeight M 0).norm.congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  let F : ℕ → ℝ → ℂ := fun n x ↦ ((x ^ n * tutteWeight M x : ℝ) : ℂ) * z ^ n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo 0 tutteRadius)) := by
    intro n
    have hint := (integrableOn_pow_mul_tutteWeight M n).ofReal.mul_const (z ^ n)
    exact hint.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 tutteRadius),
      ‖F n x‖ ≤ (tutteRadius * ‖z‖) ^ n * |tutteWeight M x| := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hx.1.le n), norm_pow, mul_pow, mul_assoc,
      mul_comm |tutteWeight M x| (‖z‖ ^ n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le n) (by positivity))
      (by positivity)
  have hF_int_norm :
      (∑' n : ℕ, ∫⁻ x : ℝ in Set.Ioo 0 tutteRadius, ‖F n x‖ₑ) ≠ ⊤ := by
    set C : ℝ := ∫ x : ℝ in Set.Ioo 0 tutteRadius, |tutteWeight M x|
    have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have hterm_le : ∀ n : ℕ,
        (∫⁻ x : ℝ in Set.Ioo 0 tutteRadius, ‖F n x‖ₑ) ≤
        ENNReal.ofReal ((tutteRadius * ‖z‖) ^ n * C) := by
      intro n
      have hdom : IntegrableOn (fun x : ℝ ↦ (tutteRadius * ‖z‖) ^ n * |tutteWeight M x|)
          (Set.Ioo 0 tutteRadius) :=
        hW_int.const_mul _
      have hb_norm : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 tutteRadius),
          ‖‖F n x‖‖ ≤ (tutteRadius * ‖z‖) ^ n * |tutteWeight M x| := by
        filter_upwards [hF_bound n] with x hx
        simpa only [Real.norm_eq_abs, abs_norm] using hx
      have hint_norm : IntegrableOn (fun x : ℝ ↦ ‖F n x‖) (Set.Ioo 0 tutteRadius) :=
        hdom.mono' (hF_meas n).norm hb_norm
      have hen_eq :
          (∫⁻ x : ℝ in Set.Ioo 0 tutteRadius, ‖F n x‖ₑ) =
          ∫⁻ x : ℝ in Set.Ioo 0 tutteRadius, ‖‖F n x‖‖ₑ :=
        lintegral_congr fun x ↦ by simp
      rw [hen_eq, ← ofReal_integral_norm_eq_lintegral_eNorm hint_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [C]
      rw [← integral_const_mul]
      exact setIntegral_mono_ae_restrict hint_norm.norm hdom hb_norm
    have hsum_real : Summable (fun n : ℕ ↦ (tutteRadius * ‖z‖) ^ n * C) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_right C
    have hsum_le :
        (∑' n : ℕ, ∫⁻ x : ℝ in Set.Ioo 0 tutteRadius, ‖F n x‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, (tutteRadius * ‖z‖) ^ n * C) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (pow_nonneg hr_nonneg n) hC_nonneg) hsum_real]
      exact tsum_le_tsum hterm_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  have htsum_int := MeasureTheory.integral_tsum hF_meas hF_int_norm
  have hpointwise : ∀ x ∈ Set.Ioo (0 : ℝ) tutteRadius,
      (∑' n : ℕ, F n x) = (tutteWeight M x : ℂ) / (1 - z * (x : ℂ)) := by
    intro x hx
    have hzx : ‖z * (x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.le (norm_nonneg z))
        (by linarith [mul_comm ‖z‖ tutteRadius])
    have hgeom : (∑' n : ℕ, (z * (x : ℂ)) ^ n) = (1 - z * (x : ℂ))⁻¹ :=
      tsum_geometric_of_norm_lt_one hzx
    have hterm : (fun n : ℕ ↦ F n x) = fun n : ℕ ↦ (tutteWeight M x : ℂ) * (z * (x : ℂ)) ^ n := by
      ext n
      dsimp [F]
      rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
      ring
    rw [hterm, tsum_mul_left, hgeom, div_eq_mul_inv]
  have hset_eq :
      (∫ x : ℝ in Set.Ioo 0 tutteRadius, ∑' n : ℕ, F n x) =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, (tutteWeight M x : ℂ) / (1 - z * (x : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioo hpointwise
  rw [← hset_eq]
  refine Eq.trans ?_ htsum_int.symm
  rw [tutteOGF]
  refine tsum_congr fun n ↦ ?_
  dsimp [F]
  rw [integral_mul_const]
  change (brownTutte M n : ℂ) * z ^ n =
    (∫ a : ℝ in Set.Ioo 0 tutteRadius, (RCLike.ofReal (a ^ n * tutteWeight M a) : ℂ)) * z ^ n
  rw [integral_ofReal, integral_pow_mul_tutteWeight_eq_brownTutte M n]
  simp

/-- **Stieltjes transform identity for $\frac{1}{z} G(M, \frac{1}{z})$** (Eq. `\label{30/06-3}`):
for all $\|z\| > R$,
$$\frac{1}{z} G\left(M, \frac{1}{z}\right) = \int_0^R \frac{W_M(x)}{z - x}\,dx.$$ -/
theorem inv_mul_tutteOGF_inv_eq_integral_div_sub (M : ℕ) {z : ℂ} (hz : tutteRadius < ‖z‖) :
    z⁻¹ * tutteOGF M z⁻¹ =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, (tutteWeight M x : ℂ) / (z - (x : ℂ)) := by
  have hz_norm_pos : 0 < ‖z‖ := lt_trans tutteRadius_pos hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_norm_pos.ne'
  have hinv_lt : ‖z⁻¹‖ < tutteRadius⁻¹ := by
    rw [norm_inv]
    exact inv_lt_inv₀ hz_norm_pos tutteRadius_pos |>.mpr hz
  rw [tutteOGF_eq_integral_div_one_sub M hinv_lt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have hden_eq : z * (1 - z⁻¹ * (x : ℂ)) = z - (x : ℂ) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
  rw [← hden_eq, ← one_div, div_mul_div_comm, one_mul]

/-- Real-variable Stieltjes transform identity $\frac{1}{z} G(M, \frac{1}{z}) =
\int_0^R \frac{W_M(x)}{z - x}\,dx$ for $z > R$ (Eq. `\label{30/06-3}`). -/
theorem inv_mul_tutteOGFReal_inv_eq_integral_div_sub (M : ℕ) {z : ℝ} (hz : tutteRadius < z) :
    z⁻¹ * tutteOGFReal M z⁻¹ =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteWeight M x / (z - x) := by
  have hz_pos : 0 < z := lt_trans tutteRadius_pos hz
  have hz_norm : tutteRadius < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le]; exact hz
  have hc := congrArg Complex.re (inv_mul_tutteOGF_inv_eq_integral_div_sub M hz_norm)
  have hre_lhs :
      (((z : ℂ))⁻¹ * tutteOGF M ((z : ℂ))⁻¹).re = z⁻¹ * tutteOGFReal M z⁻¹ := by
    have htsum_re : (tutteOGF M ((z⁻¹ : ℝ) : ℂ)).re = tutteOGFReal M z⁻¹ := by
      rw [tutteOGF, tutteOGFReal]
      have hinv_lt : ‖((z⁻¹ : ℝ) : ℂ)‖ < tutteRadius⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
        exact (inv_lt_inv₀ hz_pos tutteRadius_pos).mpr hz
      have hsum := summable_brownTutte_mul_pow M hinv_lt
      rw [Complex.re_tsum hsum]
      refine tsum_congr fun n ↦ ?_
      rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, htsum_re]
  have hre_rhs :
      (∫ x : ℝ in Set.Ioo 0 tutteRadius, (tutteWeight M x : ℂ) / ((z : ℂ) - (x : ℂ))).re =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteWeight M x / (z - x) := by
    have hcongr :
        (fun x : ℝ ↦ (tutteWeight M x : ℂ) / ((z : ℂ) - (x : ℂ))) =
        fun x : ℝ ↦ RCLike.ofReal (tutteWeight M x / (z - x)) := by
      ext x
      rw [← Complex.ofReal_sub, ← Complex.ofReal_div]
      rfl
    rw [hcongr, integral_ofReal]
    rfl
  linarith

/-! ### 3. Meijer G Parameter Identities, Barnes--Mellin Representations, and
Stieltjes--Hilbert Integral Relations -/

/-- **Meijer G reciprocal-argument kernel identity** (Eq. `\label{15/06-13}`):
$$\mathrm{meijerGKernel}\ m\ n\ \alpha\ \beta\ (-s) =
  \mathrm{meijerGKernel}\ n\ m\ (1 - \beta)\ (1 - \alpha)\ s.$$ -/
theorem meijerGKernel_inv_eq {p q : ℕ} (m n : ℕ) (α : Fin p → ℂ) (β : Fin q → ℂ) (s : ℂ) :
    Complex.meijerGKernel m n α β (-s) =
      Complex.meijerGKernel n m (fun j ↦ 1 - β j) (fun i ↦ 1 - α i) s := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def, mul_comm]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> split_ifs
  · congr 1; ring
  · congr 2; ring
  · congr 1; ring
  · congr 2; ring

/-- **Meijer G power-twist kernel identity** (Eq. `\label{15/06-13b}`):
$$\mathrm{meijerGKernel}\ m\ n\ (\alpha + \mu)\ (\beta + \mu)\ s =
  \mathrm{meijerGKernel}\ m\ n\ \alpha\ \beta\ (s + \mu).$$ -/
theorem meijerGKernel_shift_eq {p q : ℕ} (m n : ℕ) (α : Fin p → ℂ) (β : Fin q → ℂ)
    (μ s : ℂ) :
    Complex.meijerGKernel m n (fun i ↦ α i + μ) (fun j ↦ β j + μ) s =
      Complex.meijerGKernel m n α β (s + μ) := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> split_ifs
  · congr 1; ring
  · congr 2; ring
  · congr 1; ring
  · congr 2; ring

private lemma complex_gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (k : ℕ)
    (hw : ∀ m < k, w + (m : ℂ) ≠ 0) :
    Complex.Gamma (w + (k : ℂ)) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := hw k (Nat.lt_succ_self k)
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (w + (k : ℂ)) hwk,
      ih (fun m hm ↦ hw m (Nat.lt_succ_of_lt hm)), ascPochhammer_succ_eval]
    ring

/-- **Mellin--Barnes residue bridge between ${}_p F_q$ and $G^{1, p}_{p, q+1}$**
(Eqs. `\label{15/06-12}` and `\label{5/07-2}`): at $s = -k$, the $k$-th Mellin--Barnes residue
of $G^{1, p}_{p, q+1}(-z \mid 1 - a; 0, 1 - b)$ reproduces
$\frac{\prod_{i=1}^p \Gamma(a_i)}{\prod_{j=1}^q \Gamma(b_j)} \,
  \mathrm{generalizedCoeff}(a, b, z, k)$. -/
theorem meijerGKernel_hypergeometric_residue {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i + (m : ℂ) ≠ 0)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0) (z : ℂ) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) *
      ((∏ i : Fin p, Complex.Gamma (a i + (k : ℂ))) /
        (∏ j : Fin q, Complex.Gamma (b j + (k : ℂ)))) * (-z) ^ k =
    ((∏ i : Fin p, Complex.Gamma (a i)) / (∏ j : Fin q, Complex.Gamma (b j))) *
      Hypergeometric.generalizedCoeff a b z k := by
  rw [Hypergeometric.generalizedCoeff_def]
  have hup :
      (∏ i : Fin p, Complex.Gamma (a i + (k : ℂ))) =
      (∏ i : Fin p, Complex.Gamma (a i)) * (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      complex_gamma_add_nat_eq_mul_ascPochhammer k fun m _ ↦ ha i m
  have hlo :
      (∏ j : Fin q, Complex.Gamma (b j + (k : ℂ))) =
      (∏ j : Fin q, Complex.Gamma (b j)) * (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      complex_gamma_add_nat_eq_mul_ascPochhammer k fun m _ ↦ hb j m
  rw [hup, hlo, neg_eq_neg_one_mul z, mul_pow (-1 : ℂ) z k]
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hGb_ne : (∏ j : Fin q, Complex.Gamma (b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Complex.Gamma_ne_zero fun m hm ↦ hb j m (by rw [hm]; simp)
  have hpoch_b_ne : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact hb j m (by linear_combination hm)
  field_simp [hfac_ne, hGb_ne, hpoch_b_ne]
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hsq, one_mul]

/-- **Barnes--Mellin contour integral representation of ${}_p F_q$ as $G^{1, p}_{p, q+1}$**
(Eq. `\label{15/06-12}`): for $p \le q + 1$, $\mathrm{Re}(a_i) > 0$, non-resonant $b_j$,
$0 < c < \min_i \mathrm{Re}(a_i)$, $\|z\| < 1$, $-z \in \mathrm{Complex.slitPlane}$, and
$|\arg(-z)| < \frac{\pi}{2}(1 + p - q)$,
$${}_p F_q(a; b; z) = \frac{\prod_{j=1}^q \Gamma(b_j)}{\prod_{i=1}^p \Gamma(a_i)} \,
  G^{1, p}_{p, q+1}\left(-z \Big\vert {1 - a_1, \dots, 1 - a_p \atop
    0, 1 - b_1, \dots, 1 - b_q}\right).$$ -/
theorem generalized_eq_meijerG_one_p {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin p, c < (a i).re)
    {z : ℂ} (hz : ‖z‖ < 1) (hnegz : -z ∈ Complex.slitPlane)
    (harg : |(-z).arg| < Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ))) :
    Hypergeometric.generalized a b z =
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
          (-z) :=
  Hypergeometric.generalized_eq_holomorphicMellinInv hpq a b ha hb hc0 hca hz hnegz harg

private lemma ogf_prefactor_eq_ogfConst (M : ℕ) :
    (2 * ((2 * M + 1).factorial : ℝ) / (((M + 2).factorial * M.factorial : ℕ) : ℝ)) *
      ((∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) /
        (∏ i : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4))) =
      ogfConst M := by
  have hGamma3 :
      (∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) =
      (2 * Real.pi) * (3 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 4)) *
        ((2 * M + 3).factorial : ℝ) := by
    let y : ℝ := (2 * (M : ℝ) + 4) / 3
    have hmul := real_Gamma_three_mul y
    have h3y : 3 * y = ((2 * M + 3 : ℕ) : ℝ) + 1 := by dsimp [y]; push_cast; ring
    have hprod_fin :
        (∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) =
        Real.Gamma y * Real.Gamma (y + 1 / 3) * Real.Gamma (y + 2 / 3) := by
      rw [Fin.prod_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      dsimp [y]
      congr 1
      · congr 1 <;> (congr 1; ring)
      · congr 1; ring
    rw [hprod_fin]
    have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have h3_ne : (3 : ℝ) ^ (3 * y - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsolve :
        Real.Gamma y * Real.Gamma (y + 1 / 3) * Real.Gamma (y + 2 / 3) =
        (2 * Real.pi) * ((3 : ℝ) ^ (3 * y - 1 / 2))⁻¹ * Real.Gamma (3 * y) := by
      rw [hmul]; field_simp [h2pi_ne, h3_ne]
    rw [hsolve, h3y, Real.Gamma_nat_eq_factorial, ← Real.rpow_neg (by norm_num)]
    congr 1; congr 1; congr 1
    push_cast; ring
  have hGamma4 :
      (∏ i : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4)) =
      (2 * Real.pi) ^ ((3 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 2)) *
        ((2 * M + 1).factorial : ℝ) := by
    let x : ℝ := (2 * (M : ℝ) + 2) / 4
    have hmul := real_Gamma_four_mul x
    have h4x : 4 * x = ((2 * M + 1 : ℕ) : ℝ) + 1 := by dsimp [x]; push_cast; ring
    have hprod_fin :
        (∏ i : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4)) =
        Real.Gamma x * Real.Gamma (x + 1 / 4) * Real.Gamma (x + 1 / 2) *
          Real.Gamma (x + 3 / 4) := by
      rw [Fin.prod_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      have h3 : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
      rw [h3]
      dsimp [x]
      congr 1
      · congr 1
        · congr 1 <;> (congr 1; ring)
        · congr 1; ring
      · congr 1; ring
    rw [hprod_fin]
    have h2pi_ne : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h4_ne : (4 : ℝ) ^ (4 * x - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsolve :
        Real.Gamma x * Real.Gamma (x + 1 / 4) * Real.Gamma (x + 1 / 2) * Real.Gamma (x + 3 / 4) =
        ((2 * Real.pi) ^ (-(3 : ℝ) / 2))⁻¹ * ((4 : ℝ) ^ (4 * x - 1 / 2))⁻¹ *
          Real.Gamma (4 * x) := by
      rw [hmul]; field_simp [h2pi_ne, h4_ne]
    rw [hsolve, h4x, Real.Gamma_nat_eq_factorial, ← Real.rpow_neg (by positivity),
      ← Real.rpow_neg (by norm_num)]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  have h2pi_split :
      (2 * Real.pi) ^ ((3 : ℝ) / 2) =
      (2 * Real.pi) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.sqrt_eq_rpow]
    ring
  have h3_split :
      (3 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 4)) =
      (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) / 81 := by
    rw [show (1 : ℝ) / 2 - (2 * (M : ℝ) + 4) = ((1 : ℝ) / 2 - 2 * (M : ℝ)) + (-4 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num, ← div_eq_mul_inv]
  have h4_split :
      ((4 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 2)))⁻¹ =
      4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) := by
    rw [← Real.rpow_neg (by norm_num),
      show -((1 : ℝ) / 2 - (2 * (M : ℝ) + 2)) = 2 * (M : ℝ) + (3 : ℝ) / 2 by ring,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (2 * (M : ℝ) + (3 : ℝ) / 2) =
        (4 * (M : ℝ) + (1 : ℝ) / 2) + ((1 : ℝ) / 2 + 2) by ring,
      Real.rpow_add (by norm_num) (4 * (M : ℝ) + (1 : ℝ) / 2),
      Real.rpow_add (by norm_num) ((1 : ℝ) / 2) 2,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    ring
  rw [hGamma3, hGamma4, ogfConst_def, tuttePrefactor_def]
  push_cast
  have hfac21 : ((2 * M + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacM2 : ((M + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacM : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have h2half : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h2pi_split, h3_split]
  have h4_eq :
      (4 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 2)) =
      (4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2))⁻¹ := by
    rw [← h4_split, inv_inv]
  rw [h4_eq]
  have h2M_ne : (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hfac21, hfacM2, hfacM, h2pi, h2half, hsqpi, h2M_ne]

/-- **Exact $G^{1, 4}_{4, 4}$ contour-integral representation of $G(M, z)$**
(Eqs. `\label{1/07-1}` and `\label{1/07-2}`): for all $M \in \mathbb{N}$,
$0 < c < \frac{1}{2} + \frac{M}{2}$, and all nonzero $z \in \mathbb{C}$ with $\|z\| < R^{-1}$
(including the positive real segment $0 < z < R^{-1}$),
$$G(M, z) = r_G(M)\, G^{1, 4}_{4, 4}\left(-R z \Big\vert
  {\Delta(4, -2M - 1) \atop 0,\, \Delta(3, -2M - 3)}\right).$$ -/
theorem tutteOGF_eq_meijerG_one_four (M : ℕ) {c : ℝ} (hc0 : 0 < c)
    (hc_hi : c < (1 : ℝ) / 2 + (M : ℝ) / 2) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < tutteRadius⁻¹) :
    tutteOGF M z =
      ((ogfConst M : ℝ) : ℂ) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 4
            (fun i : Fin 4 ↦ 1 - ogfUpperParam M i)
            (Fin.cons 0 (fun j : Fin 3 ↦ 1 - ogfLowerParam M j)))
          (-(tutteRadius : ℂ) * z) := by
  have hre_up : ∀ i : Fin 4, (ogfUpperParam M i).re = (2 * (M : ℝ) + 2 + (i.val : ℝ)) / 4 := by
    intro i
    simp [ogfUpperParam, deltaTuple_apply, Complex.div_ofNat_re]
  have ha : ∀ i : Fin 4, 0 < (ogfUpperParam M i).re := by
    intro i; rw [hre_up]; positivity
  have hca : ∀ i : Fin 4, c < (ogfUpperParam M i).re := by
    intro i; rw [hre_up]; have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _; linarith
  have hsum :
      (∑ i : Fin 4, (ogfUpperParam M i).re) < ∑ j : Fin 3, (ogfLowerParam M j).re := by
    have hre_lo : ∀ j : Fin 3, (ogfLowerParam M j).re = (2 * (M : ℝ) + 4 + (j.val : ℝ)) / 3 := by
      intro j
      simp [ogfLowerParam, deltaTuple_apply, Complex.div_ofNat_re]
    simp_rw [hre_up, hre_lo]
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have h3 : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
    rw [h3]
    linarith
  have hRz0 : (tutteRadius : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr tutteRadius_ne_zero) hz0
  have hRz : ‖(tutteRadius : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg tutteRadius_pos.le,
      ← lt_div_iff₀' tutteRadius_pos, one_div]
    exact hz
  have hbm := Hypergeometric.generalized_succ_eq_holomorphicMellinInv_of_sum_lt
    (ogfUpperParam M) (ogfLowerParam M) ha (nonResonantLower_ogfLowerParam M)
    hsum hc0 hca hRz0 hRz
  rw [tutteOGF_eq_hypergeometric M hz, hbm, ← mul_assoc, neg_mul]
  congr 1
  have hprod_lo :
      (∏ j : Fin 3, Complex.Gamma (ogfLowerParam M j)) =
      (((∏ j : Fin 3, Real.Gamma (((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ogfLowerParam M j = ((((2 * (M : ℝ) + 4) + (j.val : ℝ)) / 3 : ℝ) : ℂ) := by
      simp [ogfLowerParam, deltaTuple_apply]
    rw [hj, Complex.Gamma_ofReal]
  have hprod_up :
      (∏ i : Fin 4, Complex.Gamma (ogfUpperParam M i)) =
      (((∏ i : Fin 4, Real.Gamma (((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ogfUpperParam M i = ((((2 * (M : ℝ) + 2) + (i.val : ℝ)) / 4 : ℝ) : ℂ) := by
      simp [ogfUpperParam, deltaTuple_apply]
    rw [hi, Complex.Gamma_ofReal]
  rw [hprod_lo, hprod_up, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) (ogf_prefactor_eq_ogfConst M)

/-- **Meijer G transformation chain from $G^{1, 4}_{4, 4}$ to $G^{4, 1}_{4, 4}$**
(Eqs. `\label{2/07-1}`--`\label{2/07-5}`): for $w = -z / R \in \mathrm{Complex.slitPlane}$,
inverting the argument via `meijerG_inv_eq` and shifting powers by $\mu = -1$ via
`cpow_mul_meijerG_eq` transforms
$$z^{-1} r_G(M) G^{1, 4}_{4, 4}\left(c;\;
  \left(-\tfrac{M}{2}+\tfrac{1}{2}, -\tfrac{M}{2}+\tfrac{1}{4}, -\tfrac{M}{2},
    -\tfrac{M}{2}-\tfrac{1}{4}\right),\;
  \left(0, -\tfrac{2M}{3}-\tfrac{1}{3}, -\tfrac{2M}{3}-\tfrac{2}{3},
    -\tfrac{2M}{3}-1\right);\; -R z^{-1}\right)$$
into
$$-\frac{r_G(M)}{R} G^{4, 1}_{4, 4}\left(-c + 1;\;
  \mathrm{tutteUpperParam}\ M,\; \mathrm{tutteLowerParam}\ M;\; -\frac{z}{R}\right).$$ -/
theorem ogf_meijerG_one_four_to_four_one (M : ℕ) (c : ℝ) {z : ℂ}
    (hw : -z / (tutteRadius : ℂ) ∈ Complex.slitPlane) :
    z⁻¹ * ((ogfConst M : ℝ) : ℂ) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 4
            ![(-2 * (M : ℂ) + 2) / 4, (-2 * (M : ℂ) + 1) / 4, (-2 * (M : ℂ)) / 4,
              (-2 * (M : ℂ) - 1) / 4]
            ![0, (-2 * (M : ℂ) - 1) / 3, (-2 * (M : ℂ) - 2) / 3, (-2 * (M : ℂ) - 3) / 3])
          (-(tutteRadius : ℂ) * z⁻¹) =
      -((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ) *
        MeasureTheory.holomorphicMellinInv (-c + 1)
          (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
          (-z / (tutteRadius : ℂ)) := by
  have hR_ne : (tutteRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tutteRadius_ne_zero
  have hw_ne : -z / (tutteRadius : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hw
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hw_ne
    simp [hz0]
  have hinv_arg : (-z / (tutteRadius : ℂ))⁻¹ = -(tutteRadius : ℂ) * z⁻¹ := by
    field_simp [hR_ne, hz_ne]
  have hup_eq :
      (fun j : Fin 4 ↦
        (1 - (![0, (-2 * (M : ℂ) - 1) / 3, (-2 * (M : ℂ) - 2) / 3,
          (-2 * (M : ℂ) - 3) / 3] : Fin 4 → ℂ) j) + (-1 : ℝ)) =
      tutteUpperParam M := by
    ext j
    fin_cases j <;> simp [tutteUpperParam_def] <;> ring
  have hlow_eq :
      (fun i : Fin 4 ↦
        (1 - (![(-2 * (M : ℂ) + 2) / 4, (-2 * (M : ℂ) + 1) / 4, (-2 * (M : ℂ)) / 4,
          (-2 * (M : ℂ) - 1) / 4] : Fin 4 → ℂ) i) + (-1 : ℝ)) =
      tutteLowerParam M := by
    ext i
    fin_cases i <;> simp [tutteLowerParam_def] <;> ring
  have hshift := cpow_mul_meijerG_eq (-c) (-1) 4 1
    (fun j : Fin 4 ↦
      1 - (![0, (-2 * (M : ℂ) - 1) / 3, (-2 * (M : ℂ) - 2) / 3,
        (-2 * (M : ℂ) - 3) / 3] : Fin 4 → ℂ) j)
    (fun i : Fin 4 ↦
      1 - (![(-2 * (M : ℂ) + 2) / 4, (-2 * (M : ℂ) + 1) / 4, (-2 * (M : ℂ)) / 4,
        (-2 * (M : ℂ) - 1) / 4] : Fin 4 → ℂ) i)
    hw
  rw [hup_eq, hlow_eq, show (-c : ℝ) - (-1 : ℝ) = -c + 1 by ring,
    show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one, hinv_arg] at hshift
  rw [← hinv_arg, meijerG_inv_eq c 1 4 _ _ hw]
  calc z⁻¹ * ((ogfConst M : ℝ) : ℂ) *
        MeasureTheory.holomorphicMellinInv (-c)
          (Complex.meijerGKernel 4 1
            (fun j : Fin 4 ↦
              1 - (![0, (-2 * (M : ℂ) - 1) / 3, (-2 * (M : ℂ) - 2) / 3,
                (-2 * (M : ℂ) - 3) / 3] : Fin 4 → ℂ) j)
            (fun i : Fin 4 ↦
              1 - (![(-2 * (M : ℂ) + 2) / 4, (-2 * (M : ℂ) + 1) / 4, (-2 * (M : ℂ)) / 4,
                (-2 * (M : ℂ) - 1) / 4] : Fin 4 → ℂ) i))
          (-z / (tutteRadius : ℂ))
      = (-((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ)) *
          ((-(tutteRadius : ℂ) * z⁻¹) *
            MeasureTheory.holomorphicMellinInv (-c)
              (Complex.meijerGKernel 4 1
                (fun j : Fin 4 ↦
                  1 - (![0, (-2 * (M : ℂ) - 1) / 3, (-2 * (M : ℂ) - 2) / 3,
                    (-2 * (M : ℂ) - 3) / 3] : Fin 4 → ℂ) j)
                (fun i : Fin 4 ↦
                  1 - (![(-2 * (M : ℂ) + 2) / 4, (-2 * (M : ℂ) + 1) / 4, (-2 * (M : ℂ)) / 4,
                    (-2 * (M : ℂ) - 1) / 4] : Fin 4 → ℂ) i))
              (-z / (tutteRadius : ℂ))) := by
        field_simp [hR_ne, hz_ne]
    _ = -((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ) *
          MeasureTheory.holomorphicMellinInv (-c + 1)
            (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
            (-z / (tutteRadius : ℂ)) := by
        rw [hshift]

/-- **Parameter-reshuffling kernel identity between $\frac{1}{z} G(M, \frac{1}{z})$ and $W_M(x)$**
(Eqs. `\label{5/07-10}`--`\label{5/07-11}`): moving the entry `0` from the second upper block
(`(m, n) = (4, 0)`) to the first upper block (`(m, n) = (4, 1)`) multiplies the Meijer G kernel
on `(tutteUpperParam M, tutteLowerParam M)` by $\Gamma(1 - s)\,\Gamma(s)$. -/
theorem meijerGKernel_ogf_four_one_eq_reflection_mul_four_zero (M : ℕ) {s : ℂ}
    (hs : Complex.Gamma s ≠ 0) :
    Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M) s =
      (Complex.Gamma (1 - s) * Complex.Gamma s) *
        Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M) s := by
  rw [Complex.meijerGKernel_def, meijerGKernel_four_zero]
  have hlow :
      (∏ j : Fin 4, if j.val < 4 then Complex.Gamma (tutteLowerParam M j + s)
        else (Complex.Gamma (1 - tutteLowerParam M j - s))⁻¹) =
      ∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + s) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
  have hup :
      (∏ i : Fin 4, if i.val < 1 then Complex.Gamma (1 - tutteUpperParam M i - s)
        else (Complex.Gamma (tutteUpperParam M i + s))⁻¹) =
      Complex.Gamma (1 - s) *
        ((Complex.Gamma (tutteUpperParam M 1 + s))⁻¹ *
          (Complex.Gamma (tutteUpperParam M 2 + s))⁻¹ *
          (Complex.Gamma (tutteUpperParam M 3 + s))⁻¹) := by
    rw [Fin.prod_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_one, ↓reduceIte,
      Nat.lt_irrefl, show ¬((2 : ℕ) < 1) by decide, show ¬(((3 : Fin 4).val : ℕ) < 1) by decide,
      tutteUpperParam_def, Matrix.cons_val_zero, sub_zero]
    ring
  have hden :
      (∏ i : Fin 4, Complex.Gamma (tutteUpperParam M i + s)) =
      Complex.Gamma s *
        (Complex.Gamma (tutteUpperParam M 1 + s) *
          Complex.Gamma (tutteUpperParam M 2 + s) *
          Complex.Gamma (tutteUpperParam M 3 + s)) := by
    rw [Fin.prod_univ_four]
    have h0 : tutteUpperParam M 0 + s = s := by simp [tutteUpperParam_def]
    rw [h0]
    ring
  rw [hlow, hup, hden, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  have hinv_cancel : Complex.Gamma s * (Complex.Gamma s)⁻¹ = 1 := mul_inv_cancel₀ hs
  calc (∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + s)) *
        (Complex.Gamma (1 - s) *
          ((Complex.Gamma (tutteUpperParam M 1 + s))⁻¹ *
            (Complex.Gamma (tutteUpperParam M 2 + s))⁻¹ *
            (Complex.Gamma (tutteUpperParam M 3 + s))⁻¹))
      = (Complex.Gamma s * (Complex.Gamma s)⁻¹) *
          (Complex.Gamma (1 - s) *
            ((∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + s)) *
              ((Complex.Gamma (tutteUpperParam M 1 + s))⁻¹ *
                (Complex.Gamma (tutteUpperParam M 2 + s))⁻¹ *
                (Complex.Gamma (tutteUpperParam M 3 + s))⁻¹))) := by
        rw [hinv_cancel, one_mul]; ring
    _ = Complex.Gamma (1 - s) * Complex.Gamma s *
          ((∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + s)) *
            ((Complex.Gamma s)⁻¹ *
              ((Complex.Gamma (tutteUpperParam M 1 + s))⁻¹ *
                (Complex.Gamma (tutteUpperParam M 2 + s))⁻¹ *
                (Complex.Gamma (tutteUpperParam M 3 + s))⁻¹))) := by
        ring

/-- **Mellin--Barnes residue identity at $s = n + 1$ for the generating function Meijer G**
(Eqs. `\label{2/07-5}`--`\label{2/07-6}`): the $n$-th Mellin--Barnes residue of
$-\frac{r_G(M)}{R} G^{4, 1}_{4, 4}\big(-\frac{z}{R} \big\vert
{0;\, \Delta(3, 2M+1) \atop \Delta(4, 2M-2)}\big)$
at $s = n + 1$ (with the clockwise right-half-plane contour orientation $-2\pi i$) equals
$A(M, n) z^{-n - 1}$. -/
theorem ogf_meijerG_residue_eq_brownTutte (M n : ℕ) {z : ℝ} (hz : 0 < z) :
    (ogfConst M / tutteRadius) *
      (((-1 : ℝ) ^ (n + 1)) / (n.factorial : ℝ)) *
      ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
        (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ)))) *
      (-z / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ)) =
    (brownTutte M n : ℝ) * z⁻¹ ^ (n + 1) := by
  have hR_pos : 0 < tutteRadius := tutteRadius_pos
  have hR_ne : tutteRadius ≠ 0 := hR_pos.ne'
  have hz_ne : z ≠ 0 := hz.ne'
  have hratio : ogfConst M / tutteRadius = weightConst M := by
    have hw_ne : weightConst M ≠ 0 := (weightConst_pos M).ne'
    have hdiv := ogfConst_div_weightConst M
    rw [div_eq_iff hw_ne] at hdiv
    rw [hdiv, mul_div_cancel_left₀ _ hR_ne]
  rw [hratio]
  have hsign :
      (-1 : ℝ) ^ (n + 1) * (-z / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ)) =
      tutteRadius ^ (n + 1) * z⁻¹ ^ (n + 1) := by
    simp only [zpow_neg, zpow_natCast, inv_div, div_pow]
    rw [neg_eq_neg_one_mul z, mul_pow (-1 : ℝ) z (n + 1)]
    have h1 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hpow_ne : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hzpow_ne : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz_ne
    calc (-1 : ℝ) ^ (n + 1) * (tutteRadius ^ (n + 1) / ((-1 : ℝ) ^ (n + 1) * z ^ (n + 1)))
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
            (tutteRadius ^ (n + 1) / z ^ (n + 1)) := by
          field_simp [hpow_ne, hzpow_ne]
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
      _ = tutteRadius ^ (n + 1) * z⁻¹ ^ (n + 1) := by
          rw [h1, one_mul, div_eq_mul_inv, inv_pow]
  have hgamma_id :=
    congrArg Complex.re (tildeA_eq_weightConst_mul_meijerGKernel M ((n + 1 : ℕ) : ℂ))
  have h_lhs_gamma :
      (((tuttePrefactor M : ℝ) : ℂ) *
        (Complex.Gamma (4 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) - 2) /
          (Complex.Gamma (((n + 1 : ℕ) : ℂ)) *
            Complex.Gamma (3 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) + 1)))).re =
      (brownTutte M n : ℝ) := by
    have harg4 : 4 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) - 2 =
        (((4 * n + 2 * M + 1) : ℕ) : ℂ) + 1 := by push_cast; ring
    have harg3 : 3 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) + 1 =
        (((3 * n + 2 * M + 3) : ℕ) : ℂ) + 1 := by push_cast; ring
    have hargn : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [harg4, harg3, hargn, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, brownTutte_def]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Complex.ofReal_re, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  have h_rhs_gamma :
      (((weightConst M : ℝ) : ℂ) * ((tutteRadius : ℝ) : ℂ) ^ ((n + 1 : ℕ) : ℂ) *
        Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M) ((n + 1 : ℕ) : ℂ)).re =
      weightConst M * tutteRadius ^ (n + 1) *
        ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
          ((n.factorial : ℝ) *
            ∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
              Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ)))) := by
    rw [meijerGKernel_four_zero]
    have hup_prod :
        (∏ j : Fin 4, Complex.Gamma (tutteUpperParam M j + ((n + 1 : ℕ) : ℂ))) =
        (n.factorial : ℂ) *
          ∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
            Complex.Gamma (tutteUpperParam M j + ((n + 1 : ℕ) : ℂ)) := by
      rw [Fin.prod_univ_four, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      simp only [tutteUpperParam_def, Matrix.cons_val_zero, zero_add, Nat.cast_add, Nat.cast_one,
        Complex.Gamma_nat_eq_factorial]
      ring
    rw [hup_prod]
    have hlow_real :
        (∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + ((n + 1 : ℕ) : ℂ))) =
        (((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_eq : tutteLowerParam M j + ((n + 1 : ℕ) : ℂ) =
          (((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        fin_cases j <;> simp [tutteLowerParam_def]
      rw [hj_eq, Complex.Gamma_ofReal]
    have hup_real :
        (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          Complex.Gamma (tutteUpperParam M j + ((n + 1 : ℕ) : ℂ))) =
        (((∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_eq : tutteUpperParam M j + ((n + 1 : ℕ) : ℂ) =
          (((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        fin_cases j <;> simp at hj <;> simp [tutteUpperParam_def]
      rw [hj_eq, Complex.Gamma_ofReal]
    rw [hlow_real, hup_real, Complex.cpow_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_mul]
    rfl
  rw [h_lhs_gamma, h_rhs_gamma] at hgamma_id
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc weightConst M *
        (((-1 : ℝ) ^ (n + 1)) / (n.factorial : ℝ)) *
        ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
          (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
            Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ)))) *
        (-z / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ))
      = (weightConst M * tutteRadius ^ (n + 1) *
          ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
            ((n.factorial : ℝ) *
              ∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
                Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ))))) *
          z⁻¹ ^ (n + 1) := by
        have hrearr :
            weightConst M *
              (((-1 : ℝ) ^ (n + 1)) / (n.factorial : ℝ)) *
              ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
                (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
                  Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ)))) *
              (-z / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ)) =
            weightConst M *
              ((-1 : ℝ) ^ (n + 1) * (-z / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ))) *
              ((∏ j : Fin 4, Real.Gamma ((tutteLowerParam M j).re + ((n + 1 : ℕ) : ℝ))) /
                ((n.factorial : ℝ) *
                  ∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
                    Real.Gamma ((tutteUpperParam M j).re + ((n + 1 : ℕ) : ℝ)))) := by
          field_simp [hfac_ne]
        rw [hrearr, hsign]
        ring
    _ = (brownTutte M n : ℝ) * z⁻¹ ^ (n + 1) := by rw [← hgamma_id]

/-- **Exact $G^{4, 1}_{4, 4}$ contour-integral representation of $\frac{1}{z} G(M, \frac{1}{z})$**
(Eq. `\label{2/07-5}`): for every $M \in \mathbb{N}$, $\frac{1}{2} - \frac{M}{2} < c < 1$, and
every $z \in \mathbb{C}$ with $\|z\| > R$ (including the real ray $z > R$ where $-z / R < -1$
lies on the branch cut),
$$\frac{1}{z} G\left(M, \frac{1}{z}\right) = -\frac{r_G(M)}{R}\,
  G^{4, 1}_{4, 4}\left(-\frac{z}{R} \Big\vert
    {0,\, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right).$$ -/
theorem inv_mul_tutteOGF_inv_eq_meijerG_four_one (M : ℕ) {c : ℝ}
    (hc_lo : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) (hc_hi : c < 1)
    {z : ℂ} (hz : tutteRadius < ‖z‖) :
    z⁻¹ * tutteOGF M z⁻¹ =
      -(((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ)) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
          (-z / (tutteRadius : ℂ)) := by
  have hα0 : tutteUpperParamReal M 0 = 0 := by simp [tutteUpperParamReal_def]
  have hsum :
      (∑ j : Fin 4, tutteLowerParamReal M j) -
        (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), tutteUpperParamReal M i) < -1 := by
    rw [Fin.sum_univ_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [tutteLowerParamReal_def, tutteUpperParamReal_def]
    linarith
  have hc_lo' : ∀ j : Fin 4, -tutteLowerParamReal M j < c := by
    intro j
    fin_cases j <;> simp [tutteLowerParamReal_def] <;> linarith
  have hw : 1 < ‖-z / (tutteRadius : ℂ)‖ := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg tutteRadius_pos.le,
      one_lt_div tutteRadius_pos]
    exact hz
  have hrc := Complex.holomorphicMellinInv_meijerGKernel_four_one_eq_tsum
    (tutteUpperParamReal M) (tutteLowerParamReal M) hα0 hsum hc_lo' hc_hi hw
  change z⁻¹ * tutteOGF M z⁻¹ =
    -(((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ)) *
      MeasureTheory.holomorphicMellinInv c
        (Complex.meijerGKernel 4 1
          (fun i ↦ (tutteUpperParamReal M i : ℂ))
          (fun j ↦ (tutteLowerParamReal M j : ℂ)))
        (-z / (tutteRadius : ℂ))
  rw [hrc, mul_neg, neg_mul, neg_neg, ← tsum_mul_left, tutteOGF, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpow_split :
      (-z / (tutteRadius : ℂ)) ^ (-((n + 1 : ℕ) : ℤ)) =
      (((-1 / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ)) : ℝ) : ℂ) * z⁻¹ ^ (n + 1) := by
    simp only [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show -z / (tutteRadius : ℂ) = (-1 / (tutteRadius : ℂ)) * z by ring,
      mul_pow, mul_inv, inv_pow]
  have hres1 := congrArg (fun r : ℝ ↦ (r : ℂ))
    (ogf_meijerG_residue_eq_brownTutte M n (by norm_num : (0 : ℝ) < 1))
  simp only [inv_one, one_pow, mul_one, Complex.ofReal_ratCast, Complex.ofReal_mul,
    Complex.ofReal_div] at hres1
  have hre_low : ∀ j : Fin 4, (tutteLowerParam M j).re = tutteLowerParamReal M j := fun j ↦ by
    fin_cases j <;> simp [tutteLowerParam_def, tutteLowerParamReal_def]
  have hre_up : ∀ i : Fin 4, (tutteUpperParam M i).re = tutteUpperParamReal M i := fun i ↦ by
    fin_cases i <;> simp [tutteUpperParam_def, tutteUpperParamReal_def]
  simp_rw [hre_low, hre_up] at hres1
  rw [hpow_split, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hlhs :
      ((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ) *
        (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
        (((∏ j : Fin 4, Real.Gamma (tutteLowerParamReal M j + ((n + 1 : ℕ) : ℝ))) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
            Real.Gamma (tutteUpperParamReal M i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) *
        (((-1 / tutteRadius) ^ (-((n + 1 : ℕ) : ℤ)) : ℝ) : ℂ) =
      (brownTutte M n : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast] using hres1
  rw [hlhs, pow_succ]
  ring

/-- **Exact Stieltjes--Hilbert Meijer G integral relation** (Eq. `\label{2/07-6}`): for every
$M \in \mathbb{N}$, $\frac{1}{2} - \frac{M}{2} < c < 1$, and every real $z > R$,
$$-\frac{r_G(M)}{R}\, G^{4, 1}_{4, 4}\left(-\frac{z}{R} \Big\vert
  {0;\, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right) =
  r_W(M) \int_0^R \frac{G^{4, 0}_{4, 4}\left(\frac{x}{R} \Big\vert
    {0, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right)}{z - x}\,dx.$$ -/
theorem stieltjes_meijerG_integral_relation (M : ℕ) {c : ℝ}
    (hc_lo : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) (hc_hi : c < 1)
    {z : ℝ} (hz : tutteRadius < z) :
    -(((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ)) *
      MeasureTheory.holomorphicMellinInv c
        (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
        (-((z : ℂ) / (tutteRadius : ℂ))) =
      ((weightConst M : ℝ) : ℂ) *
        ((∫ x : ℝ in Set.Ioo 0 tutteRadius,
          Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius) /
            (z - x) : ℝ) : ℂ) := by
  have hz_pos : 0 < z := lt_trans tutteRadius_pos hz
  have hz_norm : tutteRadius < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le]; exact hz
  rw [show -((z : ℂ) / (tutteRadius : ℂ)) = -(z : ℂ) / (tutteRadius : ℂ) by rw [neg_div],
    ← inv_mul_tutteOGF_inv_eq_meijerG_four_one M hc_lo hc_hi hz_norm,
    inv_mul_tutteOGF_inv_eq_integral_div_sub M hz_norm]
  have hcongr :
      (∫ x : ℝ in Set.Ioo 0 tutteRadius, (tutteWeight M x : ℂ) / ((z : ℂ) - (x : ℂ))) =
      ∫ x : ℝ in Set.Ioo 0 tutteRadius,
        ((weightConst M : ℝ) : ℂ) *
          (((Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)
            (x / tutteRadius) / (z - x) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [tutteWeight_eq_of_mem_Ioo hx, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_sub, mul_div_assoc]
  rw [hcongr, integral_const_mul]
  congr 1
  change (∫ x : ℝ in Set.Ioo 0 tutteRadius,
    (RCLike.ofReal (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)
      (x / tutteRadius) / (z - x)) : ℂ)) = _
  rw [integral_ofReal]
  rfl

/-- **Traditional-notation Stieltjes--Hilbert Meijer G integral relation**
(Eqs. `\label{5/07-1}` and `\label{5/07-1a}`): for every $M \in \mathbb{N}$,
$\frac{1}{2} - \frac{M}{2} < c < 1$, and every real $z > R$,
$$\frac{r_G(M)}{R}\, G^{4, 1}_{4, 4}\left(-\frac{z}{R} \Big\vert
  {0;\, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right) =
  r_W(M) \int_0^R \frac{G^{4, 0}_{4, 4}\left(\frac{x}{R} \Big\vert
    {0, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right)}{x - z}\,dx.$$ -/
theorem stieltjes_meijerG_integral_relation_eq_sub (M : ℕ) {c : ℝ}
    (hc_lo : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) (hc_hi : c < 1)
    {z : ℝ} (hz : tutteRadius < z) :
    (((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ)) *
      MeasureTheory.holomorphicMellinInv c
        (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
        (-((z : ℂ) / (tutteRadius : ℂ))) =
      ((weightConst M : ℝ) : ℂ) *
        ((∫ x : ℝ in Set.Ioo 0 tutteRadius,
          Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius) /
            (x - z) : ℝ) : ℂ) := by
  have h := congrArg Neg.neg (stieltjes_meijerG_integral_relation M hc_lo hc_hi hz)
  rw [neg_mul, neg_neg] at h
  rw [h, ← mul_neg, ← Complex.ofReal_neg, ← integral_neg]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [← div_neg, neg_sub]

/-- **Bare simplified Stieltjes--Hilbert Meijer G integral relation** (cancelling
$r_G(M) / r_W(M) = R$ in Eqs. `\label{2/07-6}` and `\label{5/07-1}`): for every $M \in \mathbb{N}$,
$\frac{1}{2} - \frac{M}{2} < c < 1$, and every real $z > R$,
$$G^{4, 1}_{4, 4}\left(-\frac{z}{R} \Big\vert
  {0;\, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right) =
  \int_0^R \frac{G^{4, 0}_{4, 4}\left(\frac{x}{R} \Big\vert
    {0, \Delta(3, 2M + 1) \atop \Delta(4, 2M - 2)}\right)}{x - z}\,dx.$$ -/
theorem stieltjes_meijerG_bare_relation (M : ℕ) {c : ℝ}
    (hc_lo : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) (hc_hi : c < 1)
    {z : ℝ} (hz : tutteRadius < z) :
    MeasureTheory.holomorphicMellinInv c
        (Complex.meijerGKernel 4 1 (tutteUpperParam M) (tutteLowerParam M))
        (-((z : ℂ) / (tutteRadius : ℂ))) =
      ((∫ x : ℝ in Set.Ioo 0 tutteRadius,
        Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius) /
          (x - z) : ℝ) : ℂ) := by
  have h := stieltjes_meijerG_integral_relation_eq_sub M hc_lo hc_hi hz
  have hw_ne : ((weightConst M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weightConst_pos M).ne'
  have hratio : ((ogfConst M : ℝ) : ℂ) / (tutteRadius : ℂ) = ((weightConst M : ℝ) : ℂ) := by
    have hdiv := ogfConst_div_weightConst M
    rw [div_eq_iff (weightConst_pos M).ne'] at hdiv
    rw [← Complex.ofReal_div, hdiv, mul_div_cancel_left₀ _ tutteRadius_ne_zero]
  rw [hratio] at h
  exact mul_left_cancel₀ hw_ne h

/-- **General reciprocal hypergeometric-to-Meijer G identity** (Eq. `\label{5/07-2}`):
for $p \le q + 1$, $\mathrm{Re}(a_i) > 0$, non-resonant $b_j$, $R > 0$,
$0 < c < \min_i \mathrm{Re}(a_i)$, $\|z\| > R$, $-z / R \in \mathrm{Complex.slitPlane}$, and
$|\arg(-z / R)| < \frac{\pi}{2}(1 + p - q)$,
$$\frac{1}{z}\, {}_p F_q\left({a_1, \dots, a_p \atop b_1, \dots, b_q};\, \frac{R}{z}\right) =
  -\frac{\prod_{k=1}^q \Gamma(b_k)}{\prod_{k=1}^p \Gamma(a_k)}\, \frac{1}{R}\,
  G^{p, 1}_{q+1, p}\left(-\frac{z}{R} \Big\vert
    {0, b_1 - 1, \dots, b_q - 1 \atop a_1 - 1, \dots, a_p - 1}\right).$$ -/
theorem inv_mul_generalized_inv_eq_meijerG_p_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {R c : ℝ} (hR : 0 < R) (hc0 : 0 < c) (hca : ∀ i : Fin p, c < (a i).re)
    {z : ℂ} (hz : R < ‖z‖) (hw : -z / (R : ℂ) ∈ Complex.slitPlane)
    (harg : |(-z / (R : ℂ)).arg| < Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ))) :
    z⁻¹ * Hypergeometric.generalized a b ((R : ℂ) / z) =
      -((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        (R : ℂ)⁻¹ *
        MeasureTheory.holomorphicMellinInv (-c + 1)
          (Complex.meijerGKernel p 1
            (Fin.cons 0 (fun j : Fin q ↦ b j - 1))
            (fun i : Fin p ↦ a i - 1))
          (-z / (R : ℂ)) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans hR hz)
  have hnorm_lt : ‖(R : ℂ) / z‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one (lt_trans hR hz)]
    exact hz
  have hwinv_eq : (-z / (R : ℂ))⁻¹ = -((R : ℂ) / z) := by
    field_simp [hR_ne, hz_ne]
  have hwinv_slit : -((R : ℂ) / z) ∈ Complex.slitPlane := by
    rw [← hwinv_eq, Complex.mem_slitPlane_iff]
    have hnsq : 0 < Complex.normSq (-z / (R : ℂ)) :=
      Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hw)
    rcases Complex.mem_slitPlane_iff.mp hw with hpos | him
    · left
      rw [Complex.inv_re]
      exact div_pos hpos hnsq
    · right
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.mpr him) hnsq.ne'
  have harg_ne_pi : (-z / (R : ℂ)).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    intro ⟨hre, him⟩
    rcases Complex.mem_slitPlane_iff.mp hw with hpos | hne
    · linarith
    · exact hne him
  have harg_inv : |(-((R : ℂ) / z)).arg| < Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) := by
    rw [← hwinv_eq, Complex.arg_inv,
      ite_eq_right_iff.mpr fun h ↦ absurd h harg_ne_pi, abs_neg]
    exact harg
  rw [Hypergeometric.generalized_eq_holomorphicMellinInv hpq a b ha hb hc0 hca hnorm_lt
    hwinv_slit harg_inv, ← hwinv_eq, meijerG_inv_eq c 1 p _ _ hw]
  have hup_eq :
      (fun j : Fin (q + 1) ↦
        (1 - (Fin.cons 0 (fun k : Fin q ↦ 1 - b k) : Fin (q + 1) → ℂ) j) + ((-1 : ℝ) : ℂ)) =
      Fin.cons 0 (fun j : Fin q ↦ b j - 1) := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · simp only [Fin.cons_succ, Complex.ofReal_neg, Complex.ofReal_one]
      ring
  have hlow_eq :
      (fun i : Fin p ↦ (1 - (1 - a i)) + ((-1 : ℝ) : ℂ)) = fun i : Fin p ↦ a i - 1 := by
    ext i
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hshift := cpow_mul_meijerG_eq (-c) (-1) p 1
    (fun j : Fin (q + 1) ↦ 1 - (Fin.cons 0 (fun k : Fin q ↦ 1 - b k) : Fin (q + 1) → ℂ) j)
    (fun i : Fin p ↦ 1 - (1 - a i)) hw
  rw [hup_eq, hlow_eq, show (-c : ℝ) - (-1 : ℝ) = -c + 1 by ring,
    show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one, hwinv_eq] at hshift
  rw [← hshift]
  field_simp [hR_ne, hz_ne]

end Papers.arxiv_2209_06574
