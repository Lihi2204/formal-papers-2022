module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon E. Choque-Rivero, Monika Winklmeier,
   "Explicit relation between two resolvent matrices of the truncated Hausdorff matrix moment
   problem", arXiv:2210.00374, https://arxiv.org/abs/2210.00374. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2210_00374.EvenMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Taylor Expansion of `U^{(2n+1)}(z)` at `z = a`

Appendix A of `arXiv:2210.00374`: polynomial Taylor
infrastructure for orthogonal matrix polynomials `P_{r,n}^*(\bar z)` and `Q_{r,n}^*(\bar z)`, and
the Taylor expansion of the even-moment resolvent matrix `U^{(2n+1)}(z)` at `z = a`.

## Main declarations

- `Papers.arxiv_2210_00374.poly_sum_eq_taylor_sub`, `iteratedDeriv_poly_sum_top`,
  `iteratedDeriv_poly_sum_eq_zero_of_lt`: Taylor polynomial identity and derivative vanishing
  above degree `m` for polynomial maps `ℂ → E`.
- `Papers.arxiv_2210_00374.conjTranspose_polyP_eval_conj_eq_taylor`,
  `iteratedDeriv_conjTranspose_polyP_top`, `iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt`:
  Taylor formula and `n`-th derivative `P_{r,n}^{*[n]}(a) = n! I_q`.
- `Papers.arxiv_2210_00374.conjTranspose_polyQ_two_eval_conj_eq_taylor`,
  `iteratedDeriv_conjTranspose_polyQ_two_top`,
  `iteratedDeriv_conjTranspose_polyQ_two_eq_zero_of_lt`: degree-`(n+1)` Taylor expansion of
  `Q_{2,n}^*(\bar z)` and leading derivative `Q_{2,n}^{*[n+1]}(a) = -(n+1)! s_0`.
- `Papers.arxiv_2210_00374.coeffCTilde`, `coeffCTilde_zero`, `coeffCTilde_one`,
  `coeffCTilde_of_two_le`, `coeffCTilde_factor_of_two_le`, `coeffCTilde_succ_n`,
  `coeffCTilde_succ_n_toBlocks₁₁`, `coeffCTilde_add_two_n`, `coeffCTilde_add_two_n_eq`,
  `coeffCTilde_eq_zero_of_gt`, `resolventPointAEven_eq_sum`,
  `resolventPointAEven_eq_sum_of_even`: coefficients `\widetilde C_j` and Taylor expansion
  `U^{(2n+1)}(z) = ∑_{j=0}^{n+2} (z - a)^j \widetilde C_j`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Introduction (lines 362–369): .
  - Appendix A (lines 2675–2739): .

## Formalization Notes

- In  (line 2725): the `(1, 1)` block of `\widetilde C_{n+1}` is printed as `0`,
  whereas `Q_{2,n}^*(\bar z)` has degree `n + 1` with `(n + 1)`-st Taylor coefficient `-s_0^*`
  (`-s_0` for Hermitian `s_0`), so the `(1, 1)` block of `\widetilde C_{n+1}` is
  `-s_0 Q_{2,n}^{*-1}(a)` (valid for all `n`, including `n = 0`, and nonzero whenever `s_0` is
  invertible and `q > 0`). Also, `\widetilde C_{n+1}` on line 2726 writes `n P_{2,n}^{*[n-1]}(a)`
  for `n ≥ 1`; at `n = 0`, `n + 1 = 1` reduces to `\widetilde C_1`.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_00374

section PolynomialTaylor

private lemma iteratedDeriv_sub_pow_at (k j : ℕ) (a : ℂ) :
    iteratedDeriv j (fun z : ℂ ↦ (z - a) ^ k) a =
      if j = k then (j.factorial : ℂ) else 0 := by
  have hcomp :=
    congrFun (iteratedDeriv_comp_sub_const (n := j) (f := fun w : ℂ ↦ w ^ k) (s := a)) a
  rw [hcomp, sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma contDiffAt_sub_pow (k : ℕ) (a x : ℂ) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (z - a) ^ k) x :=
  ((contDiff_id.sub contDiff_const).pow k).contDiffAt

private lemma iteratedDeriv_sub_pow_smul_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k j : ℕ) (a : ℂ) (v : E) :
    iteratedDeriv j (fun z : ℂ ↦ (z - a) ^ k • v) a =
      if j = k then (j.factorial : ℂ) • v else 0 := by
  rw [iteratedDeriv_smul_const ((contDiffAt_sub_pow k a a).of_le (le_top)),
    iteratedDeriv_sub_pow_at]
  split_ifs with h <;> simp

private lemma iteratedDeriv_sum_sub_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m j : ℕ) (a : ℂ) (B : ℕ → E) :
    iteratedDeriv j (fun z : ℂ ↦ ∑ k ∈ Finset.range (m + 1), (z - a) ^ k • B k) a =
      if j ≤ m then (j.factorial : ℂ) • B j else 0 := by
  rw [iteratedDeriv_fun_sum (f := fun k z ↦ (z - a) ^ k • B k) (fun k _ ↦
    ((contDiffAt_sub_pow k a a).smul contDiffAt_const).of_le (le_top))]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      iteratedDeriv j (fun z : ℂ ↦ (z - a) ^ k • B k) a =
        if j = k then (j.factorial : ℂ) • B j else 0 := by
    intro k _
    rw [iteratedDeriv_sub_pow_smul_at]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hne : j ≠ k := by omega
      simp [hne]

private lemma sum_range_sum_range_swap {E : Type*} [AddCommMonoid E] (m : ℕ) (g : ℕ → ℕ → E) :
    (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), g k i) =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc i m, g k i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i ↦ ∑ k ∈ Finset.Icc i (m + 1),
      g k i)]
    have hIcc_top : ∑ k ∈ Finset.Icc (m + 1) (m + 1), g k (m + 1) = g (m + 1) (m + 1) := by simp
    have hIcc_split :
        ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc i (m + 1), g k i =
          (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc i m, g k i) +
            ∑ i ∈ Finset.range (m + 1), g (m + 1) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [hIcc_top, hIcc_split, Finset.sum_range_succ (g (m + 1)), add_assoc]

private lemma poly_sum_eq_sub_shift {E : Type*} [AddCommGroup E] [Module ℂ E] (m : ℕ) (a : ℂ)
    (A : ℕ → E) :
    let B : ℕ → E := fun i ↦
      ∑ k ∈ Finset.Icc i m, (a ^ (k - i) * (k.choose i : ℂ)) • A k
    ∀ z : ℂ, (∑ k ∈ Finset.range (m + 1), z ^ k • A k) =
      ∑ i ∈ Finset.range (m + 1), (z - a) ^ i • B i := by
  intro B z
  have hexp : ∀ k, (z ^ k • A k) =
      ∑ i ∈ Finset.range (k + 1), (z - a) ^ i • ((a ^ (k - i) * (k.choose i : ℂ)) • A k) := by
    intro k
    have hpow : z ^ k =
        ∑ i ∈ Finset.range (k + 1), (z - a) ^ i * (a ^ (k - i) * (k.choose i : ℂ)) := by
      calc
        z ^ k = ((z - a) + a) ^ k := by ring
        _ = ∑ i ∈ Finset.range (k + 1), (z - a) ^ i * a ^ (k - i) * (k.choose i : ℂ) :=
              add_pow (z - a) a k
        _ = ∑ i ∈ Finset.range (k + 1), (z - a) ^ i * (a ^ (k - i) * (k.choose i : ℂ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl fun k _ ↦ hexp k, sum_range_sum_range_swap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]

/-- Taylor expansion at `a` of a degree-`≤ m` polynomial map `f(z) = ∑_{k=0}^m z^k A_k`. -/
theorem poly_sum_eq_taylor_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ)
    (a : ℂ) (A : ℕ → E) (f : ℂ → E)
    (hf : ∀ z : ℂ, f z = ∑ k ∈ Finset.range (m + 1), z ^ k • A k) (z : ℂ) :
    f z = ∑ j ∈ Finset.range (m + 1),
      (z - a) ^ j • (((j.factorial : ℂ)⁻¹) • iteratedDeriv j f a) := by
  let B : ℕ → E := fun i ↦
    ∑ k ∈ Finset.Icc i m, (a ^ (k - i) * (k.choose i : ℂ)) • A k
  have hfun : f = fun w : ℂ ↦ ∑ i ∈ Finset.range (m + 1), (w - a) ^ i • B i := by
    ext w
    rw [hf w]
    exact poly_sum_eq_sub_shift m a A w
  rw [hfun]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [iteratedDeriv_sum_sub_pow, hjm, ↓reduceIte, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Top `m`-th derivative of a degree-`≤ m` polynomial map `f(z) = ∑_{k=0}^m z^k A_k` equals
`m! • A_m` at every point `a`. -/
theorem iteratedDeriv_poly_sum_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ)
    (a : ℂ) (A : ℕ → E) (f : ℂ → E)
    (hf : ∀ z : ℂ, f z = ∑ k ∈ Finset.range (m + 1), z ^ k • A k) :
    iteratedDeriv m f a = (m.factorial : ℂ) • A m := by
  let B : ℕ → E := fun i ↦
    ∑ k ∈ Finset.Icc i m, (a ^ (k - i) * (k.choose i : ℂ)) • A k
  have hfun : f = fun w : ℂ ↦ ∑ i ∈ Finset.range (m + 1), (w - a) ^ i • B i := by
    ext w
    rw [hf w]
    exact poly_sum_eq_sub_shift m a A w
  rw [hfun, iteratedDeriv_sum_sub_pow]
  simp [B]

/-- Every derivative of order `m < j` vanishes for a polynomial map of degree `≤ m`. -/
theorem iteratedDeriv_poly_sum_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m j : ℕ} (hj : m < j) (a : ℂ) (A : ℕ → E) (f : ℂ → E)
    (hf : ∀ z : ℂ, f z = ∑ k ∈ Finset.range (m + 1), z ^ k • A k) :
    iteratedDeriv j f a = 0 := by
  let B : ℕ → E := fun i ↦
    ∑ k ∈ Finset.Icc i m, (a ^ (k - i) * (k.choose i : ℂ)) • A k
  have hfun : f = fun w : ℂ ↦ ∑ i ∈ Finset.range (m + 1), (w - a) ^ i • B i := by
    ext w
    rw [hf w]
    exact poly_sum_eq_sub_shift m a A w
  rw [hfun, iteratedDeriv_sum_sub_pow]
  simp [Nat.not_le_of_gt hj]

end PolynomialTaylor

section OrthogonalPolyTaylor

variable {q : ℕ}

private lemma sigmaMat_last_block (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (n : ℕ) :
    Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s r n (Fin.last n, a₁) b₁) = 1 := by
  ext a₁ b₁
  cases n with
  | zero => simp [Fin.last]
  | succ n' => simp

/-- Power series form of `P_{r,n}^*(\bar z)` indexed over `Finset.range (n + 1)` with top
coefficient `1`. -/
theorem conjTranspose_polyP_eval_conj_eq_range_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    (polyP a b s r n (star z))ᴴ = ∑ k ∈ Finset.range (n + 1), z ^ k •
      (if h : k < n + 1 then Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s r n (⟨k, h⟩, a₁) b₁)
      else 0) := by
  rw [conjTranspose_polyP_eval_conj_eq_sum, ← Fin.sum_univ_eq_sum_range (n := n + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [k.isLt]

/-- Taylor expansion at `z = a` of `P_{r,n}^*(\bar z)`. -/
theorem conjTranspose_polyP_eval_conj_eq_taylor (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (x₀ z : ℂ) :
    (polyP a b s r n (star z))ᴴ =
      ∑ j ∈ Finset.range (n + 1), (z - x₀) ^ j • (((j.factorial : ℂ)⁻¹) •
        iteratedDeriv j (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ) x₀) :=
  poly_sum_eq_taylor_sub n x₀
    (fun k ↦ if h : k < n + 1 then
      Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s r n (⟨k, h⟩, a₁) b₁) else 0)
    (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyP_eval_conj_eq_range_sum a b s r n w) z

/-- The `n`-th derivative of `P_{r,n}^*(\bar z)` equals `n! • I_q` at every point `x₀`. -/
theorem iteratedDeriv_conjTranspose_polyP_top (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (x₀ : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ) x₀ =
      (n.factorial : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have h := iteratedDeriv_poly_sum_top n x₀
    (fun k ↦ if h : k < n + 1 then
      Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s r n (⟨k, h⟩, a₁) b₁) else 0)
    (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyP_eval_conj_eq_range_sum a b s r n w)
  rw [h]
  simp only [Nat.lt_succ_self, ↓reduceDIte]
  congr 1
  exact sigmaMat_last_block a b s r n

/-- Higher derivatives (`n < j`) of `P_{r,n}^*(\bar z)` vanish identically. -/
theorem iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) {n j : ℕ} (hj : n < j) (x₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ) x₀ = 0 :=
  iteratedDeriv_poly_sum_eq_zero_of_lt hj x₀ _
    (fun w : ℂ ↦ (polyP a b s r n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyP_eval_conj_eq_range_sum a b s r n w)

/-- Power series expansion in `z` of `Q_{1,n+1}^*(\bar z)`. -/
theorem conjTranspose_polyQ_one_eval_conj_eq_range_sum (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    (polyQ a b s .one (n + 1) (star z))ᴴ =
      ∑ k ∈ Finset.range (n + 2), z ^ k •
        (-((uVec1 s (n + 1))ᴴ * ((blockShift (n + 1) q)ᴴ) ^ k *
          sigmaMat a b s .one (n + 1))) := by
  rw [conjTranspose_polyQ_one, conjTranspose_blockShiftResolvent_conj, Matrix.mul_sum,
    Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_assoc]

/-- Taylor expansion at `z = x₀` of `Q_{1,n+1}^*(\bar z)`. -/
theorem conjTranspose_polyQ_one_eval_conj_eq_taylor (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (x₀ z : ℂ) :
    (polyQ a b s .one (n + 1) (star z))ᴴ =
      ∑ j ∈ Finset.range (n + 2), (z - x₀) ^ j • (((j.factorial : ℂ)⁻¹) •
        iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .one (n + 1) (star w))ᴴ) x₀) :=
  poly_sum_eq_taylor_sub (n + 1) x₀
    (fun k ↦ -((uVec1 s (n + 1))ᴴ * ((blockShift (n + 1) q)ᴴ) ^ k *
      sigmaMat a b s .one (n + 1)))
    (fun w : ℂ ↦ (polyQ a b s .one (n + 1) (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_one_eval_conj_eq_range_sum a b s n w) z

/-- Higher derivatives (`n + 1 < j`) of `Q_{1,n+1}^*(\bar z)` vanish identically. -/
theorem iteratedDeriv_conjTranspose_polyQ_one_eq_zero_of_lt (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ} (hj : n + 1 < j) (x₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .one (n + 1) (star w))ᴴ) x₀ = 0 :=
  iteratedDeriv_poly_sum_eq_zero_of_lt hj x₀ _
    (fun w : ℂ ↦ (polyQ a b s .one (n + 1) (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_one_eval_conj_eq_range_sum a b s n w)

/-- Power series coefficient of `z ^ k` in `Q_{2,n}^*(\bar z)`. -/
noncomputable def q2ConjCoeff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n k : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  (if k < n + 1 then
      -((uVec2Hat a b s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .two n)
    else 0) +
  (match k with
    | 0 => 0
    | k' + 1 =>
      if h : k' < n + 1 then
        -((s 0)ᴴ * Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .two n (⟨k', h⟩, a₁) b₁))
      else 0)

/-- Power series expansion in `z` of `Q_{2,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_two_eval_conj_eq_range_sum (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    (polyQ a b s .two n (star z))ᴴ =
      ∑ k ∈ Finset.range (n + 2), z ^ k • q2ConjCoeff a b s n k := by
  have hu2star :
      (uVec2 a b s n (star z))ᴴ =
        (uVec2Hat a b s n)ᴴ + z • ((s 0)ᴴ * (blockUnitVec n q)ᴴ) := by
    rw [uVec2_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      star_star, Matrix.mul_smul]
  have hQ2 :
      (polyQ a b s .two n (star z))ᴴ =
        -((uVec2Hat a b s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n) -
          z • ((s 0)ᴴ * (polyP a b s .two n (star z))ᴴ) := by
    rw [conjTranspose_polyQ_two, hu2star, Matrix.add_mul, Matrix.add_mul, neg_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc ((s 0)ᴴ), Matrix.mul_assoc ((s 0)ᴴ), ← conjTranspose_polyP,
      sub_eq_add_neg]
  have h1 :
      -((uVec2Hat a b s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n) =
        ∑ k ∈ Finset.range (n + 2), z ^ k •
          (if k < n + 1 then
              -((uVec2Hat a b s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .two n)
            else 0) := by
    rw [conjTranspose_blockShiftResolvent_conj, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_neg_distrib, Finset.sum_range_succ (fun k ↦
        z ^ k • (if k < n + 1 then
          -((uVec2Hat a b s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .two n) else 0)) (n + 1)]
    simp only [lt_self_iff_false, ↓reduceIte, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [hk, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_assoc]
  have h2 :
      -(z • ((s 0)ᴴ * (polyP a b s .two n (star z))ᴴ)) =
        ∑ k ∈ Finset.range (n + 2), z ^ k •
          (match k with
            | 0 => 0
            | k' + 1 =>
              if h : k' < n + 1 then
                -((s 0)ᴴ * Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .two n (⟨k', h⟩, a₁) b₁))
              else 0) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [smul_zero, add_zero, conjTranspose_polyP_eval_conj_eq_range_sum, Matrix.mul_sum,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [hk, ↓reduceDIte, Matrix.mul_smul, smul_smul, smul_neg, pow_succ']
  rw [hQ2, sub_eq_add_neg, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [q2ConjCoeff]
  rw [smul_add]

/-- Taylor expansion at `z = x₀` of `Q_{2,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_two_eval_conj_eq_taylor (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (x₀ z : ℂ) :
    (polyQ a b s .two n (star z))ᴴ =
      ∑ j ∈ Finset.range (n + 2), (z - x₀) ^ j • (((j.factorial : ℂ)⁻¹) •
        iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ) x₀) :=
  poly_sum_eq_taylor_sub (n + 1) x₀ (q2ConjCoeff a b s n)
    (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_two_eval_conj_eq_range_sum a b s n w) z

/-- Top `(n + 1)`-st derivative of `Q_{2,n}^*(\bar z)` equals `(n + 1)! • (-(s 0)ᴴ)` at every
point `x₀`. -/
theorem iteratedDeriv_conjTranspose_polyQ_two_top (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (x₀ : ℂ) :
    iteratedDeriv (n + 1) (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ) x₀ =
      ((n + 1).factorial : ℂ) • (-(s 0)ᴴ) := by
  have h := iteratedDeriv_poly_sum_top (n + 1) x₀ (q2ConjCoeff a b s n)
    (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_two_eval_conj_eq_range_sum a b s n w)
  rw [h]
  congr 1
  simp only [q2ConjCoeff, lt_self_iff_false, ↓reduceIte, zero_add, Nat.lt_succ_self, ↓reduceDIte]
  have hlast : Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .two n (⟨n, Nat.lt_succ_self n⟩, a₁) b₁) = 1 :=
    sigmaMat_last_block a b s .two n
  rw [hlast, Matrix.mul_one]

/-- When `s 0` is Hermitian, the `(n + 1)`-st Taylor coefficient of `Q_{2,n}^*(\bar z)` equals
`-s 0`. -/
theorem inv_factorial_smul_iteratedDeriv_conjTranspose_polyQ_two_top (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : (s 0).IsHermitian) (n : ℕ) (x₀ : ℂ) :
    (((n + 1).factorial : ℂ)⁻¹) •
        iteratedDeriv (n + 1) (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ) x₀ =
      -(s 0) := by
  have hfac : ((n + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  rw [iteratedDeriv_conjTranspose_polyQ_two_top, smul_smul, inv_mul_cancel₀ hfac, one_smul, hs.eq]

/-- Higher derivatives (`n + 1 < j`) of `Q_{2,n}^*(\bar z)` vanish identically. -/
theorem iteratedDeriv_conjTranspose_polyQ_two_eq_zero_of_lt (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ} (hj : n + 1 < j) (x₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ) x₀ = 0 :=
  iteratedDeriv_poly_sum_eq_zero_of_lt hj x₀ (q2ConjCoeff a b s n)
    (fun w : ℂ ↦ (polyQ a b s .two n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_two_eval_conj_eq_range_sum a b s n w)

end OrthogonalPolyTaylor

section ExpansionPointAEven

variable {q : ℕ}

private lemma fromBlocks_congr {l m n o α : Type*}
    {A₁ A₂ : Matrix l n α} {B₁ B₂ : Matrix l o α}
    {C₁ C₂ : Matrix m n α} {D₁ D₂ : Matrix m o α}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  subst hA hB hC hD
  rfl

/-- Coefficient matrix `\widetilde C_j` in the Taylor expansion  of
`U^{(2n+1)}(z)` around `z = a`, with the repaired `(1, 1)` block at
`j = n + 1`. -/
noncomputable def coeffCTilde (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n j : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  let q2aInv := ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹
  let p1aInv := ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹
  let fQ2 := fun z : ℂ ↦ (polyQ a b s .two n (star z))ᴴ
  let fQ1 := fun z : ℂ ↦ (polyQ a b s .one (n + 1) (star z))ᴴ
  let fP2 := fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ
  let fP1 := fun z : ℂ ↦ (polyP a b s .one (n + 1) (star z))ᴴ
  match j with
  | 0 => Matrix.fromBlocks 1 (-(fQ1 (a : ℂ) * p1aInv)) 0 1
  | 1 =>
    Matrix.fromBlocks
      (iteratedDeriv 1 fQ2 (a : ℂ) * q2aInv)
      (-(iteratedDeriv 1 fQ1 (a : ℂ) * p1aInv))
      (-(((b - a : ℝ) : ℂ) • (fP2 (a : ℂ) * q2aInv)))
      (iteratedDeriv 1 fP1 (a : ℂ) * p1aInv)
  | j' + 2 =>
    let k := j' + 2
    Matrix.fromBlocks
      (((k.factorial : ℂ)⁻¹) • (iteratedDeriv k fQ2 (a : ℂ) * q2aInv))
      (-(((k.factorial : ℂ)⁻¹) • (iteratedDeriv k fQ1 (a : ℂ) * p1aInv)))
      ((((k.factorial : ℂ)⁻¹ * (k : ℂ)) •
        (((j' + 1 : ℕ) : ℂ) • iteratedDeriv j' fP2 (a : ℂ) -
          ((b - a : ℝ) : ℂ) • iteratedDeriv (j' + 1) fP2 (a : ℂ))) * q2aInv)
      (((k.factorial : ℂ)⁻¹) • (iteratedDeriv k fP1 (a : ℂ) * p1aInv))

/-- Explicit formula for `\widetilde C_0` (, lines 2681–2686). -/
theorem coeffCTilde_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffCTilde a b s n 0 =
      Matrix.fromBlocks 1
        (-((polyQ a b s .one (n + 1) (a : ℂ))ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹))
        0 1 := by
  simp [coeffCTilde]

/-- Explicit formula for `\widetilde C_1` (, lines 2688–2695). -/
theorem coeffCTilde_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffCTilde a b s n 1 =
      Matrix.fromBlocks
        (deriv (fun z : ℂ ↦ (polyQ a b s .two n (star z))ᴴ) (a : ℂ) *
          ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
        (-(deriv (fun z : ℂ ↦ (polyQ a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
          ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹))
        (-(((b - a : ℝ) : ℂ) •
          ((polyP a b s .two n (a : ℂ))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)))
        (deriv (fun z : ℂ ↦ (polyP a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
          ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹) := by
  dsimp only [coeffCTilde]
  refine fromBlocks_congr ?_ ?_ ?_ ?_
  · rw [iteratedDeriv_one]
    rfl
  · rw [iteratedDeriv_one]
    rfl
  · simp [RCLike.star_def, Complex.conj_ofReal]
  · rw [iteratedDeriv_one]
    rfl

/-- Explicit block formula for `\widetilde C_j` for all `2 ≤ j` (covering `2 ≤ j ≤ n` in
, lines 2697–2705). -/
theorem coeffCTilde_of_two_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) {j : ℕ}
    (hj : 2 ≤ j) :
    coeffCTilde a b s n j =
      ((j.factorial : ℂ)⁻¹) •
        Matrix.fromBlocks
          (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .two n (star z))ᴴ) (a : ℂ) *
            ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
          (-(iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
            ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹))
          ((j : ℂ) • (((j - 1 : ℕ) : ℂ) •
              iteratedDeriv (j - 2) (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ) -
            ((b - a : ℝ) : ℂ) •
              iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ)) *
            ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
          (iteratedDeriv j (fun z : ℂ ↦ (polyP a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
            ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  rw [show j' + 2 - 1 = j' + 1 by omega, show j' + 2 - 2 = j' by omega]
  simp only [coeffCTilde, Matrix.fromBlocks_smul, smul_neg, Matrix.smul_mul,
    smul_smul, Nat.cast_add, Nat.cast_ofNat]

/-- Factored `2 × 2` block product form of `\widetilde C_j` for `2 ≤ j` (,
lines 2707–2719). -/
theorem coeffCTilde_factor_of_two_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) {j : ℕ}
    (hj : 2 ≤ j) :
    coeffCTilde a b s n j =
      ((j.factorial : ℂ)⁻¹) •
        (Matrix.fromBlocks
          (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .two n (star z))ᴴ) (a : ℂ))
          (-(iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .one (n + 1) (star z))ᴴ) (a : ℂ)))
          ((j : ℂ) • (((j - 1 : ℕ) : ℂ) •
              iteratedDeriv (j - 2) (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ) -
            ((b - a : ℝ) : ℂ) •
              iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ)))
          (iteratedDeriv j (fun z : ℂ ↦ (polyP a b s .one (n + 1) (star z))ᴴ) (a : ℂ)) *
        Matrix.fromBlocks (((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) 0 0
          (((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹)) := by
  rw [coeffCTilde_of_two_le a b s n hj, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul]

/-- Repaired `(1, 1)` block of `\widetilde C_{n+1}` for all `n : ℕ` when `s 0` is Hermitian:
the `(1, 1)` entry is `-s_0 Q_{2,n}^{*-1}(a)` (not `0` as printed in line 2725). -/
theorem coeffCTilde_succ_n_toBlocks₁₁ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : (s 0).IsHermitian) (n : ℕ) :
    (coeffCTilde a b s n (n + 1)).toBlocks₁₁ = -(s 0) * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ := by
  cases n with
  | zero =>
    have h0 := inv_factorial_smul_iteratedDeriv_conjTranspose_polyQ_two_top a b s hs 0 (a : ℂ)
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h0
    simp only [coeffCTilde, Matrix.toBlocks_fromBlocks₁₁, h0]
  | succ n' =>
    have hn :=
      inv_factorial_smul_iteratedDeriv_conjTranspose_polyQ_two_top a b s hs (n' + 1) (a : ℂ)
    simp only [coeffCTilde, Matrix.toBlocks_fromBlocks₁₁, ← Matrix.smul_mul, hn]

/-- Repaired formula for `\widetilde C_{n+1}` when `1 ≤ n` (, lines 2721–2729),
with `-s_0 Q_{2,n}^{*-1}(a)` in the `(1, 1)` block. -/
theorem coeffCTilde_succ_n (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : (s 0).IsHermitian)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffCTilde a b s n (n + 1) =
      Matrix.fromBlocks
        (-(s 0) * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
        (-((((n + 1).factorial : ℂ)⁻¹) •
          (iteratedDeriv (n + 1) (fun z : ℂ ↦ (polyQ a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
            ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹)))
        ((((n + 1).factorial : ℂ)⁻¹) •
          ((n + 1 : ℂ) • (((n : ℂ) • iteratedDeriv (n - 1)
                (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ) -
              ((b - a : ℝ) : ℂ) • iteratedDeriv n
                (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ)) *
            ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)))
        ((((n + 1).factorial : ℂ)⁻¹) •
          (iteratedDeriv (n + 1) (fun z : ℂ ↦ (polyP a b s .one (n + 1) (star z))ᴴ) (a : ℂ) *
            ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹)) := by
  have h11 := coeffCTilde_succ_n_toBlocks₁₁ a b s hs n
  rw [coeffCTilde_of_two_le a b s n (by omega)] at h11 ⊢
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.fromBlocks_smul, smul_neg, Nat.add_sub_cancel,
    show n + 1 - 2 = n - 1 by omega] at h11 ⊢
  refine fromBlocks_congr h11 rfl ?_ rfl
  push_cast
  rw [Matrix.smul_mul]

/-- Explicit formula for `\widetilde C_{n+2}` (, lines 2731–2736). -/
theorem coeffCTilde_add_two_n (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffCTilde a b s n (n + 2) =
      ((n.factorial : ℂ)⁻¹) •
        Matrix.fromBlocks 0 0
          (iteratedDeriv n (fun z : ℂ ↦ (polyP a b s .two n (star z))ᴴ) (a : ℂ) *
            ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
          0 := by
  rw [coeffCTilde_of_two_le a b s n (by omega)]
  have hQ2 := iteratedDeriv_conjTranspose_polyQ_two_eq_zero_of_lt a b s (n := n) (j := n + 2)
    (by omega) (a : ℂ)
  have hQ1 := iteratedDeriv_conjTranspose_polyQ_one_eq_zero_of_lt a b s (n := n) (j := n + 2)
    (by omega) (a : ℂ)
  have hP1 := iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .one (n := n + 1) (j := n + 2)
    (by omega) (a : ℂ)
  have hP2 := iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .two (n := n) (j := n + 1)
    (by omega) (a : ℂ)
  rw [show n + 2 - 1 = n + 1 by omega]
  simp only [Nat.add_sub_cancel, hQ2, hQ1, hP1, hP2, Matrix.zero_mul, neg_zero, smul_zero,
    sub_zero, Matrix.fromBlocks_smul, Matrix.smul_mul, smul_smul]
  have hfac : (((n + 2).factorial : ℂ)⁻¹ * (((n : ℂ) + 2) * ((n : ℂ) + 1))) =
      (n.factorial : ℂ)⁻¹ := by
    have hfact : ((n + 2).factorial : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by positivity
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by positivity
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfact]
    field_simp [hn2, hn1, hnf]
  refine fromBlocks_congr rfl rfl ?_ rfl
  congr 1
  push_cast
  exact hfac

/-- Simplified value of `\widetilde C_{n+2}` using `P_{2,n}^{*[n]}(a) = n! I_q`:
`\widetilde C_{n+2} = [[0, 0], [Q_{2,n}^{*-1}(a), 0]]`. -/
theorem coeffCTilde_add_two_n_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffCTilde a b s n (n + 2) =
      Matrix.fromBlocks 0 0 (((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) 0 := by
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeffCTilde_add_two_n, iteratedDeriv_conjTranspose_polyP_top, Matrix.fromBlocks_smul,
    smul_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hnf, one_smul]

/-- Higher Taylor coefficients vanish: `\widetilde C_j = 0` for `n + 2 < j`. -/
theorem coeffCTilde_eq_zero_of_gt (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ}
    (hj : n + 2 < j) : coeffCTilde a b s n j = 0 := by
  rw [coeffCTilde_of_two_le a b s n (by omega),
    iteratedDeriv_conjTranspose_polyQ_two_eq_zero_of_lt a b s (by omega),
    iteratedDeriv_conjTranspose_polyQ_one_eq_zero_of_lt a b s (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .two (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .two (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .one (by omega)]
  simp [Matrix.fromBlocks_zero]

private lemma neg_b_sub_mul_sub_a_eq (a b z : ℂ) :
    -((b - z) * (z - a)) = -((b - a) * (z - a)) + (z - a) ^ 2 := by ring

private lemma resGammaEven_eq_sum_sub (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    resGammaEven a b s n z =
      ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₂₁ := by
  let p : ℕ → Matrix (Fin q) (Fin q) ℂ := fun k ↦
    ((k.factorial : ℂ)⁻¹) •
      (iteratedDeriv k (fun w : ℂ ↦ (polyP a b s .two n (star w))ᴴ) (a : ℂ) *
        ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
  have hP2 :
      (polyP a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ =
        ∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k := by
    rw [conjTranspose_polyP_eval_conj_eq_taylor a b s .two n (a : ℂ) z, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [p]
  have hP2_ext :
      (polyP a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ =
        ∑ k ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ k • p k := by
    rw [hP2, Finset.sum_range_succ (fun k ↦ (z - (a : ℂ)) ^ k • p k) (n + 1)]
    have hp_top : p (n + 1) = 0 := by
      dsimp only [p]
      rw [iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .two (Nat.lt_succ_self n),
        Matrix.zero_mul, smul_zero]
    simp [hp_top]
  have hw_mul :
      (-((b : ℂ) - z) * (z - (a : ℂ))) •
          ((polyP a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) =
        (-((b - a : ℝ) : ℂ) * (z - (a : ℂ))) • (∑ k ∈ Finset.range (n + 2),
            (z - (a : ℂ)) ^ k • p k) +
          ((z - (a : ℂ)) ^ 2) • (∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k) := by
    rw [← hP2, ← hP2_ext, ← add_smul]
    congr 1
    push_cast
    ring
  have hterm1 :
      (-((b - a : ℝ) : ℂ) * (z - (a : ℂ))) •
          (∑ k ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ k • p k) =
        ∑ k ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ (k + 1) • (-((b - a : ℝ) : ℂ) • p k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul _ _ (p k), smul_smul _ _ (p k), pow_succ']
    congr 1
    ring
  have hterm2 :
      ((z - (a : ℂ)) ^ 2) • (∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k) =
        ∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ (k + 2) • p k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul _ _ (p k), mul_comm ((z - (a : ℂ)) ^ 2), ← pow_add]
  have hsplit1 :
      (∑ k ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ (k + 1) • (-((b - a : ℝ) : ℂ) • p k)) =
        (z - (a : ℂ)) ^ 1 • (-((b - a : ℝ) : ℂ) • p 0) +
          ∑ j' ∈ Finset.range (n + 1),
            (z - (a : ℂ)) ^ (j' + 2) • (-((b - a : ℝ) : ℂ) • p (j' + 1)) := by
    rw [Finset.sum_range_succ' (n := n + 1), add_comm]
  have hc0 : (coeffCTilde a b s n 0).toBlocks₂₁ = 0 := by simp [coeffCTilde]
  have hc1 : (coeffCTilde a b s n 1).toBlocks₂₁ = -((b - a : ℝ) : ℂ) • p 0 := by
    simp only [coeffCTilde, Matrix.toBlocks_fromBlocks₂₁, p, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, iteratedDeriv_zero, RCLike.star_def, Complex.conj_ofReal, neg_smul]
  have hc2 : ∀ j', (coeffCTilde a b s n (j' + 2)).toBlocks₂₁ =
      p j' - ((b - a : ℝ) : ℂ) • p (j' + 1) := by
    intro j'
    have hfac1 : (((j' + 2).factorial : ℂ)⁻¹ * (((j' : ℂ) + 2) * ((j' : ℂ) + 1))) =
        (j'.factorial : ℂ)⁻¹ := by
      have hf : ((j' + 2).factorial : ℂ) =
          ((j' : ℂ) + 2) * ((j' : ℂ) + 1) * (j'.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have h2 : ((j' : ℂ) + 2) ≠ 0 := by positivity
      have h1 : ((j' : ℂ) + 1) ≠ 0 := by positivity
      have h0 : (j'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
      rw [hf]
      field_simp [h2, h1, h0]
    have hfac2 : (((j' + 2).factorial : ℂ)⁻¹ * ((j' : ℂ) + 2)) =
        ((j' + 1).factorial : ℂ)⁻¹ := by
      have hf : ((j' + 2).factorial : ℂ) = ((j' : ℂ) + 2) * ((j' + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h2 : ((j' : ℂ) + 2) ≠ 0 := by positivity
      have h1 : ((j' + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j' + 1))
      rw [hf]
      field_simp [h2, h1]
    simp only [coeffCTilde, Matrix.toBlocks_fromBlocks₂₁, p]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub,
      smul_smul, smul_smul, smul_smul]
    push_cast
    rw [mul_assoc (((j' + 2).factorial : ℂ)⁻¹), hfac1, hfac2,
      mul_comm _ (((j' + 1).factorial : ℂ)⁻¹)]
  have hRHS :
      ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₂₁ =
        (z - (a : ℂ)) ^ 1 • (-((b - a : ℝ) : ℂ) • p 0) +
          ∑ j' ∈ Finset.range (n + 1),
            (z - (a : ℂ)) ^ (j' + 2) • (p j' - ((b - a : ℝ) : ℂ) • p (j' + 1)) := by
    rw [Finset.sum_range_succ' (n := n + 2), Finset.sum_range_succ' (n := n + 1),
      hc0, hc1, pow_zero, smul_zero, add_zero, pow_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [hc2 j']
  rw [resGammaEven_def, ← neg_mul, hw_mul, hterm1, hterm2, hsplit1, hRHS, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [← smul_add]
  congr 1
  rw [neg_smul, add_comm, ← sub_eq_add_neg]

/-- Taylor series expansion  of `U^{(2n+1)}(z)` around `z = a`: `U^{(2n+1)}(z) = ∑_{j=0}^{n+2}
(z - a)^j \widetilde C_j`. -/
theorem resolventPointAEven_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hQ2 : IsUnit (polyQ a b s .two n (a : ℂ)))
    (hP1 : IsUnit (polyP a b s .one (n + 1) (a : ℂ))) (z : ℂ) :
    resolventPointAEven a b s n z =
      ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • coeffCTilde a b s n j := by
  have hQ2hdet : IsUnit (polyQ a b s .two n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ2).star
  have hP1hdet : IsUnit (polyP a b s .one (n + 1) (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hP1).star
  have hCtop := coeffCTilde_add_two_n_eq a b s n
  have h11 :
      resAlphaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₁₁ := by
    rw [resAlphaEven_def, conjTranspose_polyQ_two_eval_conj_eq_taylor a b s n (a : ℂ) z,
      Matrix.sum_mul, Finset.sum_range_succ
        (fun j ↦ (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₁₁) (n + 2),
      hCtop, Matrix.toBlocks_fromBlocks₁₁, smul_zero, add_zero]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    simp only [Nat.add_assoc, pow_zero, one_smul, zero_add, pow_one, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, RCLike.star_def, Complex.conj_ofReal,
      Matrix.mul_nonsing_inv _ hQ2hdet, Nat.factorial_one, Matrix.smul_mul, coeffCTilde,
      Matrix.toBlocks_fromBlocks₁₁]
  have h12 :
      resBetaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₁₂ := by
    rw [resBetaEven_def, conjTranspose_polyQ_one_eval_conj_eq_taylor a b s n (a : ℂ) z,
      Matrix.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_range_succ
        (fun j ↦ (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₁₂) (n + 2),
      hCtop, Matrix.toBlocks_fromBlocks₁₂, smul_zero, add_zero]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    simp only [Nat.add_assoc, pow_zero, one_smul, zero_add, pow_one, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, RCLike.star_def, Complex.conj_ofReal,
      Nat.factorial_one, Matrix.smul_mul, smul_neg, coeffCTilde, Matrix.toBlocks_fromBlocks₁₂]
  have h21 := resGammaEven_eq_sum_sub a b s n z
  have h22 :
      resDeltaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₂₂ := by
    rw [resDeltaEven_def, conjTranspose_polyP_eval_conj_eq_taylor a b s .one (n + 1) (a : ℂ) z,
      Matrix.sum_mul, Finset.sum_range_succ
        (fun j ↦ (z - (a : ℂ)) ^ j • (coeffCTilde a b s n j).toBlocks₂₂) (n + 2),
      hCtop, Matrix.toBlocks_fromBlocks₂₂, smul_zero, add_zero]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n)]
    simp only [Nat.add_assoc, pow_zero, one_smul, zero_add, pow_one, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, RCLike.star_def, Complex.conj_ofReal,
      Matrix.mul_nonsing_inv _ hP1hdet, Nat.factorial_one, Matrix.smul_mul, coeffCTilde,
      Matrix.toBlocks_fromBlocks₂₂]
  rw [resolventPointAEven_def]
  ext (i | i) (j | j)
  · have h := congrFun (congrFun h11 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₁] using h
  · have h := congrFun (congrFun h12 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₂] using h
  · have h := congrFun (congrFun h21 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₁] using h
  · have h := congrFun (congrFun h22 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₂] using h

/-- Taylor series expansion  of `U^{(2n+1)}(z)` around `z = a` under
`IsHausdorffPosDefEven`. -/
theorem resolventPointAEven_eq_sum_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (z : ℂ) :
    resolventPointAEven a b s n z =
      ∑ j ∈ Finset.range (n + 3), (z - (a : ℂ)) ^ j • coeffCTilde a b s n j :=
  resolventPointAEven_eq_sum a b s n
    (isUnit_polyQ_two_at_a_of_even hab hs le_rfl hEven)
    (isUnit_polyP_one_at_a_of_even hab hs le_rfl hEven) z

end ExpansionPointAEven

end Papers.arxiv_2210_00374
