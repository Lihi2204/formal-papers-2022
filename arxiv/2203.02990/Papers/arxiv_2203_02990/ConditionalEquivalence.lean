module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v1,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Variables
public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
public import Papers.arxiv_2203_02990.AliasingMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Zify

/-!
# Conditional Identity, Theorem 2 Equivalence, and Method Unification (`arxiv-2203.02990`)

Formalizes real trigonometric polynomials of bounded harmonic degree, multivariate polynomial
composition closure, the exact high-order harmonic decomposition $\tilde{f} = \mathbf{E}\hat{f} +
\mathbf{E}_1\hat{f}'$, the aliasing error formula
$\mathbf{E}^+\tilde{f} = \hat{f} + \mathbf{E}_{\mathrm{A}}\hat{f}'$, the conditional identity
$\mathbf{E}^+\tilde{f}(\tilde{\mathbf{x}}) = \hat{f}(\hat{\mathbf{x}})$ for
$M > (\phi + 1)N$, Theorem 2 (conditional equivalence between RHB and classical HB),
and the HDHB / RHB / AFT unification (Section 2.1, Fig. 1) of `arXiv:2203.02990v1`:

1. **Real trigonometric polynomials (`HarmonicBalance.IsRealTrigPolyDegLE`)**: bounded-degree
   real Fourier evaluations, bridge to `Complex.IsTrigPolyDegLE`, algebraic closure under
   constants, cosines, sines, degree monotonicity, addition, subtraction, negation, scalar
   multiplication, multiplication, powers, finite sums/products, and `MvPolynomial.eval`.
2. **Exact harmonic decomposition and aliasing error**: splitting degree-$(\phi N)$ expansions into
   `HarmonicBalance.lowHarmonicPart` ($\le N$) and `HarmonicBalance.highHarmonicPart`
   ($N + 1$ through $\phi N$), giving
   `HarmonicBalance.collocationEval_highOrder_eq_matrixVecAct` and
   `HarmonicBalance.collocationPinv_highOrder_eval_eq`.
3. **Canonical HB / RHB operators and conditional equivalence (Theorem 2)**:
   `HarmonicBalance.realFourierCoeffVec`, `HarmonicBalance.hbVectorFieldOperator`,
   `HarmonicBalance.rhbCollocationOperator`, the conditional identities
   `HarmonicBalance.conditional_identity_trigPoly`,
   `HarmonicBalance.conditional_identity_operator`,
   `HarmonicBalance.conditional_identity_mvPolynomial`, and the algebraic system equivalences
   `HarmonicBalance.conditional_equivalence_rhb_hb`,
   `HarmonicBalance.conditional_equivalence_rhb_hb_of_range`, and
   `HarmonicBalance.conditional_equivalence_mvPolynomial`.
4. **HDHB / RHB / AFT unification (Section 2.1, Fig. 1)**: collocation node counts
   `HarmonicBalance.hdhbCollocCount` ($2N + 1$), `HarmonicBalance.rhbCollocCount`
   ($(\phi + 1)N + 1$), and `HarmonicBalance.aftCollocCount` ($2\phi N + 1$), strict comparison
   $M_{\mathrm{HDHB}} < M_{\mathrm{RHB}} < M_{\mathrm{AFT}}$ for $\phi \ge 2, N \ge 1$, nonzero
   aliasing for HDHB, and vanishing aliasing for RHB and AFT.

## Main declarations

* `HarmonicBalance.IsRealTrigPolyDegLE`, `HarmonicBalance.isRealTrigPolyDegLE_def`,
  `HarmonicBalance.isRealTrigPolyDegLE_iff`, `HarmonicBalance.IsRealTrigPolyDegLE.congr`,
  `HarmonicBalance.IsRealTrigPolyDegLE.complex_isTrigPolyDegLE`,
  `HarmonicBalance.isRealTrigPolyDegLE_const`, `HarmonicBalance.isRealTrigPolyDegLE_cos`,
  `HarmonicBalance.isRealTrigPolyDegLE_sin`, `HarmonicBalance.IsRealTrigPolyDegLE.mono`,
  `HarmonicBalance.IsRealTrigPolyDegLE.add`, `HarmonicBalance.IsRealTrigPolyDegLE.sub`,
  `HarmonicBalance.IsRealTrigPolyDegLE.neg`, `HarmonicBalance.IsRealTrigPolyDegLE.smul`,
  `HarmonicBalance.IsRealTrigPolyDegLE.mul`, `HarmonicBalance.IsRealTrigPolyDegLE.pow`,
  `HarmonicBalance.isRealTrigPolyDegLE_finsetSum`,
  `HarmonicBalance.isRealTrigPolyDegLE_finsetProd`,
  `HarmonicBalance.IsRealTrigPolyDegLE.mvPolynomial_eval`.
* `HarmonicBalance.lowHarmonicPart`, `HarmonicBalance.lowHarmonicPart_def`,
  `HarmonicBalance.lowHarmonicPart_apply`, `HarmonicBalance.highHarmonicPart`,
  `HarmonicBalance.highHarmonicPart_def`, `HarmonicBalance.highHarmonicPart_apply`,
  `HarmonicBalance.collocationEval_highOrder_eq_matrixVecAct`,
  `HarmonicBalance.collocationPinv_highOrder_eval_eq`.
* `HarmonicBalance.realFourierCoeffVec`, `HarmonicBalance.realFourierCoeffVec_def`,
  `HarmonicBalance.realFourierCoeffVec_apply`,
  `HarmonicBalance.realFourierCoeffVec_fourierSeriesEval_of_le`,
  `HarmonicBalance.hbVectorFieldOperator`, `HarmonicBalance.hbVectorFieldOperator_def`,
  `HarmonicBalance.hbVectorFieldOperator_apply`,
  `HarmonicBalance.rhbCollocationOperator`, `HarmonicBalance.rhbCollocationOperator_def`,
  `HarmonicBalance.rhbCollocationOperator_apply`,
  `HarmonicBalance.conditional_identity_trigPoly`,
  `HarmonicBalance.conditional_identity_operator`,
  `HarmonicBalance.conditional_identity_mvPolynomial`,
  `HarmonicBalance.conditional_equivalence_rhb_hb`,
  `HarmonicBalance.conditional_equivalence_rhb_hb_of_range`,
  `HarmonicBalance.conditional_equivalence_mvPolynomial`.
* `HarmonicBalance.hdhbCollocCount`, `HarmonicBalance.hdhbCollocCount_def`,
  `HarmonicBalance.hdhbCollocCount_apply`, `HarmonicBalance.rhbCollocCount`,
  `HarmonicBalance.rhbCollocCount_def`, `HarmonicBalance.rhbCollocCount_apply`,
  `HarmonicBalance.aftCollocCount`, `HarmonicBalance.aftCollocCount_def`,
  `HarmonicBalance.aftCollocCount_apply`, `HarmonicBalance.hdhbCollocCount_lt_rhbCollocCount`,
  `HarmonicBalance.rhbCollocCount_lt_aftCollocCount`,
  `HarmonicBalance.aliasingMatrix_hdhb_ne_zero`, `HarmonicBalance.aliasingMatrix_rhb_eq_zero`,
  `HarmonicBalance.aliasingMatrix_aft_eq_zero`.

## Source correspondence

In `arXiv:2203.02990v1`:
* Section 2.1 (Fig. 1): `hdhbCollocCount`, `rhbCollocCount`, `aftCollocCount`,
  `hdhbCollocCount_lt_rhbCollocCount`, `rhbCollocCount_lt_aftCollocCount`,
  `aliasingMatrix_hdhb_ne_zero`, `aliasingMatrix_rhb_eq_zero`, `aliasingMatrix_aft_eq_zero`.
* Section 2.4, Theorem 2 (Conditional equivalence): `lowHarmonicPart`, `highHarmonicPart` (which
  absorbs the index display typo $\mathbf{h}_{\phi N}$ for $\mathbf{h}_{2\phi N}$ in the last entry
  of $\hat{f}'$), `collocationEval_highOrder_eq_matrixVecAct`, `collocationPinv_highOrder_eval_eq`,
  `conditional_identity_trigPoly`, `conditional_identity_operator`,
  `conditional_identity_mvPolynomial`, `conditional_equivalence_rhb_hb`,
  `conditional_equivalence_rhb_hb_of_range`, `conditional_equivalence_mvPolynomial`.
-/

@[expose] public section

namespace Papers.arxiv_2203_02990.HarmonicBalance

/-! ### 1. Real Trigonometric Polynomials and `MvPolynomial` Closure -/

section RealTrigPoly

/-- A real-valued function `g : ℝ → ℝ` is a real trigonometric polynomial of harmonic degree at
most `D` with base angular frequency `ω` if it agrees everywhere with `fourierSeriesEval ω hHat`
for some coefficient vector `hHat : Fin (2 * D + 1) → ℝ`. -/
def IsRealTrigPolyDegLE (ω : ℝ) (D : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ hHat : Fin (2 * D + 1) → ℝ, ∀ t : ℝ, g t = fourierSeriesEval ω hHat t

/-- Defining equality for `HarmonicBalance.IsRealTrigPolyDegLE`. -/
theorem isRealTrigPolyDegLE_def (ω : ℝ) (D : ℕ) (g : ℝ → ℝ) :
    IsRealTrigPolyDegLE ω D g =
      (∃ hHat : Fin (2 * D + 1) → ℝ, ∀ t : ℝ, g t = fourierSeriesEval ω hHat t) := rfl

/-- Characterization of `HarmonicBalance.IsRealTrigPolyDegLE`. -/
@[simp, grind =]
theorem isRealTrigPolyDegLE_iff (ω : ℝ) (D : ℕ) (g : ℝ → ℝ) :
    IsRealTrigPolyDegLE ω D g ↔
      ∃ hHat : Fin (2 * D + 1) → ℝ, ∀ t : ℝ, g t = fourierSeriesEval ω hHat t := Iff.rfl

/-- Pointwise congruence for `HarmonicBalance.IsRealTrigPolyDegLE`. -/
theorem IsRealTrigPolyDegLE.congr {ω : ℝ} {D : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg : IsRealTrigPolyDegLE ω D g₁) (h : ∀ t : ℝ, g₁ t = g₂ t) :
    IsRealTrigPolyDegLE ω D g₂ := by
  obtain ⟨hHat, hh⟩ := (isRealTrigPolyDegLE_iff ω D g₁).mp hg
  exact (isRealTrigPolyDegLE_iff ω D g₂).mpr ⟨hHat, fun t ↦ (h t).symm.trans (hh t)⟩

/-- Bridge from `HarmonicBalance.IsRealTrigPolyDegLE` to `Complex.IsTrigPolyDegLE`: when `ω ≠ 0`,
rescaling `θ ↦ (g (θ / ω) : ℂ)` yields a complex trigonometric polynomial of degree at most `D`. -/
theorem IsRealTrigPolyDegLE.complex_isTrigPolyDegLE {ω : ℝ} (hω : ω ≠ 0) {D : ℕ}
    {g : ℝ → ℝ} (hg : IsRealTrigPolyDegLE ω D g) :
    Complex.IsTrigPolyDegLE D (fun θ ↦ (g (θ / ω) : ℂ)) := by
  obtain ⟨hHat, hh⟩ := (isRealTrigPolyDegLE_iff ω D g).mp hg
  have hconst : Complex.IsTrigPolyDegLE D (fun _ : ℝ ↦ (hHat 0 : ℂ)) :=
    Complex.isTrigPolyDegLE_const (hHat 0 : ℂ) D
  have hsum : Complex.IsTrigPolyDegLE D
      (fun θ : ℝ ↦ ∑ n ∈ Finset.Icc 1 D,
        ((hHat (Fin.ofNat (2 * D + 1) (2 * n - 1)) : ℂ) * Complex.cos ((n : ℕ) * θ) +
          (hHat (Fin.ofNat (2 * D + 1) (2 * n)) : ℂ) * Complex.sin ((n : ℕ) * θ))) :=
    Complex.isTrigPolyDegLE_finsetSum (Finset.Icc 1 D) fun n hn ↦
      Complex.isTrigPolyDegLE_cos_sin (Finset.mem_Icc.mp hn).2 _ _
  refine (hconst.add hsum).congr fun θ ↦ ?_
  simp only [Pi.add_apply]
  rw [hh (θ / ω), fourierSeriesEval_eq_sum_Icc]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (n : ℝ) * ω * (θ / ω) = (n : ℝ) * θ := by field_simp [hω]
  rw [smul_eq_mul, smul_eq_mul, harg, mul_comm (Real.cos _), mul_comm (Real.sin _),
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  rfl

/-- Every constant real function is a real trigonometric polynomial of degree at most `D`. -/
theorem isRealTrigPolyDegLE_const (ω : ℝ) (D : ℕ) (c : ℝ) :
    IsRealTrigPolyDegLE ω D (fun _ ↦ c) := by
  refine (isRealTrigPolyDegLE_iff ω D _).mpr ⟨fun j ↦ if j.val = 0 then c else 0, fun t ↦ ?_⟩
  rw [fourierSeriesEval_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hjv]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every cosine mode `t ↦ Real.cos ((k : ℝ) * ω * t)` with `k ≤ D` has degree at most `D`. -/
theorem isRealTrigPolyDegLE_cos (ω : ℝ) {k D : ℕ} (hk : k ≤ D) :
    IsRealTrigPolyDegLE ω D (fun t ↦ Real.cos ((k : ℝ) * ω * t)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using isRealTrigPolyDegLE_const ω D 1
  · refine (isRealTrigPolyDegLE_iff ω D _).mpr
      ⟨fun j ↦ if j.val = 2 * k - 1 then 1 else 0, fun t ↦ ?_⟩
    rw [fourierSeriesEval_apply, Finset.sum_eq_single ⟨2 * k - 1, by omega⟩]
    · simp only [↓reduceIte, smul_eq_mul, mul_one]
      exact (trigMode_two_mul_sub_one ω t hk_pos hk).symm
    · intro j _ hj
      have hjv : j.val ≠ 2 * k - 1 := fun h ↦ hj (Fin.ext h)
      simp [hjv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every sine mode `t ↦ Real.sin ((k : ℝ) * ω * t)` with `k ≤ D` has degree at most `D`. -/
theorem isRealTrigPolyDegLE_sin (ω : ℝ) {k D : ℕ} (hk : k ≤ D) :
    IsRealTrigPolyDegLE ω D (fun t ↦ Real.sin ((k : ℝ) * ω * t)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using isRealTrigPolyDegLE_const ω D 0
  · refine (isRealTrigPolyDegLE_iff ω D _).mpr
      ⟨fun j ↦ if j.val = 2 * k then 1 else 0, fun t ↦ ?_⟩
    rw [fourierSeriesEval_apply, Finset.sum_eq_single ⟨2 * k, by omega⟩]
    · simp only [↓reduceIte, smul_eq_mul, mul_one]
      exact (trigMode_two_mul ω t hk_pos hk).symm
    · intro j _ hj
      have hjv : j.val ≠ 2 * k := fun h ↦ hj (Fin.ext h)
      simp [hjv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Monotonicity of `HarmonicBalance.IsRealTrigPolyDegLE` in the degree bound. -/
theorem IsRealTrigPolyDegLE.mono {ω : ℝ} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {g : ℝ → ℝ}
    (hg : IsRealTrigPolyDegLE ω D₁ g) : IsRealTrigPolyDegLE ω D₂ g := by
  obtain ⟨hHat, hh⟩ := (isRealTrigPolyDegLE_iff ω D₁ g).mp hg
  let hHat' : Fin (2 * D₂ + 1) → ℝ := fun j ↦
    if h : j.val < 2 * D₁ + 1 then hHat ⟨j.val, h⟩ else 0
  refine (isRealTrigPolyDegLE_iff ω D₂ g).mpr ⟨hHat', fun t ↦ ?_⟩
  have hsplit : 2 * D₂ + 1 = (2 * D₁ + 1) + 2 * (D₂ - D₁) := by omega
  let f : Fin (2 * D₂ + 1) → ℝ := fun j ↦ trigMode ω D₂ t j • hHat' j
  have hreidx : ∑ j : Fin (2 * D₂ + 1), f j =
      ∑ k : Fin ((2 * D₁ + 1) + 2 * (D₂ - D₁)), f (Fin.cast hsplit.symm k) := by
    refine Fintype.sum_equiv (finCongr hsplit) _ _ fun j ↦ ?_
    simp [finCongr]
  rw [hh t, fourierSeriesEval_apply, fourierSeriesEval_apply,
    show (∑ j : Fin (2 * D₂ + 1), trigMode ω D₂ t j • hHat' j) =
      ∑ j : Fin (2 * D₂ + 1), f j from rfl, hreidx]
  conv_rhs => rw [Fin.sum_univ_add]
  have htail : ∑ j : Fin (2 * (D₂ - D₁)),
      f (Fin.cast hsplit.symm (Fin.natAdd (2 * D₁ + 1) j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [f, hHat']
    have hge : ¬ (2 * D₁ + 1 + j.val < 2 * D₁ + 1) := by omega
    simp [hge]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f, hHat']
  have hlt : j.val < 2 * D₁ + 1 := j.isLt
  simp only [Fin.val_cast, Fin.val_castAdd, hlt, ↓reduceDIte, Fin.eta]
  refine congrArg₂ (· • ·) ?_ rfl
  simp only [trigMode_apply, Fin.val_cast, Fin.val_castAdd]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under addition. -/
theorem IsRealTrigPolyDegLE.add {ω : ℝ} {D : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsRealTrigPolyDegLE ω D g₁) (hg₂ : IsRealTrigPolyDegLE ω D g₂) :
    IsRealTrigPolyDegLE ω D (g₁ + g₂) := by
  obtain ⟨h₁, hh₁⟩ := (isRealTrigPolyDegLE_iff ω D g₁).mp hg₁
  obtain ⟨h₂, hh₂⟩ := (isRealTrigPolyDegLE_iff ω D g₂).mp hg₂
  refine (isRealTrigPolyDegLE_iff ω D (g₁ + g₂)).mpr ⟨h₁ + h₂, fun t ↦ ?_⟩
  rw [Pi.add_apply, hh₁ t, hh₂ t, fourierSeriesEval_add]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under scalar multiplication. -/
theorem IsRealTrigPolyDegLE.smul {ω : ℝ} (c : ℝ) {D : ℕ} {g : ℝ → ℝ}
    (hg : IsRealTrigPolyDegLE ω D g) : IsRealTrigPolyDegLE ω D (c • g) := by
  obtain ⟨h, hh⟩ := (isRealTrigPolyDegLE_iff ω D g).mp hg
  refine (isRealTrigPolyDegLE_iff ω D (c • g)).mpr ⟨c • h, fun t ↦ ?_⟩
  rw [Pi.smul_apply, hh t, fourierSeriesEval_smul]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under negation. -/
theorem IsRealTrigPolyDegLE.neg {ω : ℝ} {D : ℕ} {g : ℝ → ℝ}
    (hg : IsRealTrigPolyDegLE ω D g) : IsRealTrigPolyDegLE ω D (-g) :=
  (hg.smul (-1)).congr fun t ↦ by simp

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under subtraction. -/
theorem IsRealTrigPolyDegLE.sub {ω : ℝ} {D : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsRealTrigPolyDegLE ω D g₁) (hg₂ : IsRealTrigPolyDegLE ω D g₂) :
    IsRealTrigPolyDegLE ω D (g₁ - g₂) :=
  (hg₁.add hg₂.neg).congr fun t ↦ by simp [sub_eq_add_neg]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under finite sums. -/
theorem isRealTrigPolyDegLE_finsetSum {ι : Type*} (s : Finset ι) {ω : ℝ} {D : ℕ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, IsRealTrigPolyDegLE ω D (F i)) :
    IsRealTrigPolyDegLE ω D (fun t ↦ ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isRealTrigPolyDegLE_const ω D 0).congr fun _ ↦ Finset.sum_empty.symm
  | insert i s hi ih =>
    exact ((hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))).congr fun _ ↦ by
        simp [Finset.sum_insert hi]

private lemma isRealTrigPolyDegLE_term_mul {ω : ℝ} {D₁ D₂ j k : ℕ} (hj : j ≤ D₁) (hk : k ≤ D₂)
    (aj bj ak bk : ℝ) :
    IsRealTrigPolyDegLE ω (D₁ + D₂)
      (fun t ↦ (aj * Real.cos ((j : ℝ) * ω * t) + bj * Real.sin ((j : ℝ) * ω * t)) *
        (ak * Real.cos ((k : ℝ) * ω * t) + bk * Real.sin ((k : ℝ) * ω * t))) := by
  wlog hjk : k ≤ j generalizing D₁ D₂ j k aj bj ak bk
  · exact (Nat.add_comm D₂ D₁ ▸ this hk hj ak bk aj bj (by omega)).congr fun _ ↦ mul_comm _ _
  have hplus :=
    ((isRealTrigPolyDegLE_cos ω (Nat.add_le_add hj hk)).smul ((aj * ak - bj * bk) / 2)).add
      ((isRealTrigPolyDegLE_sin ω (Nat.add_le_add hj hk)).smul ((aj * bk + bj * ak) / 2))
  have hminus :=
    ((isRealTrigPolyDegLE_cos ω (by omega : j - k ≤ D₁ + D₂)).smul ((aj * ak + bj * bk) / 2)).add
      ((isRealTrigPolyDegLE_sin ω (by omega : j - k ≤ D₁ + D₂)).smul ((bj * ak - aj * bk) / 2))
  refine (hplus.add hminus).congr fun t ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ((j + k : ℕ) : ℝ) * ω * t = (j : ℝ) * ω * t + (k : ℝ) * ω * t by push_cast; ring,
    show ((j - k : ℕ) : ℝ) * ω * t = (j : ℝ) * ω * t - (k : ℝ) * ω * t by
      rw [Nat.cast_sub hjk]; ring,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  ring

private lemma fourierSeriesEval_eq_sum_range (ω : ℝ) {D : ℕ} (hHat : Fin (2 * D + 1) → ℝ)
    (t : ℝ) :
    fourierSeriesEval ω hHat t =
      ∑ k ∈ Finset.range (D + 1),
        ((if k = 0 then hHat 0 else hHat (Fin.ofNat (2 * D + 1) (2 * k - 1))) *
            Real.cos ((k : ℝ) * ω * t) +
          (if k = 0 then 0 else hHat (Fin.ofNat (2 * D + 1) (2 * k))) *
            Real.sin ((k : ℝ) * ω * t)) := by
  rw [fourierSeriesEval_eq_sum_Icc, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero,
    ↓reduceIte, Nat.succ_ne_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro m hm
    refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, ?_⟩
    omega
  · intro n hn
    have hn₁ := (Finset.mem_Icc.mp hn).1
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc, smul_eq_mul, smul_eq_mul, mul_comm (Real.cos _), mul_comm (Real.sin _)]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under pointwise multiplication, with degrees
adding: `D₁ + D₂`. -/
theorem IsRealTrigPolyDegLE.mul {ω : ℝ} {D₁ D₂ : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsRealTrigPolyDegLE ω D₁ g₁) (hg₂ : IsRealTrigPolyDegLE ω D₂ g₂) :
    IsRealTrigPolyDegLE ω (D₁ + D₂) (g₁ * g₂) := by
  obtain ⟨h₁, hh₁⟩ := (isRealTrigPolyDegLE_iff ω D₁ g₁).mp hg₁
  obtain ⟨h₂, hh₂⟩ := (isRealTrigPolyDegLE_iff ω D₂ g₂).mp hg₂
  let a₁ : ℕ → ℝ := fun k ↦ if k = 0 then h₁ 0 else h₁ (Fin.ofNat (2 * D₁ + 1) (2 * k - 1))
  let b₁ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else h₁ (Fin.ofNat (2 * D₁ + 1) (2 * k))
  let a₂ : ℕ → ℝ := fun k ↦ if k = 0 then h₂ 0 else h₂ (Fin.ofNat (2 * D₂ + 1) (2 * k - 1))
  let b₂ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else h₂ (Fin.ofNat (2 * D₂ + 1) (2 * k))
  refine (isRealTrigPolyDegLE_finsetSum (Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1))
    (F := fun jk t ↦
      (a₁ jk.1 * Real.cos ((jk.1 : ℝ) * ω * t) + b₁ jk.1 * Real.sin ((jk.1 : ℝ) * ω * t)) *
        (a₂ jk.2 * Real.cos ((jk.2 : ℝ) * ω * t) + b₂ jk.2 * Real.sin ((jk.2 : ℝ) * ω * t)))
    fun jk hjk ↦ ?_).congr fun t ↦ ?_
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
    exact isRealTrigPolyDegLE_term_mul (Nat.lt_succ_iff.mp hjk.1) (Nat.lt_succ_iff.mp hjk.2)
      _ _ _ _
  · rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← fourierSeriesEval_eq_sum_range ω h₁ t,
      ← fourierSeriesEval_eq_sum_range ω h₂ t, ← hh₁ t, ← hh₂ t, Pi.mul_apply]

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under natural-number powers. -/
theorem IsRealTrigPolyDegLE.pow {ω : ℝ} {D : ℕ} {g : ℝ → ℝ}
    (hg : IsRealTrigPolyDegLE ω D g) (n : ℕ) :
    IsRealTrigPolyDegLE ω (n * D) (g ^ n) := by
  induction n with
  | zero => rw [Nat.zero_mul, pow_zero]; exact isRealTrigPolyDegLE_const ω 0 1
  | succ n ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hg

/-- Closure of `HarmonicBalance.IsRealTrigPolyDegLE` under finite products. -/
theorem isRealTrigPolyDegLE_finsetProd {ι : Type*} (s : Finset ι) {ω : ℝ} {D : ι → ℕ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, IsRealTrigPolyDegLE ω (D i) (F i)) :
    IsRealTrigPolyDegLE ω (∑ i ∈ s, D i) (fun t ↦ ∏ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (isRealTrigPolyDegLE_const ω 0 1).congr fun _ ↦ Finset.prod_empty.symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))).congr fun _ ↦ by
        simp [Finset.prod_insert hi]

/-- Multivariate polynomial evaluation closure: if every variable occurring in `p` is evaluated at a
real trigonometric polynomial of degree at most `N`, then `t ↦ MvPolynomial.eval (fun s ↦ x s t) p`
is a real trigonometric polynomial of degree at most `p.totalDegree * N`. -/
theorem IsRealTrigPolyDegLE.mvPolynomial_eval {σ : Type*} {ω : ℝ} {N : ℕ}
    (p : MvPolynomial σ ℝ) (x : σ → ℝ → ℝ)
    (hx : ∀ s ∈ p.vars, IsRealTrigPolyDegLE ω N (x s)) :
    IsRealTrigPolyDegLE ω (p.totalDegree * N) (fun t ↦ MvPolynomial.eval (fun s ↦ x s t) p) := by
  have hev : ∀ t : ℝ, MvPolynomial.eval (fun s ↦ x s t) p =
      ∑ v ∈ p.support, p.coeff v * ∏ s ∈ v.support, (x s t) ^ (v s) := fun t ↦ by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
  refine (isRealTrigPolyDegLE_finsetSum p.support fun v hv ↦ ?_).congr fun t ↦ (hev t).symm
  have hprod : IsRealTrigPolyDegLE ω (∑ s ∈ v.support, v s * N)
      (fun t ↦ ∏ s ∈ v.support, (x s t) ^ (v s)) :=
    isRealTrigPolyDegLE_finsetProd v.support fun s hs ↦
      (hx s (MvPolynomial.support_subset_vars_of_mem_support hv hs)).pow (v s)
  have hdeg : ∑ s ∈ v.support, v s * N ≤ p.totalDegree * N := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right N (MvPolynomial.le_totalDegree hv)
  exact (hprod.mono hdeg).smul (p.coeff v)

end RealTrigPoly

/-! ### 2. Exact Harmonic Decomposition and Aliasing Error Formula -/

section HarmonicDecomposition

/-- Low-harmonic slice (`0 ≤ j ≤ 2N`, corresponding to harmonics `0` through `N`) of a full
degree-$(\phi N)$ Fourier coefficient vector (`1 ≤ φ`). -/
def lowHarmonicPart {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) : Fin (2 * N + 1) → E :=
  fun j ↦ hFull ⟨j.val, by nlinarith [j.isLt]⟩

/-- Defining equality for `HarmonicBalance.lowHarmonicPart`. -/
theorem lowHarmonicPart_def {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) :
    lowHarmonicPart hφ hFull = fun j ↦ hFull ⟨j.val, by nlinarith [j.isLt]⟩ := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.lowHarmonicPart`. -/
@[simp, grind =]
theorem lowHarmonicPart_apply {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) (j : Fin (2 * N + 1)) :
    lowHarmonicPart hφ hFull j = hFull ⟨j.val, by nlinarith [j.isLt]⟩ := rfl

/-- High-harmonic slice (indices `2N + 1` through `2φN`, corresponding to harmonics `N + 1` through
`φN`) of a full degree-$(\phi N)$ Fourier coefficient vector (`1 ≤ φ`). -/
def highHarmonicPart {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) : Fin (2 * (φ - 1) * N) → E :=
  fun j ↦ hFull ⟨2 * N + 1 + j.val, by
    have h1 : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
    have h2 : (φ - 1) * N + N = φ * N := by
      zify [hφ]
      ring
    omega⟩

/-- Defining equality for `HarmonicBalance.highHarmonicPart`. -/
theorem highHarmonicPart_def {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) :
    highHarmonicPart hφ hFull = fun j ↦ hFull ⟨2 * N + 1 + j.val, by
      have h1 : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
      have h2 : (φ - 1) * N + N = φ * N := by
        zify [hφ]
        ring
      omega⟩ := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.highHarmonicPart`. -/
@[simp, grind =]
theorem highHarmonicPart_apply {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) (j : Fin (2 * (φ - 1) * N)) :
    highHarmonicPart hφ hFull j = hFull ⟨2 * N + 1 + j.val, by
      have h1 : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
      have h2 : (φ - 1) * N + N = φ * N := by
        zify [hφ]
        ring
      omega⟩ := rfl

/-- **Exact harmonic decomposition** $\tilde{f} = \mathbf{E}\hat{f} + \mathbf{E}_1\hat{f}'$: for
`ω ≠ 0` and `1 ≤ φ`, evaluating a degree-$(\phi N)$ Fourier expansion at the `M` uniform
collocation nodes splits into the low-order collocation term `collocationMatrix M N * low` and the
higher-harmonic term `higherHarmonicMatrix M N φ * high`. -/
theorem collocationEval_highOrder_eq_matrixVecAct {ω : ℝ} (hω : ω ≠ 0) (M N : ℕ) {φ : ℕ}
    (hφ : 1 ≤ φ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hFull : Fin (2 * (φ * N) + 1) → E) :
    (fun m ↦ fourierSeriesEval ω hFull (collocationNode ω M m)) =
      matrixVecAct (collocationMatrix M N) (lowHarmonicPart hφ hFull) +
        matrixVecAct (higherHarmonicMatrix M N φ) (highHarmonicPart hφ hFull) := by
  have hsplit : 2 * (φ * N) + 1 = (2 * N + 1) + 2 * (φ - 1) * N := by
    have hmul : (φ - 1) * N + N = φ * N := by
      zify [hφ]
      ring
    linarith [mul_assoc 2 (φ - 1) N]
  rw [← collocationEval_eq_matrixVecAct hω M (lowHarmonicPart hφ hFull)]
  ext m
  rw [Pi.add_apply, fourierSeriesEval_apply, fourierSeriesEval_apply, matrixVecAct_apply]
  let g : Fin (2 * (φ * N) + 1) → E :=
    fun j ↦ trigMode ω (φ * N) (collocationNode ω M m) j • hFull j
  have hreidx : ∑ j : Fin (2 * (φ * N) + 1), g j =
      ∑ k : Fin ((2 * N + 1) + 2 * (φ - 1) * N), g (Fin.cast hsplit.symm k) := by
    refine Fintype.sum_equiv (finCongr hsplit) _ _ fun j ↦ ?_
    simp [finCongr]
  rw [show (∑ j : Fin (2 * (φ * N) + 1),
      trigMode ω (φ * N) (collocationNode ω M m) j • hFull j) =
      ∑ j : Fin (2 * (φ * N) + 1), g j from rfl, hreidx, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [lowHarmonicPart_apply]
    refine congrArg₂ (· • ·) ?_ rfl
    simp only [trigMode_apply, Fin.val_cast, Fin.val_castAdd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [highHarmonicPart_apply, higherHarmonicMatrix_eq_trig_node hω M N φ m j]
    refine congrArg₂ (· • ·) ?_ rfl
    simp only [trigMode_apply, Fin.val_cast, Fin.val_natAdd]
    have hne : 2 * N + 1 + j.val ≠ 0 := by omega
    have hpar : (2 * N + 1 + j.val) % 2 = 1 ↔ j.val % 2 = 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hj : j.val % 2 = 0
    · have hmod : (2 * N + 1 + j.val) % 2 = 1 := hpar.mpr hj
      have hdiv : (2 * N + 1 + j.val + 1) / 2 = N + 1 + j.val / 2 := by omega
      simp [hj, hmod, hdiv]
    · have hmod : (2 * N + 1 + j.val) % 2 ≠ 1 := fun h ↦ hj (hpar.mp h)
      have hdiv : (2 * N + 1 + j.val) / 2 = N + 1 + j.val / 2 := by omega
      simp [hj, hmod, hdiv]

/-- **Aliasing error formula**: when `ω ≠ 0`, `1 ≤ φ`, and `2 * N + 1 ≤ M`, applying the
pseudoinverse `collocationPinv M N` to the collocation evaluations of a degree-$(\phi N)$ Fourier
series recovers
`lowHarmonicPart hφ hFull + matrixVecAct (aliasingMatrix M N φ) (highHarmonicPart hφ hFull)`. -/
theorem collocationPinv_highOrder_eval_eq {ω : ℝ} (hω : ω ≠ 0) {M N φ : ℕ}
    (hφ : 1 ≤ φ) (hMN : 2 * N + 1 ≤ M) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hFull : Fin (2 * (φ * N) + 1) → E) :
    matrixVecAct (collocationPinv M N)
        (fun m ↦ fourierSeriesEval ω hFull (collocationNode ω M m)) =
      lowHarmonicPart hφ hFull +
        matrixVecAct (aliasingMatrix M N φ) (highHarmonicPart hφ hFull) := by
  rw [collocationEval_highOrder_eq_matrixVecAct hω M N hφ hFull, matrixVecAct_add,
    matrixVecAct_collocationPinv_collocationMatrix hMN, ← matrixVecAct_mul, ← aliasingMatrix_def]

end HarmonicDecomposition

/-! ### 3. Canonical HB / RHB Operators, Conditional Identity, and Theorem 2 Equivalence -/

section ConditionalEquivalence

/-- The `(2N + 1)`-component real Euler--Fourier coefficient vector `[a₀/2, a₁, b₁, ..., a_N, b_N]`
of a function `g : ℝ → ℝ` over one period `2 * π / ω`. -/
noncomputable def realFourierCoeffVec (ω : ℝ) (N : ℕ) (g : ℝ → ℝ) (j : Fin (2 * N + 1)) : ℝ :=
  if j.val = 0 then FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g 0 / 2
  else if j.val % 2 = 1 then
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g ((j.val + 1) / 2)
  else FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) g (j.val / 2)

/-- Defining equality for `HarmonicBalance.realFourierCoeffVec`. -/
theorem realFourierCoeffVec_def (ω : ℝ) (N : ℕ) (g : ℝ → ℝ) :
    realFourierCoeffVec ω N g = fun j : Fin (2 * N + 1) ↦
      if j.val = 0 then FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g 0 / 2
      else if j.val % 2 = 1 then
        FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g ((j.val + 1) / 2)
      else FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) g (j.val / 2) := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.realFourierCoeffVec`. -/
@[simp, grind =]
theorem realFourierCoeffVec_apply (ω : ℝ) (N : ℕ) (g : ℝ → ℝ) (j : Fin (2 * N + 1)) :
    realFourierCoeffVec ω N g j =
      if j.val = 0 then FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g 0 / 2
      else if j.val % 2 = 1 then
        FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) g ((j.val + 1) / 2)
      else FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) g (j.val / 2) := rfl

/-- Extracting the first `2N + 1` real Fourier coefficients of a degree-`D` Fourier series
(`N ≤ D`, `ω ≠ 0`) recovers the corresponding prefix of `hFull`. -/
theorem realFourierCoeffVec_fourierSeriesEval_of_le {ω : ℝ} (hω : ω ≠ 0) {N D : ℕ}
    (hND : N ≤ D) (hFull : Fin (2 * D + 1) → ℝ) (j : Fin (2 * N + 1)) :
    realFourierCoeffVec ω N (fourierSeriesEval ω hFull) j = hFull ⟨j.val, by omega⟩ := by
  rw [realFourierCoeffVec_apply]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    rw [realFourierCosCoeff_fourierSeriesEval_zero hω hFull]
    have hz : (⟨0, by omega⟩ : Fin (2 * D + 1)) = 0 := rfl
    rw [hz]
    ring
  · by_cases hmod : j.val % 2 = 1
    · simp only [h0, hmod, ↓reduceIte]
      have hk₁ : 1 ≤ (j.val + 1) / 2 := by omega
      have hk₂ : (j.val + 1) / 2 ≤ D := by have := j.isLt; omega
      rw [realFourierCosCoeff_fourierSeriesEval_pos hω hFull hk₁ hk₂]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · simp only [h0, hmod, ↓reduceIte]
      have hk₁ : 1 ≤ j.val / 2 := by omega
      have hk₂ : j.val / 2 ≤ D := by have := j.isLt; omega
      rw [realFourierSinCoeff_fourierSeriesEval_pos hω hFull hk₁ hk₂]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Canonical frequency-domain HB vector-field operator `f̂(x̂)` assigning to `x̂` the truncated
real Euler--Fourier coefficients of `t ↦ f t (fourierSeriesEval ω xHat t)`. -/
noncomputable def hbVectorFieldOperator (ω : ℝ) (N d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xHat : Fin (2 * N + 1) → (Fin d → ℝ)) :
    Fin (2 * N + 1) → (Fin d → ℝ) :=
  fun j i ↦ realFourierCoeffVec ω N (fun t ↦ f t (fourierSeriesEval ω xHat t) i) j

/-- Defining equality for `HarmonicBalance.hbVectorFieldOperator`. -/
theorem hbVectorFieldOperator_def (ω : ℝ) (N d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xHat : Fin (2 * N + 1) → (Fin d → ℝ)) :
    hbVectorFieldOperator ω N d f xHat =
      fun j i ↦ realFourierCoeffVec ω N (fun t ↦ f t (fourierSeriesEval ω xHat t) i) j := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.hbVectorFieldOperator`. -/
@[simp, grind =]
theorem hbVectorFieldOperator_apply (ω : ℝ) (N d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xHat : Fin (2 * N + 1) → (Fin d → ℝ))
    (j : Fin (2 * N + 1)) (i : Fin d) :
    hbVectorFieldOperator ω N d f xHat j i =
      realFourierCoeffVec ω N (fun t ↦ f t (fourierSeriesEval ω xHat t) i) j := rfl

/-- Canonical time-domain RHB collocation operator `f̃(x̃)` evaluating the nonautonomous vector
field `f` at the `M` uniform temporal collocation nodes `collocationNode ω M m`. -/
noncomputable def rhbCollocationOperator (ω : ℝ) (M d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xTilde : Fin M → (Fin d → ℝ)) :
    Fin M → (Fin d → ℝ) :=
  fun m ↦ f (collocationNode ω M m) (xTilde m)

/-- Defining equality for `HarmonicBalance.rhbCollocationOperator`. -/
theorem rhbCollocationOperator_def (ω : ℝ) (M d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xTilde : Fin M → (Fin d → ℝ)) :
    rhbCollocationOperator ω M d f xTilde =
      fun m ↦ f (collocationNode ω M m) (xTilde m) := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.rhbCollocationOperator`. -/
@[simp, grind =]
theorem rhbCollocationOperator_apply (ω : ℝ) (M d : ℕ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xTilde : Fin M → (Fin d → ℝ)) (m : Fin M) :
    rhbCollocationOperator ω M d f xTilde m = f (collocationNode ω M m) (xTilde m) := rfl

private lemma matrixVecAct_pi_apply {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → Fin d → ℝ) (j : Fin m) (i : Fin d) :
    matrixVecAct A v j i = matrixVecAct A (fun k ↦ v k i) j := by
  simp only [matrixVecAct_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma fourierSeriesEval_pi_apply (ω : ℝ) {N d : ℕ}
    (xHat : Fin (2 * N + 1) → Fin d → ℝ) (t : ℝ) (i : Fin d) :
    fourierSeriesEval ω xHat t i = fourierSeriesEval ω (fun j ↦ xHat j i) t := by
  simp only [fourierSeriesEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Conditional identity for trigonometric polynomials**: when `ω ≠ 0`, `1 ≤ φ`, and
`(φ + 1) * N < M`, applying `collocationPinv M N` to the collocation samples of any
degree-$(\phi N)$ trigonometric polynomial `g : ℝ → Fin d → ℝ` recovers its exact truncated
real Fourier coefficient vector. -/
theorem conditional_identity_trigPoly {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M) (g : ℝ → Fin d → ℝ)
    (hg : ∀ i : Fin d, IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ g t i)) :
    matrixVecAct (collocationPinv M N) (fun m ↦ g (collocationNode ω M m)) =
      fun j i ↦ realFourierCoeffVec ω N (fun t ↦ g t i) j := by
  have hMN : 2 * N + 1 ≤ M := by nlinarith
  have hEA : aliasingMatrix M N φ = 0 := aliasingMatrix_eq_zero_of_lt hM
  ext j i
  obtain ⟨hFull, hhFull⟩ := (isRealTrigPolyDegLE_iff ω (φ * N) (fun t ↦ g t i)).mp (hg i)
  have hfun_g : (fun t ↦ g t i) = fourierSeriesEval ω hFull := funext hhFull
  have hcol : matrixVecAct (collocationPinv M N) (fun m ↦ g (collocationNode ω M m)) j i =
      matrixVecAct (collocationPinv M N)
        (fun m ↦ fourierSeriesEval ω hFull (collocationNode ω M m)) j := by
    rw [matrixVecAct_pi_apply]
    congr 1
    ext m
    exact hhFull (collocationNode ω M m)
  rw [hcol, collocationPinv_highOrder_eval_eq hω hφ hMN hFull, hEA]
  simp only [Pi.add_apply, matrixVecAct_apply, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, lowHarmonicPart_apply]
  rw [hfun_g, realFourierCoeffVec_fourierSeriesEval_of_le hω (Nat.le_mul_of_pos_left N hφ) hFull j]

/-- **Conditional identity $\mathbf{E}^+\tilde{f}(\tilde{\mathbf{x}}) = \hat{f}(\hat{\mathbf{x}})$**
for general vector fields along `xTilde = matrixVecAct (collocationMatrix M N) xHat` whenever
`t ↦ f t (fourierSeriesEval ω xHat t) i` has trigonometric degree at most `φ * N` and
`(φ + 1) * N < M`. -/
theorem conditional_identity_operator {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xHat : Fin (2 * N + 1) → (Fin d → ℝ))
    (hdeg : ∀ i : Fin d,
      IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ f t (fourierSeriesEval ω xHat t) i)) :
    matrixVecAct (collocationPinv M N)
        (rhbCollocationOperator ω M d f (matrixVecAct (collocationMatrix M N) xHat)) =
      hbVectorFieldOperator ω N d f xHat := by
  have hrhs : rhbCollocationOperator ω M d f (matrixVecAct (collocationMatrix M N) xHat) =
      fun m ↦ f (collocationNode ω M m) (fourierSeriesEval ω xHat (collocationNode ω M m)) := by
    ext m i
    rw [rhbCollocationOperator_apply, ← collocationEval_eq_matrixVecAct hω M xHat]
  rw [hrhs, conditional_identity_trigPoly hω hφ hM (fun t ↦ f t (fourierSeriesEval ω xHat t)) hdeg]
  rfl

private lemma isRealTrigPolyDegLE_mvPolynomial_add_forcing {ω : ℝ} {N φ d : ℕ}
    (p : Fin d → MvPolynomial (Fin d) ℝ) (hp : ∀ i : Fin d, (p i).totalDegree ≤ φ)
    (forcing : ℝ → Fin d → ℝ)
    (hforcing : ∀ i : Fin d, IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ forcing t i))
    (xHat : Fin (2 * N + 1) → (Fin d → ℝ)) (i : Fin d) :
    IsRealTrigPolyDegLE ω (φ * N)
      (fun t ↦ MvPolynomial.eval (fourierSeriesEval ω xHat t) (p i) + forcing t i) := by
  have hx : ∀ s ∈ (p i).vars,
      IsRealTrigPolyDegLE ω N (fun t ↦ fourierSeriesEval ω xHat t s) := fun s _ ↦
    (isRealTrigPolyDegLE_iff ω N _).mpr
      ⟨fun j ↦ xHat j s, fun t ↦ fourierSeriesEval_pi_apply ω xHat t s⟩
  have hpoly : IsRealTrigPolyDegLE ω (φ * N)
      (fun t ↦ MvPolynomial.eval (fourierSeriesEval ω xHat t) (p i)) :=
    (IsRealTrigPolyDegLE.mvPolynomial_eval (p i) (fun s t ↦ fourierSeriesEval ω xHat t s) hx).mono
      (Nat.mul_le_mul_right N (hp i))
  exact (hpoly.add (hforcing i)).congr fun _ ↦ rfl

/-- **Conditional identity for polynomial-nonlinearity dynamical systems**: for a polynomial
vector field `p` of total degree at most `φ` (`1 ≤ φ`) plus periodic forcing of harmonic degree at
most `φ * N`, the collocation-projected operator equals the exact frequency-domain HB operator
whenever `(φ + 1) * N < M` and `ω ≠ 0`. -/
theorem conditional_identity_mvPolynomial {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M)
    (p : Fin d → MvPolynomial (Fin d) ℝ) (hp : ∀ i : Fin d, (p i).totalDegree ≤ φ)
    (forcing : ℝ → Fin d → ℝ)
    (hforcing : ∀ i : Fin d, IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ forcing t i))
    (xHat : Fin (2 * N + 1) → (Fin d → ℝ)) :
    matrixVecAct (collocationPinv M N)
        (rhbCollocationOperator ω M d
          (fun t u i ↦ MvPolynomial.eval u (p i) + forcing t i)
          (matrixVecAct (collocationMatrix M N) xHat)) =
      hbVectorFieldOperator ω N d
        (fun t u i ↦ MvPolynomial.eval u (p i) + forcing t i) xHat :=
  conditional_identity_operator hω hφ hM _ xHat
    (isRealTrigPolyDegLE_mvPolynomial_add_forcing p hp forcing hforcing xHat)

/-- **Conditional equivalence of RHB and HB**: when `ω ≠ 0`, `1 ≤ φ`, `(φ + 1) * N < M`, and the
vector field evaluated on `fourierSeriesEval ω xHat` has trigonometric degree at most `φ * N`, the
RHB algebraic system at `x̃ = E x̂` is equivalent to the classical HB algebraic system at `x̂`. -/
theorem conditional_equivalence_rhb_hb {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xHat : Fin (2 * N + 1) → (Fin d → ℝ))
    (hdeg : ∀ i : Fin d,
      IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ f t (fourierSeriesEval ω xHat t) i)) :
    IsRHBAlgebraicSol ω M N (rhbCollocationOperator ω M d f)
        (matrixVecAct (collocationMatrix M N) xHat) ↔
      IsHBAlgebraicSol ω (hbVectorFieldOperator ω N d f) xHat := by
  have hMN : 2 * N + 1 ≤ M := by nlinarith
  rw [isRHBAlgebraicSol_collocationMatrix_iff ω hMN (rhbCollocationOperator ω M d f) xHat,
    conditional_identity_operator hω hφ hM f xHat hdeg, isHBAlgebraicSol_iff]

/-- Range-projected conditional equivalence of RHB and HB: for any collocation state `x̃` lying in
the column space of `E` (`x̃ = E (E⁺ x̃)`), the RHB algebraic system at `x̃` is equivalent to the
classical HB algebraic system at `x̂ = E⁺ x̃` whenever `(φ + 1) * N < M`, `1 ≤ φ`, `ω ≠ 0`, and
`f` produces harmonics of degree at most `φ * N`. -/
theorem conditional_equivalence_rhb_hb_of_range {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (xTilde : Fin M → (Fin d → ℝ))
    (hx : xTilde =
      matrixVecAct (collocationMatrix M N) (matrixVecAct (collocationPinv M N) xTilde))
    (hdeg : ∀ i : Fin d,
      IsRealTrigPolyDegLE ω (φ * N)
        (fun t ↦ f t (fourierSeriesEval ω (matrixVecAct (collocationPinv M N) xTilde) t) i)) :
    IsRHBAlgebraicSol ω M N (rhbCollocationOperator ω M d f) xTilde ↔
      IsHBAlgebraicSol ω (hbVectorFieldOperator ω N d f)
        (matrixVecAct (collocationPinv M N) xTilde) := by
  conv_lhs => rw [hx]
  exact conditional_equivalence_rhb_hb hω hφ hM f _ hdeg

/-- **Conditional equivalence of RHB and HB for polynomial systems**: automatic specialization of
`HarmonicBalance.conditional_equivalence_rhb_hb` when the vector field is a multivariate polynomial
of total degree at most `φ` (`1 ≤ φ`) plus periodic forcing of harmonic degree at most `φ * N`. -/
theorem conditional_equivalence_mvPolynomial {ω : ℝ} (hω : ω ≠ 0) {M N φ d : ℕ}
    (hφ : 1 ≤ φ) (hM : (φ + 1) * N < M)
    (p : Fin d → MvPolynomial (Fin d) ℝ) (hp : ∀ i : Fin d, (p i).totalDegree ≤ φ)
    (forcing : ℝ → Fin d → ℝ)
    (hforcing : ∀ i : Fin d, IsRealTrigPolyDegLE ω (φ * N) (fun t ↦ forcing t i))
    (xHat : Fin (2 * N + 1) → (Fin d → ℝ)) :
    IsRHBAlgebraicSol ω M N
        (rhbCollocationOperator ω M d (fun t u i ↦ MvPolynomial.eval u (p i) + forcing t i))
        (matrixVecAct (collocationMatrix M N) xHat) ↔
      IsHBAlgebraicSol ω
        (hbVectorFieldOperator ω N d (fun t u i ↦ MvPolynomial.eval u (p i) + forcing t i))
        xHat :=
  conditional_equivalence_rhb_hb hω hφ hM _ xHat
    (isRealTrigPolyDegLE_mvPolynomial_add_forcing p hp forcing hforcing xHat)

end ConditionalEquivalence

/-! ### 4. HDHB / RHB / AFT Method Unification (Section 2.1, Fig. 1) -/

section MethodUnification

/-- Collocation point count `M_HDHB = 2N + 1` of the high-dimensional harmonic balance (HDHB)
method. -/
def hdhbCollocCount (N : ℕ) : ℕ := 2 * N + 1

/-- Defining equality for `HarmonicBalance.hdhbCollocCount`. -/
theorem hdhbCollocCount_def : hdhbCollocCount = fun N : ℕ ↦ 2 * N + 1 := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.hdhbCollocCount`. -/
@[simp, grind =]
theorem hdhbCollocCount_apply (N : ℕ) : hdhbCollocCount N = 2 * N + 1 := rfl

/-- Optimal dealiasing collocation point count `M_RHB = (φ + 1)N + 1` of the reconstruction
harmonic balance (RHB) method. -/
def rhbCollocCount (φ N : ℕ) : ℕ := (φ + 1) * N + 1

/-- Defining equality for `HarmonicBalance.rhbCollocCount`. -/
theorem rhbCollocCount_def (φ : ℕ) : rhbCollocCount φ = fun N : ℕ ↦ (φ + 1) * N + 1 := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.rhbCollocCount`. -/
@[simp, grind =]
theorem rhbCollocCount_apply (φ N : ℕ) : rhbCollocCount φ N = (φ + 1) * N + 1 := rfl

/-- Nyquist-rate collocation point count `M_AFT = 2φN + 1` of the alternating frequency-time (AFT)
harmonic balance method. -/
def aftCollocCount (φ N : ℕ) : ℕ := 2 * φ * N + 1

/-- Defining equality for `HarmonicBalance.aftCollocCount`. -/
theorem aftCollocCount_def (φ : ℕ) : aftCollocCount φ = fun N : ℕ ↦ 2 * φ * N + 1 := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.aftCollocCount`. -/
@[simp, grind =]
theorem aftCollocCount_apply (φ N : ℕ) : aftCollocCount φ N = 2 * φ * N + 1 := rfl

/-- For nonlinear problems (`2 ≤ φ`) and positive truncation order (`1 ≤ N`), the HDHB sample count
is strictly less than the RHB dealiasing threshold count. -/
theorem hdhbCollocCount_lt_rhbCollocCount {φ N : ℕ} (hφ : 2 ≤ φ) (hN : 1 ≤ N) :
    hdhbCollocCount N < rhbCollocCount φ N := by
  rw [hdhbCollocCount_apply, rhbCollocCount_apply]
  have hmul : 2 * N < (φ + 1) * N := Nat.mul_lt_mul_of_pos_right (by omega) hN
  omega

/-- For nonlinear problems (`2 ≤ φ`) and positive truncation order (`1 ≤ N`), the RHB sample count
is strictly smaller than the classical AFT sampling rate. -/
theorem rhbCollocCount_lt_aftCollocCount {φ N : ℕ} (hφ : 2 ≤ φ) (hN : 1 ≤ N) :
    rhbCollocCount φ N < aftCollocCount φ N := by
  rw [rhbCollocCount_apply, aftCollocCount_apply]
  have hmul : (φ + 1) * N < 2 * φ * N :=
    Nat.mul_lt_mul_of_pos_right (by omega : φ + 1 < 2 * φ) hN
  omega

/-- For nonlinear problems (`2 ≤ φ`) and positive truncation order (`1 ≤ N`), the HDHB method
suffers nonzero aliasing: `aliasingMatrix (hdhbCollocCount N) N φ ≠ 0`. -/
theorem aliasingMatrix_hdhb_ne_zero {φ N : ℕ} (hφ : 2 ≤ φ) (hN : 1 ≤ N) :
    aliasingMatrix (hdhbCollocCount N) N φ ≠ 0 := by
  rw [hdhbCollocCount_apply]
  have hle : 2 * N + 1 ≤ (φ + 1) * N := by
    have hmul : 3 * N ≤ (φ + 1) * N := Nat.mul_le_mul_right N (by omega : 3 ≤ φ + 1)
    omega
  exact aliasingMatrix_ne_zero_of_le le_rfl hle

/-- The RHB method with `M = (φ + 1)N + 1` collocation points has identically zero aliasing
matrix. -/
theorem aliasingMatrix_rhb_eq_zero (φ N : ℕ) :
    aliasingMatrix (rhbCollocCount φ N) N φ = 0 := by
  rw [rhbCollocCount_apply]
  exact aliasingMatrix_eq_zero_of_lt (Nat.lt_succ_self _)

/-- The AFT method with `M = 2φN + 1` collocation points has identically zero aliasing matrix. -/
theorem aliasingMatrix_aft_eq_zero (φ N : ℕ) :
    aliasingMatrix (aftCollocCount φ N) N φ = 0 := by
  rcases Nat.eq_zero_or_pos φ with rfl | hφ
  · ext i j
    have hj : j.val < 0 := by simpa [mul_assoc] using j.isLt
    omega
  · rw [aftCollocCount_apply]
    have hle : (φ + 1) * N ≤ 2 * φ * N :=
      Nat.mul_le_mul_right N (by omega : φ + 1 ≤ 2 * φ)
    exact aliasingMatrix_eq_zero_of_lt (by omega)

end MethodUnification

end Papers.arxiv_2203_02990.HarmonicBalance
