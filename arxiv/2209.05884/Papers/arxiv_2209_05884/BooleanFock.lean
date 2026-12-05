module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05884.FullFockOneMode
public import PaperLib.Analysis.InnerProductSpace.FockSpace

import PaperLib.Analysis.PositiveTrace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Boolean Fock Space, Grand Partition Function, and Non-Vacuity Witnesses

Formalizes the Boolean Fock space discussion in Section 6 (`main.tex:865-884`) of Ciolli and
Fidaleo (*On the Thermodynamics of the $q$-Particles*, `arXiv:2209.05884v1`), together with
infinite-dimensional and finite-dimensional non-vacuity witnesses for the quon and Boolean
thermodynamic models:

1. **Boolean commutation relations (`\eqref{boole}`, `main.tex:870-876`)**: computes
   $\mathbf{b}(f)\mathbf{b}^\dagger(g)$, proves strong-operator convergence of
   $\sum_{j \in J} \mathbf{b}^\dagger(e_j)\mathbf{b}(e_j)$ for any Hilbert basis
   $(e_j)_{j \in J}$, and derives the Boolean CCR identity.
2. **Boolean Gibbs operator and trace (`main.tex:876-882`)**: defines the bounded Gibbs operator
   `booleanExpNegBetaK` acting as $1 \oplus z e^{-\beta H}$ on
   $\mathfrak{F}_{\mathrm{boole}}(\mathcal{H}) = \mathbb{C}\Omega \oplus_2 \mathcal{H}$,
   proves positivity, trace-class membership under `IsGibbsTraceClass`, and the canonical trace
   identity $Z_{\mathrm{boole}} = 1 + z \mathrm{Tr}(e^{-\beta H})$.
3. **Boolean occupation numbers and strictness characterization (`main.tex:878-882`)**: defines
   `booleanGrandPartition`, `booleanOccNum`, and `booleanTotalNum`, proves the spectral sum
   identity $N = \sum_{\varepsilon \in \sigma(H)} n(\varepsilon)$, the bounds
   $n(\varepsilon) \le N < 1$, and the sharp equivalence
   $n(\varepsilon) < N \iff (\sigma(H) \text{ has at least two points})$, together with a disproof
   of the paper's claim that strictness fails only when $\dim(\mathcal{H}) = 1$.
4. **Concrete non-vacuity witnesses**: verifies all standing and thermodynamic hypotheses jointly
   on $\ell^2(\mathbb{N}, \mathbb{C})$ with the unbounded number operator `natSeqOp Nat.cast`,
   on a non-degenerate two-level system on $\mathbb{C}^2$, and on the one-mode model on
   $\mathbb{C}$.

## Main declarations

* `boolAnnih_boolCreate_apply`, `hasSum_boolCreate_boolAnnih`, `boolean_ccr`: Boolean creation and
  annihilation commutation relation.
* `booleanExpNegBetaK`, `isPositive_booleanExpNegBetaK`, `booleanExpNegBetaK_mem_traceClass`,
  `operatorTrace_booleanExpNegBetaK`: bounded Boolean Gibbs operator and canonical operator trace.
* `booleanGrandPartition`, `booleanOccNum`, `booleanTotalNum`, `booleanGrandPartition_eq_trace`,
  `booleanTotalNum_eq_tsum_occNum`, `booleanOccNum_le_booleanTotalNum_lt_one`,
  `booleanOccNum_lt_booleanTotalNum_iff`: Boolean grand partition, occupation numbers, and sharp
  strictness criterion.
* `boolean_strict_ineq_dim_gt_one_false`,
  `not_forall_booleanOccNum_lt_booleanTotalNum_of_dim_ne_one`: counterexample and universal
  negation refuting the paper's $\dim(\mathcal{H}) \ne 1$ strictness claim.
* `exists_intended_domain_quon_witness`, `exists_booleanTwoLevel_witness`,
  `booleanGrandPartition_oneModeHamiltonian`, `exists_booleanOneMode_witness`: concrete
  infinite-dimensional, two-level, and one-mode non-vacuity witnesses.

## Source correspondence

* Section 6 (`\eqref{boole}`, `main.tex:869-876`): `boolAnnih_boolCreate_apply`,
  `hasSum_boolCreate_boolAnnih`, `boolean_ccr`.
* Section 6 (`main.tex:876-882`): `booleanExpNegBetaK`, `operatorTrace_booleanExpNegBetaK`,
  `booleanGrandPartition`, `booleanOccNum`, `booleanTotalNum`, `booleanGrandPartition_eq_trace`,
  `booleanTotalNum_eq_tsum_occNum`, `booleanOccNum_le_booleanTotalNum_lt_one`,
  `booleanOccNum_lt_booleanTotalNum_iff`.

## Formalization Notes

* **Erratum #4 (`main.tex:880-882`, Boolean strictness when $\dim(\mathcal{H}) > 1$)**:
  `main.tex:882` asserts that $n(\varepsilon) \le N$ is always strict except when
  $\dim(\mathcal{H}) = 1$. On $\mathcal{H} = \mathbb{C}^2$ (`dim = 2 > 1`) with $H = I$, all
  standing hypotheses hold (`1 ∈ realSpectrum H`, `multiplicity H hH 1 = 2`), yet
  $n(1) = N$ (`boolean_strict_ineq_dim_gt_one_false`,
  `not_forall_booleanOccNum_lt_booleanTotalNum_of_dim_ne_one`). The exact criterion for
  $n(\varepsilon) < N$ is `(realSpectrum H).Nontrivial` (`booleanOccNum_lt_booleanTotalNum_iff`).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped LinearPMap ENNReal lp

namespace Papers.arxiv_2209_05884

/-! ### Part 1: Boolean Commutation Relations -/

section BooleanCCR

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Action of Boolean annihilation after Boolean creation on `BooleanFock ℋ`:
`boolAnnih f (boolCreate g x) = WithLp.toLp 2 (x.fst * ⟪f, g⟫_ℂ, 0)`. -/
theorem boolAnnih_boolCreate_apply (f g : ℋ) (x : BooleanFock ℋ) :
    boolAnnih f (boolCreate g x) = WithLp.toLp 2 (x.fst * ⟪f, g⟫_ℂ, (0 : ℋ)) := by
  apply boolFock_ext
  · simp [inner_smul_right]
  · simp

/-- Strong-operator convergence of `∑ j, boolCreate (e j) (boolAnnih (e j) x)` to the
one-particle component `WithLp.toLp 2 (0, x.snd)` for any Hilbert basis `e`. -/
theorem hasSum_boolCreate_boolAnnih {J : Type*} (e : HilbertBasis J ℂ ℋ) (x : BooleanFock ℋ) :
    HasSum (fun j : J ↦ boolCreate (e j) (boolAnnih (e j) x))
      (WithLp.toLp 2 ((0 : ℂ), x.snd)) := by
  let emb : ℋ →L[ℂ] BooleanFock ℋ :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℋ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ ℂ ℋ
  have hemb : ∀ v : ℋ, emb v = WithLp.toLp 2 ((0 : ℂ), v) := fun _ ↦ rfl
  have hrep := (e.hasSum_repr x.snd).mapL emb
  refine hrep.congr_fun fun j ↦ ?_
  rw [hemb, e.repr_apply_apply]
  exact boolFock_ext rfl (by simp)

/-- Boolean commutation relation on `BooleanFock ℋ`:
`boolAnnih f (boolCreate g x) + ⟪f, g⟫_ℂ • ∑' j, boolCreate (e j) (boolAnnih (e j) x)` equals
`⟪f, g⟫_ℂ • x` for any Hilbert basis `e`. -/
theorem boolean_ccr {J : Type*} (e : HilbertBasis J ℂ ℋ) (f g : ℋ) (x : BooleanFock ℋ) :
    boolAnnih f (boolCreate g x) +
        ⟪f, g⟫_ℂ • (∑' j : J, boolCreate (e j) (boolAnnih (e j) x)) =
      ⟪f, g⟫_ℂ • x := by
  rw [(hasSum_boolCreate_boolAnnih e x).tsum_eq, boolAnnih_boolCreate_apply]
  exact boolFock_ext (by simp [mul_comm]) (by simp)

end BooleanCCR

/-! ### Part 2: Boolean Gibbs Operator, Operator Trace, and Occupation Numbers -/

section BooleanGibbsOperator

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Bounded Boolean Gibbs operator on `BooleanFock ℋ`, acting as the identity on the vacuum
sector `ℂ` and as `(z : ℂ) • expNegBeta H hH β` on the one-particle sector `ℋ`. -/
def booleanExpNegBetaK (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    BooleanFock ℋ →L[ℂ] BooleanFock ℋ where
  toFun x := WithLp.toLp 2 (x.fst, (z : ℂ) • expNegBeta H hH β x.snd)
  map_add' x y := boolFock_ext rfl (by simp [map_add, smul_add])
  map_smul' c x := boolFock_ext rfl <| by
    change (z : ℂ) • expNegBeta H hH β (c • x.snd) =
      c • ((z : ℂ) • expNegBeta H hH β x.snd)
    rw [map_smul, smul_comm]
  cont :=
    (WithLp.prod_continuous_toLp 2 ℂ ℋ).comp
      (Continuous.prodMk (WithLp.continuous_fst 2 ℂ ℋ)
        ((continuous_const_smul (z : ℂ)).comp
          ((expNegBeta H hH β).continuous.comp (WithLp.continuous_snd 2 ℂ ℋ))))

/-- Definitional unfolding of `booleanExpNegBetaK` as a function. -/
theorem booleanExpNegBetaK_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    (booleanExpNegBetaK H hH β z : BooleanFock ℋ → BooleanFock ℋ) =
      fun x ↦ WithLp.toLp 2 (x.fst, (z : ℂ) • expNegBeta H hH β x.snd) := by
  rfl

@[simp]
theorem booleanExpNegBetaK_apply (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ)
    (x : BooleanFock ℋ) :
    booleanExpNegBetaK H hH β z x = WithLp.toLp 2 (x.fst, (z : ℂ) • expNegBeta H hH β x.snd) := by
  rfl

/-- For `0 ≤ β` and `0 ≤ z`, `booleanExpNegBetaK H hH β z` is a positive operator on
`BooleanFock ℋ`. -/
theorem isPositive_booleanExpNegBetaK (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    (booleanExpNegBetaK H hH β z).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hpos := ((ContinuousLinearMap.isPositive_iff_complex _).mp
    (isPositive_expNegBeta H hH hβ)) x.snd
  have hinner : ⟪booleanExpNegBetaK H hH β z x, x⟫_ℂ =
      ((‖x.fst‖ ^ 2 + z * RCLike.re ⟪expNegBeta H hH β x.snd, x.snd⟫_ℂ : ℝ) : ℂ) := by
    rw [booleanExpNegBetaK_apply, WithLp.prod_inner_apply]
    change ⟪x.fst, x.fst⟫_ℂ + ⟪(z : ℂ) • expNegBeta H hH β x.snd, x.snd⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K, inner_smul_left, Complex.conj_ofReal]
    conv_lhs => rw [← hpos.1]
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, add_nonneg (sq_nonneg _) (mul_nonneg hz hpos.2)⟩

private def boolHilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ ℋ) :
    HilbertBasis (Option κ) ℂ (BooleanFock ℋ) :=
  let v : Option κ → BooleanFock ℋ :=
    Option.elim' boolVacuum (fun k ↦ WithLp.toLp 2 ((0 : ℂ), b k))
  have hv_ortho : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simp [v]
    · simp [v, WithLp.prod_inner_apply]
    · simp [v, WithLp.prod_inner_apply]
    · by_cases hij : i = j
      · subst hij
        simp [v, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      · simp [v, WithLp.prod_inner_apply, hij, b.orthonormal.2 hij]
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have h1 : x.fst = 0 := by
      have h0 := hx (v none) (Submodule.subset_span ⟨none, rfl⟩)
      simpa [v, inner_boolVacuum_left] using h0
    have h2 : x.snd = 0 := by
      apply b.repr.injective
      ext k
      have hk := hx (v (some k)) (Submodule.subset_span ⟨some k, rfl⟩)
      simpa [v, WithLp.prod_inner_apply, b.repr_apply_apply] using hk
    exact boolFock_ext h1 h2
  HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot

private lemma boolHilbertBasis_none {κ : Type*} (b : HilbertBasis κ ℂ ℋ) :
    boolHilbertBasis b none = boolVacuum := by
  dsimp [boolHilbertBasis]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

private lemma boolHilbertBasis_some {κ : Type*} (b : HilbertBasis κ ℂ ℋ) (k : κ) :
    boolHilbertBasis b (some k) = WithLp.toLp 2 ((0 : ℂ), b k) := by
  dsimp [boolHilbertBasis]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

private lemma hasSum_re_inner_booleanExpNegBetaK {κ : Type*} (b : HilbertBasis κ ℂ ℋ)
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β z : ℝ} (hβ : 0 ≤ β)
    (htc : IsGibbsTraceClass H hH β) :
    HasSum
      (fun i : Option κ ↦
        RCLike.re ⟪boolHilbertBasis b i, booleanExpNegBetaK H hH β z (boolHilbertBasis b i)⟫_ℂ)
      (1 + z * partitionFunc H hH β) := by
  have hpos := isPositive_expNegBeta H hH hβ
  have hsum_b : Summable fun k : κ ↦ RCLike.re ⟪b k, expNegBeta H hH β (b k)⟫_ℂ :=
    (hpos.summable_re_inner_iff_mem_traceClass b).mpr htc
  have htsum_b : (∑' k : κ, RCLike.re ⟪b k, expNegBeta H hH β (b k)⟫_ℂ) =
      partitionFunc H hH β := by
    rw [hpos.tsum_re_inner_eq_re_operatorTrace b, partitionFunc_def, RCLike.re_to_complex]
  have hhas_b : HasSum (fun k : κ ↦ z * RCLike.re ⟪b k, expNegBeta H hH β (b k)⟫_ℂ)
      (z * partitionFunc H hH β) := by
    rw [← htsum_b]
    exact hsum_b.hasSum.mul_left z
  have hhas_unit : HasSum (fun _ : Unit ↦ (1 : ℝ)) 1 := by
    simp
  let f : Unit ⊕ κ → ℝ := Sum.elim (fun _ ↦ (1 : ℝ))
    (fun k ↦ z * RCLike.re ⟪b k, expNegBeta H hH β (b k)⟫_ℂ)
  have hhas_sum : HasSum f (1 + z * partitionFunc H hH β) :=
    HasSum.sum (f := f) hhas_unit hhas_b
  let e : Unit ⊕ κ ≃ Option κ :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := Option.elim' (Sum.inl ()) Sum.inr
      left_inv := by rintro (⟨⟩ | k) <;> rfl
      right_inv := by rintro (_ | k) <;> rfl }
  have hdiag_none :
      RCLike.re ⟪boolHilbertBasis b none,
        booleanExpNegBetaK H hH β z (boolHilbertBasis b none)⟫_ℂ = 1 := by
    rw [boolHilbertBasis_none, booleanExpNegBetaK_apply, boolVacuum_fst, boolVacuum_snd,
      map_zero, smul_zero, ← boolVacuum_def, inner_boolVacuum_self, RCLike.re_to_complex,
      Complex.one_re]
  have hdiag_some (k : κ) :
      RCLike.re ⟪boolHilbertBasis b (some k),
        booleanExpNegBetaK H hH β z (boolHilbertBasis b (some k))⟫_ℂ =
        z * RCLike.re ⟪b k, expNegBeta H hH β (b k)⟫_ℂ := by
    rw [boolHilbertBasis_some, booleanExpNegBetaK_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    dsimp only
    rw [inner_zero_left, zero_add, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [← e.hasSum_iff]
  refine hhas_sum.congr_fun ?_
  rintro (⟨⟩ | k)
  · exact hdiag_none
  · exact hdiag_some k

/-- Under `0 ≤ β`, `0 ≤ z`, and `IsGibbsTraceClass H hH β`, `booleanExpNegBetaK H hH β z` is trace
class on `BooleanFock ℋ`. -/
theorem booleanExpNegBetaK_mem_traceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β) :
    booleanExpNegBetaK H hH β z ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (BooleanFock ℋ) (BooleanFock ℋ)).finiteSubmodule := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ ℋ
  exact ((isPositive_booleanExpNegBetaK H hH hβ hz).summable_re_inner_iff_mem_traceClass
    (boolHilbertBasis b)).mp (hasSum_re_inner_booleanExpNegBetaK b H hH hβ htc).summable

/-- Canonical operator trace identity `(booleanExpNegBetaK H hH β z).operatorTrace.re =
1 + z * partitionFunc H hH β` under `0 ≤ β`, `0 ≤ z`, and `IsGibbsTraceClass H hH β`. -/
theorem operatorTrace_booleanExpNegBetaK (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β) :
    (booleanExpNegBetaK H hH β z).operatorTrace.re = 1 + z * partitionFunc H hH β := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ ℋ
  have htr := (isPositive_booleanExpNegBetaK H hH hβ hz).tsum_re_inner_eq_re_operatorTrace
    (boolHilbertBasis b)
  rw [← RCLike.re_to_complex, ← htr]
  exact (hasSum_re_inner_booleanExpNegBetaK b H hH hβ htc).tsum_eq

/-- Boolean grand partition function $Z_{\mathrm{boole}}(\beta, z) = 1 + z \zeta(\beta)$. -/
def booleanGrandPartition (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) : ℝ :=
  1 + z * partitionFunc H hH β

/-- Definitional unfolding of `booleanGrandPartition`. -/
theorem booleanGrandPartition_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    booleanGrandPartition H hH β z = 1 + z * partitionFunc H hH β := by
  rfl

/-- Boolean average occupation number of energy level `ε`:
`g(ε) * (z * exp (-β * ε)) / (1 + z * partitionFunc H hH β)`. -/
def booleanOccNum (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z ε : ℝ) : ℝ :=
  (multiplicity H hH ε : ℝ) * (z * Real.exp (-β * ε)) / (1 + z * partitionFunc H hH β)

/-- Definitional unfolding of `booleanOccNum`. -/
theorem booleanOccNum_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z ε : ℝ) :
    booleanOccNum H hH β z ε =
      (multiplicity H hH ε : ℝ) * (z * Real.exp (-β * ε)) / (1 + z * partitionFunc H hH β) := by
  rfl

/-- Total expected Boolean particle number
`(z * partitionFunc H hH β) / (1 + z * partitionFunc H hH β)`. -/
def booleanTotalNum (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) : ℝ :=
  (z * partitionFunc H hH β) / (1 + z * partitionFunc H hH β)

/-- Definitional unfolding of `booleanTotalNum`. -/
theorem booleanTotalNum_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    booleanTotalNum H hH β z = (z * partitionFunc H hH β) / (1 + z * partitionFunc H hH β) := by
  rfl

/-- The Boolean grand partition function equals the real part of the canonical operator trace of
`booleanExpNegBetaK H hH β z`. -/
theorem booleanGrandPartition_eq_trace (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β) :
    booleanGrandPartition H hH β z = (booleanExpNegBetaK H hH β z).operatorTrace.re := by
  rw [booleanGrandPartition_def, operatorTrace_booleanExpNegBetaK H hH hβ hz htc]

private lemma summable_realSpectrum_expNegBeta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    Summable fun ε : realSpectrum H ↦
      (multiplicity H hH ε.1 : ℝ) * Real.exp (-β * ε.1) := by
  classical
  obtain ⟨κ, b, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hsum : Summable (fun k : κ ↦ Real.exp (-β * lam k)) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ).mp htc
  have hspec : realSpectrum H = Set.range lam :=
    (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  let φ : κ → realSpectrum H := fun k ↦ ⟨lam k, hspec ▸ ⟨k, rfl⟩⟩
  have hsum_sig :
      Summable (fun p : (ε : realSpectrum H) × {k : κ // φ k = ε} ↦
        Real.exp (-β * lam ((Equiv.sigmaFiberEquiv φ) p))) :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hsum
  have hsum_sigma :
      Summable fun ε : realSpectrum H ↦
        ∑' k : {k : κ // φ k = ε}, Real.exp (-β * lam k.1) :=
    ((summable_sigma_of_nonneg fun _ ↦ (Real.exp_pos _).le).mp hsum_sig).2
  refine hsum_sigma.congr fun ε ↦ ?_
  set s : Finset κ := (finite_eigenbasis_le hlim ε.1).toFinset.filter (fun k ↦ lam k = ε.1)
  have hmult : multiplicity H hH ε.1 = s.card :=
    (spectralProj_eq_sum_rankOne hH b hlim hev ε.1).2
  have hs_iff : ∀ k : κ, k ∈ s ↔ φ k = ε := fun k ↦ by
    simp only [s, φ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Subtype.ext_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  let e : {k : κ // φ k = ε} ≃ s :=
    { toFun := fun k ↦ ⟨k.1, (hs_iff k.1).mpr k.2⟩
      invFun := fun k ↦ ⟨k.1, (hs_iff k.1).mp k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change (∑' k : {k : κ // φ k = ε}, Real.exp (-β * lam (e k).1)) = _
  rw [e.tsum_eq (fun y : s ↦ Real.exp (-β * lam y.1))]
  have hconst : ∀ k : s, Real.exp (-β * lam k.1) = Real.exp (-β * ε.1) := fun k ↦ by
    have hk : lam k.1 = ε.1 := congrArg Subtype.val ((hs_iff k.1).mp k.2)
    rw [hk]
  simp_rw [hconst]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hmult]

private lemma multiplicity_pos_of_mem_realSpectrum_of_bddBelow {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε : ℝ} (hε : ε ∈ realSpectrum H) : 0 < multiplicity H hH ε := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  have hmult := (spectralProj_eq_sum_rankOne hH b hlim hev ε).2
  rw [hmult, Finset.card_pos]
  rw [hspec] at hε
  obtain ⟨k, rfl⟩ := hε
  exact ⟨k, by simp⟩

/-- Total Boolean particle number expressed as the spectral sum of level occupation numbers. -/
theorem booleanTotalNum_eq_tsum_occNum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (htc : IsGibbsTraceClass H hH β) :
    booleanTotalNum H hH β z = ∑' ε : realSpectrum H, booleanOccNum H hH β z ε.1 := by
  have hsum := summable_realSpectrum_expNegBeta hH hH_bd hH_cr hβ htc
  have hnum : z * partitionFunc H hH β =
      ∑' ε : realSpectrum H, (multiplicity H hH ε.1 : ℝ) * (z * Real.exp (-β * ε.1)) := by
    rw [partitionFunc_eq_tsum_spectrum hH hH_bd hH_cr hβ htc, ← hsum.tsum_mul_left]
    refine tsum_congr fun ε ↦ by ring
  conv_lhs =>
    rw [booleanTotalNum_def, div_eq_mul_inv]
    arg 1
    rw [hnum]
  rw [← ((hsum.mul_left z).congr fun ε ↦ by ring).tsum_mul_right]
  refine tsum_congr fun ε ↦ ?_
  rw [booleanOccNum_def, div_eq_mul_inv]

/-- Every level occupation number is bounded above by the total Boolean particle number, and the
total Boolean particle number is strictly less than `1`. -/
theorem booleanOccNum_le_booleanTotalNum_lt_one [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 < z) (htc : IsGibbsTraceClass H hH β) :
    (∀ ε ∈ realSpectrum H, booleanOccNum H hH β z ε ≤ booleanTotalNum H hH β z) ∧
      booleanTotalNum H hH β z < 1 := by
  have hζ_pos : 0 < partitionFunc H hH β := partitionFunc_pos hH hH_bd hH_cr hβ htc
  have hden_pos : 0 < 1 + z * partitionFunc H hH β := by positivity
  have hsum := summable_realSpectrum_expNegBeta hH hH_bd hH_cr hβ htc
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [booleanOccNum_def, booleanTotalNum_def]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    rw [partitionFunc_eq_tsum_spectrum hH hH_bd hH_cr hβ htc]
    exact hsum.le_tsum ⟨ε, hε⟩ fun η _ ↦ by positivity
  · rw [booleanTotalNum_def, div_lt_one hden_pos]
    linarith

/-- Sharpness characterization of the Boolean occupation inequality:
`booleanOccNum H hH β z ε < booleanTotalNum H hH β z` holds if and only if `realSpectrum H`
contains at least two distinct eigenvalues (`(realSpectrum H).Nontrivial`). -/
theorem booleanOccNum_lt_booleanTotalNum_iff [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β z ε : ℝ} (hβ : 0 ≤ β) (hz : 0 < z) (htc : IsGibbsTraceClass H hH β)
    (hε : ε ∈ realSpectrum H) :
    booleanOccNum H hH β z ε < booleanTotalNum H hH β z ↔ (realSpectrum H).Nontrivial := by
  classical
  have hζ_pos : 0 < partitionFunc H hH β := partitionFunc_pos hH hH_bd hH_cr hβ htc
  have hden_pos : 0 < 1 + z * partitionFunc H hH β := by positivity
  have hsum := summable_realSpectrum_expNegBeta hH hH_bd hH_cr hβ htc
  let f : realSpectrum H → ℝ := fun η ↦ (multiplicity H hH η.1 : ℝ) * Real.exp (-β * η.1)
  let s : Finset (realSpectrum H) := {⟨ε, hε⟩}
  have hsplit := hsum.sum_add_tsum_subtype_compl s
  have hζ_eq : partitionFunc H hH β =
      f ⟨ε, hε⟩ + ∑' η : {x : realSpectrum H // x ∉ s}, f η.1 := by
    rw [partitionFunc_eq_tsum_spectrum hH hH_bd hH_cr hβ htc, ← hsplit, Finset.sum_singleton]
  have hiff_rem : booleanOccNum H hH β z ε < booleanTotalNum H hH β z ↔
      0 < ∑' η : {x : realSpectrum H // x ∉ s}, f η.1 := by
    rw [booleanOccNum_def, booleanTotalNum_def, div_lt_div_iff_of_pos_right hden_pos,
      mul_left_comm (multiplicity H hH ε : ℝ), mul_lt_mul_iff_right₀ hz, hζ_eq]
    change f ⟨ε, hε⟩ < f ⟨ε, hε⟩ + ∑' η : {x : realSpectrum H // x ∉ s}, f η.1 ↔ _
    constructor <;> intro h <;> linarith
  rw [hiff_rem]
  constructor
  · intro hpos
    by_contra hnot
    have heq_empty : IsEmpty {x : realSpectrum H // x ∉ s} := by
      refine ⟨fun ⟨η, hη⟩ ↦ hη ?_⟩
      rw [Finset.mem_singleton]
      exact Subtype.ext ((Set.not_nontrivial_iff.mp hnot) η.2 hε)
    simp at hpos
  · intro hnt
    obtain ⟨ε₁, hε₁, hne⟩ := hnt.exists_ne ε
    let η₁ : {x : realSpectrum H // x ∉ s} := ⟨⟨ε₁, hε₁⟩, by simp [s, Subtype.ext_iff, hne]⟩
    have hmult_pos : 0 < multiplicity H hH ε₁ :=
      multiplicity_pos_of_mem_realSpectrum_of_bddBelow hH hH_bd hH_cr hε₁
    have hterm_pos : 0 < f η₁.1 := by
      dsimp [f, η₁]
      positivity
    have hsum_compl : Summable fun η : {x : realSpectrum H // x ∉ s} ↦ f η.1 :=
      hsum.subtype _
    exact hterm_pos.trans_le (hsum_compl.le_tsum η₁ fun η _ ↦ by dsimp [f]; positivity)

end BooleanGibbsOperator

/-! ### Part 3: Disproof of the `dim ≠ 1` Boolean Strictness Claim -/

section BooleanErratum

private lemma isSelfAdjoint_id_toPMap_euclideanTwo :
    IsSelfAdjoint
      ((LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤) :=
  LinearPMap.isSelfAdjoint_toPMap_top
    (T := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
    ContinuousLinearMap.adjoint_id

/-- Counterexample refuting the claim that Boolean occupation strictness holds whenever
`dim(ℋ) ≠ 1`: on `ℋ = EuclideanSpace ℂ (Fin 2)` (which has dimension `2 > 1`) with `H = I`, all
standing hypotheses (`IsSelfAdjoint`, `IsNonnegative`, `HasCompactResolvent`,
`IsGibbsTraceClass`) hold, `1 ∈ realSpectrum H`, and
`booleanOccNum H hH 1 1 1 = booleanTotalNum H hH 1 1`. -/
theorem boolean_strict_ineq_dim_gt_one_false :
    let H : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤
    ∃ hH : IsSelfAdjoint H,
      1 < Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      H.IsNonnegative ∧
      H.HasCompactResolvent ∧
      IsGibbsTraceClass H hH 1 ∧
      1 ∈ realSpectrum H ∧
      booleanOccNum H hH 1 1 1 = booleanTotalNum H hH 1 1 ∧
      ¬ (booleanOccNum H hH 1 1 1 < booleanTotalNum H hH 1 1) := by
  let H : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤
  have hH : IsSelfAdjoint H := isSelfAdjoint_id_toPMap_euclideanTwo
  have hdim : 1 < Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hnn : H.IsNonnegative := by
    rw [LinearPMap.isNonnegative_iff]
    intro x
    change 0 ≤ RCLike.re ⟪(x : EuclideanSpace ℂ (Fin 2)), (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ
    exact inner_self_nonneg
  have hcr : H.HasCompactResolvent := hasCompactResolvent_of_finiteDimensional hH
  have htc : IsGibbsTraceClass H hH 1 := isGibbsTraceClass_of_finiteDimensional H hH 1
  let e : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hev : ∀ k : Fin 2, ∃ hk : e k ∈ H.domain, H ⟨e k, hk⟩ = ((1 : ℝ) : ℂ) • e k :=
    fun k ↦ ⟨trivial, by simp [H]⟩
  have hlim : Tendsto (fun _ : Fin 2 ↦ (1 : ℝ)) cofinite atTop := by simp
  have hspec : realSpectrum H = {1} := by
    rw [(spectrum_eq_ofReal_range_eigenvalues hH e hlim hev).2]
    ext r
    simp
  have h1 : (1 : ℝ) ∈ realSpectrum H := by simp [hspec]
  have hnot_nt : ¬ (realSpectrum H).Nontrivial := by
    rw [hspec]
    exact Set.not_nontrivial_iff.mpr Set.subsingleton_singleton
  have hnot_lt : ¬ (booleanOccNum H hH 1 1 1 < booleanTotalNum H hH 1 1) := by
    rw [booleanOccNum_lt_booleanTotalNum_iff hH (isSpectralBddBelow_of_isNonnegative hH hnn) hcr
      zero_le_one zero_lt_one htc h1]
    exact hnot_nt
  have hle : booleanOccNum H hH 1 1 1 ≤ booleanTotalNum H hH 1 1 :=
    (booleanOccNum_le_booleanTotalNum_lt_one hH (isSpectralBddBelow_of_isNonnegative hH hnn) hcr
      zero_le_one zero_lt_one htc).1 1 h1
  have heq : booleanOccNum H hH 1 1 1 = booleanTotalNum H hH 1 1 :=
    le_antisymm hle (not_lt.mp hnot_lt)
  exact ⟨hH, hdim, hnn, hcr, htc, h1, heq, hnot_lt⟩

/-- Universal negation of the claim that Boolean occupation strictness holds for all
Hamiltonians with Hilbert-space dimension not equal to `1`. -/
theorem not_forall_booleanOccNum_lt_booleanTotalNum_of_dim_ne_one :
    ¬ ∀ (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      [TopologicalSpace.SeparableSpace ℋ] [Nontrivial ℋ]
      (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H),
      H.IsNonnegative → H.HasCompactResolvent →
      Module.rank ℂ ℋ ≠ 1 →
      ∀ {β z ε : ℝ}, 0 < β → 0 < z → (∀ β' > 0, IsGibbsTraceClass H hH β') →
        ε ∈ realSpectrum H →
        booleanOccNum H hH β z ε < booleanTotalNum H hH β z := by
  intro hall
  obtain ⟨hH, _, hnn, hcr, _, h1, _, hnot_lt⟩ := boolean_strict_ineq_dim_gt_one_false
  have hrank : Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) ≠ 1 := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis, Fintype.card_fin]
    norm_num
  have htc_all : ∀ β' > 0,
      IsGibbsTraceClass
        ((LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤)
        hH β' :=
    fun β' _ ↦ isGibbsTraceClass_of_finiteDimensional _ hH β'
  exact hnot_lt (hall (EuclideanSpace ℂ (Fin 2)) _ hH hnn hcr hrank zero_lt_one zero_lt_one
    htc_all h1)

end BooleanErratum

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma natSeqOp_cast_eigenbasis (n : ℕ) :
    ∃ hk : (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n ∈ (natSeqOp (fun k : ℕ ↦ (k : ℝ))).domain,
      natSeqOp (fun k : ℕ ↦ (k : ℝ)) ⟨(default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n, hk⟩ =
        ((n : ℝ) : ℂ) • (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n := by
  have he : (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n = lp.single 2 n (1 : ℂ) := by
    rw [← HilbertBasis.repr_symm_single]
    rfl
  rw [he]
  exact natSeqOp_eigenbasis (fun k : ℕ ↦ (k : ℝ)) n

private lemma nontrivial_lp_nat_complex : Nontrivial ℓ^2(ℕ, ℂ) :=
  ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ f 0) h
    simp at h0⟩⟩

private lemma one_lt_grandPartition_of_eigenbasis_pos {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ} (hq : q ≠ 0)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) (k₀ : κ)
    (hk₀ : 0 < -(Real.log (1 - z * q * Real.exp (-β * lam k₀))) / q) :
    1 < grandPartition H hH q β z := by
  have hmem := neg_inv_smul_logOneSubOp_mem_traceClass H hH hq hv htc
  have hsum : Summable (fun k : κ ↦ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q) := by
    refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b).congr fun k ↦ ?_
    rw [smul_apply, logOneSubOp_eigenbasis hH b hev hmin hv k,
      smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k,
      RCLike.re_to_complex, ← Complex.ofReal_mul]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    ring
  have hnonneg : ∀ k : κ, 0 ≤ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := by
    intro k
    have hpos : 0 < 1 - z * q * Real.exp (-β * lam k) := by
      rcases hv with ⟨hβ, hz, hql | hqr⟩
      · have := mul_nonpos_of_nonneg_of_nonpos hz hql
        have := mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos (-β * lam k)).le
        linarith
      · rcases le_or_gt q 0 with hql | hqp
        · have := mul_nonpos_of_nonneg_of_nonpos hz hql
          have := mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos (-β * lam k)).le
          linarith
        · have hexp : Real.exp (-β * lam k) ≤ Real.exp (-β * minSpectrum H) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left (hmin k) (neg_nonpos.mpr hβ)
          have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hz hqp.le)
          linarith
    rcases lt_or_gt_of_ne hq with hqn | hqp
    · have h1 : 1 ≤ 1 - z * q * Real.exp (-β * lam k) := by
        have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.2.1 hqn.le)
          (Real.exp_pos (-β * lam k)).le
        linarith
      exact div_nonneg_of_nonpos (neg_nonpos.mpr (Real.log_nonneg h1)) hqn.le
    · have hle1 : 1 - z * q * Real.exp (-β * lam k) ≤ 1 := by
        have := mul_nonneg (mul_nonneg hv.2.1 hqp.le) (Real.exp_pos (-β * lam k)).le
        linarith
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)) hqp.le
  have hlog_pos : 0 < Real.log (grandPartition H hH q β z) := by
    rw [log_grandPartition_eq_tsum hH b hev hmin hv, ite_eq_right hq]
    exact hk₀.trans_le (hsum.le_tsum k₀ fun k _ ↦ hnonneg k)
  rw [← Real.exp_log (grandPartition_pos H hH q β z)]
  exact Real.one_lt_exp_iff.mpr hlog_pos

private lemma pos_totalNum_of_eigenbasis_pos {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ} (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) (k₀ : κ)
    (hk₀ : 0 < (z⁻¹ * Real.exp (β * lam k₀) - q)⁻¹) :
    0 < totalNum H hH q β z := by
  have hmem := quonNumOp_mem_traceClass H hH hv htc
  have hsum : Summable (fun k : κ ↦ (z⁻¹ * Real.exp (β * lam k) - q)⁻¹) := by
    refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b).congr fun k ↦ ?_
    rw [quonNumOp_eigenbasis hH b hev hmin hv k, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 k, RCLike.re_to_complex]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re,
      neg_mul, Real.exp_neg]
    have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hz.ne', he]
  have hnonneg : ∀ k : κ, 0 ≤ (z⁻¹ * Real.exp (β * lam k) - q)⁻¹ := by
    intro k
    refine inv_nonneg.mpr ?_
    rcases hv with ⟨hβ, _, hql | hqr⟩
    · linarith [mul_pos (inv_pos.mpr hz) (Real.exp_pos (β * lam k))]
    · rcases le_or_gt q 0 with hql | hqp
      · linarith [mul_pos (inv_pos.mpr hz) (Real.exp_pos (β * lam k))]
      · have hexp : Real.exp (-β * lam k) ≤ Real.exp (-β * minSpectrum H) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_left (hmin k) (neg_nonpos.mpr hβ)
        have hlt1 : z * q * Real.exp (-β * lam k) < 1 :=
          (mul_le_mul_of_nonneg_left hexp (mul_nonneg hz.le hqp.le)).trans_lt hqr
        have hpos_den : 0 < 1 - z * q * Real.exp (-β * lam k) := sub_pos.mpr hlt1
        have hpos_num : 0 < z⁻¹ * Real.exp (β * lam k) := by positivity
        have heq : z⁻¹ * Real.exp (β * lam k) - q =
            (z⁻¹ * Real.exp (β * lam k)) * (1 - z * q * Real.exp (-β * lam k)) := by
          rw [neg_mul, Real.exp_neg]
          have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hz.ne', he]
        rw [heq]
        exact mul_nonneg hpos_num.le hpos_den.le
  rw [totalNum_eq_tsum hH b hev hmin hz hv]
  exact hk₀.trans_le (hsum.le_tsum k₀ fun k _ ↦ hnonneg k)

/-- **Concrete infinite-dimensional non-vacuity witness** on `ℓ²(ℕ, ℂ)` with the unbounded
number-operator Hamiltonian `H = natSeqOp (fun n : ℕ ↦ (n : ℝ))`: simultaneously establishes
infinite dimensionality, nonnegativity, compact resolvent, nontrivial spectrum,
`minSpectrum H = 0`, `IsGibbsTraceClass H hH β` for every `β > 0`, admissible quon regions and
positive thermodynamic quantities at `β = 1`, `z = 1 / 2`, `q = ± 1 / 2`, and strict Boolean
occupation inequality
`0 < booleanOccNum H hH 1 (1 / 2) 0 < booleanTotalNum H hH 1 (1 / 2) < 1`. -/
theorem exists_intended_domain_quon_witness :
    ∃ (H : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ)) (hH : IsSelfAdjoint H),
      ¬ FiniteDimensional ℂ ℓ^2(ℕ, ℂ) ∧
      H.IsNonnegative ∧
      H.HasCompactResolvent ∧
      (realSpectrum H).Nontrivial ∧
      minSpectrum H = 0 ∧
      (∀ β > 0, IsGibbsTraceClass H hH β) ∧
      ValidQuonRegion (minSpectrum H) (1 / 2) 1 (1 / 2) ∧
      ValidQuonRegion (minSpectrum H) (-1 / 2) 1 (1 / 2) ∧
      0 < partitionFunc H hH 1 ∧
      1 < grandPartition H hH (1 / 2) 1 (1 / 2) ∧
      1 < grandPartition H hH (-1 / 2) 1 (1 / 2) ∧
      0 < totalNum H hH (1 / 2) 1 (1 / 2) ∧
      0 < totalNum H hH (-1 / 2) 1 (1 / 2) ∧
      0 ∈ realSpectrum H ∧
      0 < booleanOccNum H hH 1 (1 / 2) 0 ∧
      booleanOccNum H hH 1 (1 / 2) 0 < booleanTotalNum H hH 1 (1 / 2) ∧
      booleanTotalNum H hH 1 (1 / 2) < 1 := by
  have : Nontrivial ℓ^2(ℕ, ℂ) := nontrivial_lp_nat_complex
  let H : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ) := natSeqOp (fun n : ℕ ↦ (n : ℝ))
  have hH : IsSelfAdjoint H := isSelfAdjoint_natSeqOp (fun n : ℕ ↦ (n : ℝ))
  have hinf : ¬ FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := fun hfin ↦ by
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) :=
      lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)
    have hle : Cardinal.aleph0 ≤ Module.rank ℂ ℓ^2(ℕ, ℂ) := by
      simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
    exact hle.not_gt (Module.rank_lt_aleph0_iff.mpr hfin)
  have hnn : H.IsNonnegative := isNonnegative_natSeqOp (fun n ↦ Nat.cast_nonneg n)
  have hcr : H.HasCompactResolvent := hasCompactResolvent_natSeqOp tendsto_natCast_atTop_atTop
  have hbd : IsSpectralBddBelow H := isSpectralBddBelow_of_isNonnegative hH hnn
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := default
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ tendsto_natCast_atTop_atTop
  have hspec : realSpectrum H = Set.range (fun n : ℕ ↦ (n : ℝ)) :=
    (spectrum_eq_ofReal_range_eigenvalues hH b hlim natSeqOp_cast_eigenbasis).2
  have h0 : (0 : ℝ) ∈ realSpectrum H := hspec ▸ ⟨0, by simp⟩
  have h1 : (1 : ℝ) ∈ realSpectrum H := hspec ▸ ⟨1, by simp⟩
  have hnt : (realSpectrum H).Nontrivial := ⟨0, h0, 1, h1, zero_ne_one⟩
  have hmin : minSpectrum H = 0 :=
    le_antisymm (minSpectrum_le_of_mem_realSpectrum hH hnn h0) (minSpectrum_nonneg hH hnn hcr)
  have htc : ∀ β > 0, IsGibbsTraceClass H hH β := by
    intro β hβ
    rw [isGibbsTraceClass_iff_summable hH b natSeqOp_cast_eigenbasis
      (fun n ↦ hmin ▸ Nat.cast_nonneg n) hβ.le]
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-β)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hv_pos : ValidQuonRegion (minSpectrum H) (1 / 2) 1 (1 / 2) := by
    rw [hmin]
    exact ⟨zero_le_one, by norm_num, Or.inr (by norm_num)⟩
  have hv_neg : ValidQuonRegion (minSpectrum H) (-1 / 2) 1 (1 / 2) := by
    rw [hmin]
    exact ⟨zero_le_one, by norm_num, Or.inl (by norm_num)⟩
  have htc1 : IsGibbsTraceClass H hH 1 := htc 1 zero_lt_one
  have hζ : 0 < partitionFunc H hH 1 := partitionFunc_pos hH hbd hcr zero_le_one htc1
  have hgp_pos : 1 < grandPartition H hH (1 / 2) 1 (1 / 2) :=
    one_lt_grandPartition_of_eigenbasis_pos hH b natSeqOp_cast_eigenbasis
      (fun n ↦ hmin ▸ Nat.cast_nonneg n) (by norm_num) hv_pos htc1 0 (by
        have hlog : Real.log (1 - (1 / 2 : ℝ) * (1 / 2) * Real.exp (-1 * ((0 : ℕ) : ℝ))) < 0 :=
          Real.log_neg (by norm_num) (by norm_num)
        linarith)
  have hgp_neg : 1 < grandPartition H hH (-1 / 2) 1 (1 / 2) :=
    one_lt_grandPartition_of_eigenbasis_pos hH b natSeqOp_cast_eigenbasis
      (fun n ↦ hmin ▸ Nat.cast_nonneg n) (by norm_num) hv_neg htc1 0 (by
        have hlog : 0 < Real.log (1 - (1 / 2 : ℝ) * (-1 / 2) * Real.exp (-1 * ((0 : ℕ) : ℝ))) :=
          Real.log_pos (by norm_num)
        linarith)
  have hN_pos : 0 < totalNum H hH (1 / 2) 1 (1 / 2) :=
    pos_totalNum_of_eigenbasis_pos hH b natSeqOp_cast_eigenbasis
      (fun n ↦ hmin ▸ Nat.cast_nonneg n) (by norm_num) hv_pos htc1 0 (by norm_num)
  have hN_neg : 0 < totalNum H hH (-1 / 2) 1 (1 / 2) :=
    pos_totalNum_of_eigenbasis_pos hH b natSeqOp_cast_eigenbasis
      (fun n ↦ hmin ▸ Nat.cast_nonneg n) (by norm_num) hv_neg htc1 0 (by norm_num)
  have hocc_pos : 0 < booleanOccNum H hH 1 (1 / 2) 0 := by
    rw [booleanOccNum_def]
    have hmult : 0 < multiplicity H hH 0 :=
      (multiplicity_pos_iff_mem_realSpectrum hH hnn hcr 0).mpr h0
    have hden : 0 < 1 + (1 / 2 : ℝ) * partitionFunc H hH 1 := by positivity
    positivity
  have hocc_lt : booleanOccNum H hH 1 (1 / 2) 0 < booleanTotalNum H hH 1 (1 / 2) :=
    (booleanOccNum_lt_booleanTotalNum_iff hH hbd hcr zero_le_one (by norm_num) htc1 h0).mpr hnt
  have hN_lt_one : booleanTotalNum H hH 1 (1 / 2) < 1 :=
    (booleanOccNum_le_booleanTotalNum_lt_one hH hbd hcr zero_le_one (by norm_num) htc1).2
  exact ⟨H, hH, hinf, hnn, hcr, hnt, hmin, htc, hv_pos, hv_neg, hζ, hgp_pos, hgp_neg,
    hN_pos, hN_neg, h0, hocc_pos, hocc_lt, hN_lt_one⟩

/-- **Concrete two-level non-degenerate finite witness** on `EuclideanSpace ℂ (Fin 2)` with
energy levels `0` and `1`: exhibits exact closed-form Boolean trace, grand partition function,
and strict level occupation ordering `0 < n(1) < n(0) < N < 1`. -/
theorem exists_booleanTwoLevel_witness :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2)) (hH : IsSelfAdjoint H),
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 ∧
      H.IsNonnegative ∧
      H.HasCompactResolvent ∧
      realSpectrum H = {0, 1} ∧
      (realSpectrum H).Nontrivial ∧
      multiplicity H hH 0 = 1 ∧
      multiplicity H hH 1 = 1 ∧
      booleanGrandPartition H hH 1 1 = 2 + Real.exp (-1) ∧
      (booleanExpNegBetaK H hH 1 1).operatorTrace.re = 2 + Real.exp (-1) ∧
      booleanOccNum H hH 1 1 0 = 1 / (2 + Real.exp (-1)) ∧
      booleanOccNum H hH 1 1 1 = Real.exp (-1) / (2 + Real.exp (-1)) ∧
      booleanTotalNum H hH 1 1 = (1 + Real.exp (-1)) / (2 + Real.exp (-1)) ∧
      0 < booleanOccNum H hH 1 1 1 ∧
      booleanOccNum H hH 1 1 1 < booleanOccNum H hH 1 1 0 ∧
      booleanOccNum H hH 1 1 0 < booleanTotalNum H hH 1 1 ∧
      booleanTotalNum H hH 1 1 < 1 := by
  let e : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let lam : Fin 2 → ℝ := ![0, 1]
  let H : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) := diagPMap e lam
  have hH : IsSelfAdjoint H := isSelfAdjoint_diagPMap e lam
  have hnn : H.IsNonnegative := isNonnegative_diagPMap_of_nonneg e (fun i ↦ by
    fin_cases i <;> norm_num [lam])
  have hcr : H.HasCompactResolvent := hasCompactResolvent_of_finiteDimensional hH
  have hbd : IsSpectralBddBelow H := isSpectralBddBelow_of_isNonnegative hH hnn
  have htc : IsGibbsTraceClass H hH 1 := isGibbsTraceClass_of_finiteDimensional H hH 1
  have hev : ∀ k : Fin 2, ∃ hk : e k ∈ H.domain, H ⟨e k, hk⟩ = (lam k : ℂ) • e k :=
    diagPMap_eigenbasis e lam
  have hlim : Tendsto lam cofinite atTop := by simp
  have hspec : realSpectrum H = {0, 1} := by
    rw [(spectrum_eq_ofReal_range_eigenvalues hH e hlim hev).2]
    ext r
    simp only [Set.mem_range, Fin.exists_fin_two, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm;
      exact Or.inl h.symm; exact Or.inr h.symm]
  have hnt : (realSpectrum H).Nontrivial := by
    rw [hspec]
    exact ⟨0, by simp, 1, by simp, zero_ne_one⟩
  have hm0 : multiplicity H hH 0 = 1 := by
    rw [(spectralProj_eq_sum_rankOne hH e hlim hev 0).2]
    have hfilt : ((finite_eigenbasis_le hlim 0).toFinset.filter (fun k ↦ lam k = 0)) = {0} := by
      ext k
      fin_cases k <;> simp [lam]
    rw [hfilt, Finset.card_singleton]
  have hm1 : multiplicity H hH 1 = 1 := by
    rw [(spectralProj_eq_sum_rankOne hH e hlim hev 1).2]
    have hfilt : ((finite_eigenbasis_le hlim 1).toFinset.filter (fun k ↦ lam k = 1)) = {1} := by
      ext k
      fin_cases k <;> simp [lam]
    rw [hfilt, Finset.card_singleton]
  have hmin : ∀ k : Fin 2, minSpectrum H ≤ lam k := fun k ↦
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hbd
      (hspec ▸ by fin_cases k <;> simp [lam])
  have hζ : partitionFunc H hH 1 = 1 + Real.exp (-1) := by
    rw [partitionFunc_eq_tsum hH e hev hmin zero_le_one, tsum_fintype, Fin.sum_univ_two]
    simp [lam]
  have hZ : booleanGrandPartition H hH 1 1 = 2 + Real.exp (-1) := by
    rw [booleanGrandPartition_def, hζ]
    ring
  have htr : (booleanExpNegBetaK H hH 1 1).operatorTrace.re = 2 + Real.exp (-1) := by
    rw [← booleanGrandPartition_eq_trace H hH zero_le_one zero_le_one htc, hZ]
  have hn0 : booleanOccNum H hH 1 1 0 = 1 / (2 + Real.exp (-1)) := by
    rw [booleanOccNum_def, hm0, hζ]
    simp only [Nat.cast_one, one_mul, mul_zero, Real.exp_zero, mul_one]
    ring
  have hn1 : booleanOccNum H hH 1 1 1 = Real.exp (-1) / (2 + Real.exp (-1)) := by
    rw [booleanOccNum_def, hm1, hζ]
    simp only [Nat.cast_one, one_mul, neg_mul]
    ring
  have hN : booleanTotalNum H hH 1 1 = (1 + Real.exp (-1)) / (2 + Real.exp (-1)) := by
    rw [booleanTotalNum_def, hζ]
    ring
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 2 + Real.exp (-1) := by positivity
  refine ⟨H, hH, finrank_euclideanSpace_fin, hnn, hcr, hspec, hnt, hm0, hm1, hZ, htr, hn0, hn1,
    hN, ?_, ?_, ?_, ?_⟩
  · rw [hn1]
    positivity
  · rw [hn1, hn0]
    exact div_lt_div_of_pos_right hexp_lt hden_pos
  · rw [hn0, hN]
    exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-1)]) hden_pos
  · rw [hN, div_lt_one hden_pos]
    linarith

/-- Closed-form Boolean grand partition function for the one-mode Hamiltonian
`oneModeHamiltonian ε₀` on `ℂ`. -/
theorem booleanGrandPartition_oneModeHamiltonian (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    booleanGrandPartition (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z =
      1 + z * Real.exp (-β * ε₀) := by
  rw [booleanGrandPartition_def, partitionFunc_oneModeHamiltonian ε₀ hβ]

/-- Closed-form Boolean occupation number at eigenvalue `ε₀` for `oneModeHamiltonian ε₀` on `ℂ`.
-/
theorem booleanOccNum_oneModeHamiltonian (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    booleanOccNum (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z ε₀ =
      z * Real.exp (-β * ε₀) / (1 + z * Real.exp (-β * ε₀)) := by
  rw [booleanOccNum_def, multiplicity_oneModeHamiltonian ε₀,
    partitionFunc_oneModeHamiltonian ε₀ hβ]
  simp

/-- Closed-form total Boolean particle number for `oneModeHamiltonian ε₀` on `ℂ`. -/
theorem booleanTotalNum_oneModeHamiltonian (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    booleanTotalNum (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z =
      z * Real.exp (-β * ε₀) / (1 + z * Real.exp (-β * ε₀)) := by
  rw [booleanTotalNum_def, partitionFunc_oneModeHamiltonian ε₀ hβ]

/-- **Concrete one-mode witness** on `ℂ` (`dim = 1`) via `oneModeHamiltonian 1`: verifies the
exact operator trace `1 + exp (-1)` and shows `0 < booleanOccNum = booleanTotalNum < 1`. -/
theorem exists_booleanOneMode_witness :
    ∃ (H : ℂ →ₗ.[ℂ] ℂ) (hH : IsSelfAdjoint H),
      Module.finrank ℂ ℂ = 1 ∧
      H.IsNonnegative ∧
      H.HasCompactResolvent ∧
      booleanGrandPartition H hH 1 1 = 1 + Real.exp (-1) ∧
      (booleanExpNegBetaK H hH 1 1).operatorTrace.re = 1 + Real.exp (-1) ∧
      0 < booleanOccNum H hH 1 1 1 ∧
      booleanOccNum H hH 1 1 1 = booleanTotalNum H hH 1 1 ∧
      booleanTotalNum H hH 1 1 < 1 := by
  let H : ℂ →ₗ.[ℂ] ℂ := oneModeHamiltonian 1
  have hH : IsSelfAdjoint H := isSelfAdjoint_oneModeHamiltonian 1
  have hnn : H.IsNonnegative := isNonnegative_oneModeHamiltonian_of_nonneg zero_le_one
  have hcr : H.HasCompactResolvent := hasCompactResolvent_oneModeHamiltonian 1
  have htc : IsGibbsTraceClass H hH 1 := isGibbsTraceClass_of_finiteDimensional H hH 1
  have hZ : booleanGrandPartition H hH 1 1 = 1 + Real.exp (-1) := by
    simpa using booleanGrandPartition_oneModeHamiltonian 1 zero_le_one 1
  have htr : (booleanExpNegBetaK H hH 1 1).operatorTrace.re = 1 + Real.exp (-1) := by
    rw [← booleanGrandPartition_eq_trace H hH zero_le_one zero_le_one htc, hZ]
  have hn : booleanOccNum H hH 1 1 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
    simpa using booleanOccNum_oneModeHamiltonian 1 zero_le_one 1
  have hN : booleanTotalNum H hH 1 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
    simpa using booleanTotalNum_oneModeHamiltonian 1 zero_le_one 1
  have hden : 0 < 1 + Real.exp (-1) := by positivity
  refine ⟨H, hH, Module.finrank_self ℂ, hnn, hcr, hZ, htr, ?_, hn.trans hN.symm, ?_⟩
  · rw [hn]
    positivity
  · rw [hN, div_lt_one hden]
    linarith

end NonVacuityWitnesses

end Papers.arxiv_2209_05884
