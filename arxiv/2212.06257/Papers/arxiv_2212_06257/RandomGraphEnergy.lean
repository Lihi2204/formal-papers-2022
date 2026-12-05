module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2212_06257.GraphEnergySpectrum
import PaperLib.Probability.RandomMatrix.SemicircleLaw
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.SpectralMeasure.Tails
import TauCeti.Analysis.Matrix.SpectralMeasure.WeakConvergence

/-!
# Random Graph Energy and Semicircle Asymptotics

Random-matrix graph-energy asymptotics for Section V (, Eq. (24) and
SBM perturbation at line 505) and Appendix B (, Eqs. (B1), (B4),
and (B5)) of Böttcher and Porter, *Complex networks with complex weights* (`arXiv:2212.06257v1`).

## Source correspondence & errata

- `cplx-weights.tex`, Section V (Eqs. (23)–(24), lines 476–512)
  and Appendix B (Eqs. (B1)–(B5), lines 692–747).
- Appendix B (`cplx-weights.tex`, line 700): `erratum_appB_wigner_scaling_rademacher_witness`
  gives a Rademacher `±1` witness where `X_N / N → δ_0` weakly while
  `X_N / √N → semicircleReal 0 1` weakly.
-/

namespace Papers.arxiv_2212_06257

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability (StrictUpper semicircleReal uniformMeasure
  isProbabilityMeasure_uniformMeasure ae_mem_Ioc_uniformMeasure integral_uniformMeasure
  integrable_pow_semicircleReal wignerMatrix wignerMatrix_apply isHermitian_wignerMatrix
  ae_tendsto_spectralMeasure_wignerMatrix)
open scoped BigOperators ComplexConjugate Matrix NNReal ENNReal Topology
open scoped Papers.arxiv_2212_06257

public section

section DeterministicEnergyToolkit

private lemma graphEnergy_congr {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : graphEnergy hA = graphEnergy hB := by
  subst hAB; rfl

private lemma abs_eigenvalue_eq_norm_inner {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : M.IsHermitian) (k : V) :
    |hM.eigenvalues k| = ‖inner ℂ (hM.eigenvectorBasis k)
        (WithLp.toLp 2 (M *ᵥ (hM.eigenvectorBasis k).ofLp))‖ := by
  rw [show WithLp.toLp 2 (M *ᵥ (hM.eigenvectorBasis k).ofLp) = ((hM.eigenvalues k : ℝ) : ℂ) •
      hM.eigenvectorBasis k from by
        ext i; simpa [RCLike.real_smul_eq_coe_smul] using
          congr_fun (hM.mulVec_eigenvectorBasis k) i,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.norm_eq_one k]
  simp [Complex.norm_real]

private lemma inner_toLp_mulVec_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (x : EuclideanSpace ℂ V) :
    inner ℂ x (WithLp.toLp 2 (H *ᵥ x.ofLp)) = ∑ j : V,
      (hH.eigenvalues j : ℂ) * ((‖inner ℂ (hH.eigenvectorBasis j) x‖ ^ 2 : ℝ) : ℂ) := by
  have hx := hH.eigenvectorBasis.sum_repr' x
  rw [show WithLp.toLp 2 (H *ᵥ x.ofLp) = H.toEuclideanLin x from by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]]
  nth_rw 1 [← hx]; nth_rw 2 [← hx]; simpa [Complex.ofReal_pow] using
    hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ inner ℂ (hH.eigenvectorBasis j) x)

/-- Trace / Rayleigh-quotient upper bound: `∑ k, |⟨b_k, H b_k⟩| ≤ E(H)` for any orthonormal
basis `b`. -/
theorem sum_norm_inner_mulVec_le_graphEnergy {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    ∑ k : ι, ‖inner ℂ (b k) (WithLp.toLp 2 (H *ᵥ (b k).ofLp))‖ ≤ graphEnergy hH := by
  let e := hH.eigenvectorBasis
  calc ∑ k : ι, ‖inner ℂ (b k) (WithLp.toLp 2 (H *ᵥ (b k).ofLp))‖
      ≤ ∑ k : ι, ∑ j : V, |hH.eigenvalues j| * ‖inner ℂ (b k) (e j)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [inner_toLp_mulVec_eq_sum_eigenvalues hH (b k)]
          exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            simp [Complex.norm_real, norm_inner_symm, e]
    _ = ∑ j : V, |hH.eigenvalues j| * ∑ k : ι, ‖inner ℂ (b k) (e j)‖ ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = graphEnergy hH := by simp [graphEnergy_def, b.sum_sq_norm_inner_right, e.norm_eq_one]

/-- Subadditivity of Hermitian graph energy: `E(A + B) ≤ E(A) + E(B)`. -/
theorem graphEnergy_add_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A + B).IsHermitian := hA.add hB) :
    graphEnergy hAB ≤ graphEnergy hA + graphEnergy hB := by
  let b := hAB.eigenvectorBasis
  calc graphEnergy hAB
      = ∑ k : V, ‖inner ℂ (b k) (WithLp.toLp 2 ((A + B) *ᵥ (b k).ofLp))‖ := by
        rw [graphEnergy_def]
        exact Finset.sum_congr rfl fun k _ ↦ abs_eigenvalue_eq_norm_inner hAB k
    _ ≤ ∑ k : V, (‖inner ℂ (b k) (WithLp.toLp 2 (A *ᵥ (b k).ofLp))‖ +
          ‖inner ℂ (b k) (WithLp.toLp 2 (B *ᵥ (b k).ofLp))‖) := Finset.sum_le_sum fun k _ ↦ by
        rw [show WithLp.toLp 2 ((A + B) *ᵥ (b k).ofLp) = WithLp.toLp 2 (A *ᵥ (b k).ofLp) +
          WithLp.toLp 2 (B *ᵥ (b k).ofLp) by ext i; simp [Matrix.add_mulVec], inner_add_right]
        exact norm_add_le _ _
    _ ≤ graphEnergy hA + graphEnergy hB := by
        rw [Finset.sum_add_distrib]; exact add_le_add
          (sum_norm_inner_mulVec_le_graphEnergy hA b) (sum_norm_inner_mulVec_le_graphEnergy hB b)

/-- Real scalar homogeneity of Hermitian graph energy: `E(c A) = |c| E(A)` for `c : ℝ`. -/
theorem graphEnergy_ofReal_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (c : ℝ)
    (hAc : (((c : ℝ) : ℂ) • A).IsHermitian := isHermitian_ofReal_smul hA c) :
    graphEnergy hAc = |c| * graphEnergy hA := by
  have hle {M : Matrix V V ℂ} (hM : M.IsHermitian) (r : ℝ)
      (hMr : (((r : ℝ) : ℂ) • M).IsHermitian) : graphEnergy hMr ≤ |r| * graphEnergy hM := by
    let b := hMr.eigenvectorBasis
    rw [show graphEnergy hMr = |r| * ∑ k : V, ‖inner ℂ (b k) (WithLp.toLp 2 (M *ᵥ (b k).ofLp))‖ by
      rw [graphEnergy_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_eigenvalue_eq_norm_inner hMr k, show WithLp.toLp 2 ((((r : ℝ) : ℂ) • M) *ᵥ
          (b k).ofLp) = (r : ℂ) • WithLp.toLp 2 (M *ᵥ (b k).ofLp) by ext i; simp
            [Matrix.smul_mulVec], inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left (sum_norm_inner_mulVec_le_graphEnergy hM b) (abs_nonneg r)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [graphEnergy_congr (by simp) hAc Matrix.isHermitian_zero, graphEnergy_zero]; simp
  · refine le_antisymm (hle hA c hAc) ?_
    have hge := hle hAc c⁻¹ (isHermitian_ofReal_smul hAc c⁻¹)
    rw [graphEnergy_congr (by rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc,
      Complex.ofReal_one, one_smul]) _ hA, abs_inv] at hge
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hge

/-- Perturbation inequality for Hermitian graph energy: `|E(A) - E(B)| ≤ E(A - B)`. -/
theorem abs_graphEnergy_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A - B).IsHermitian := hA.sub hB) :
    |graphEnergy hA - graphEnergy hB| ≤ graphEnergy hAB := by
  have h1 := (graphEnergy_congr (sub_add_cancel A B) (hAB.add hB) hA) ▸ graphEnergy_add_le hAB hB
  have h2 := (graphEnergy_congr (sub_add_cancel B A) ((hB.sub hA).add hA) hB) ▸
    graphEnergy_add_le (hB.sub hA) hA
  rw [← graphEnergy_congr (by ext i j; simp : (((-1 : ℝ) : ℂ) • (A - B)) = B - A)
    (isHermitian_ofReal_smul hAB (-1)) (hB.sub hA), graphEnergy_ofReal_smul hAB (-1)] at h2
  simp only [abs_neg, abs_one, one_mul] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A real scalar multiple of a rank-one outer product `u uᴴ` is Hermitian. -/
theorem isHermitian_ofReal_smul_vecMulVec {V : Type*} (a : ℝ) (u : V → ℂ) :
    ((a : ℂ) • Matrix.vecMulVec u (star u)).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Graph energy of `(a : ℂ) • vecMulVec u (star u)` is at most
`|a| * ∑ i, Complex.normSq (u i)`. -/
theorem graphEnergy_vecMulVec_le {V : Type*} [Fintype V] [DecidableEq V] (a : ℝ) (u : V → ℂ)
    (hM : ((a : ℂ) • Matrix.vecMulVec u (star u)).IsHermitian :=
      isHermitian_ofReal_smul_vecMulVec a u) :
    graphEnergy hM ≤ |a| * ∑ i : V, Complex.normSq (u i) := by
  let b := hM.eigenvectorBasis; let uLp : EuclideanSpace ℂ V := WithLp.toLp 2 u
  have heig (k : V) : |hM.eigenvalues k| = |a| * ‖inner ℂ (b k) uLp‖ ^ 2 := by
    have hmul : WithLp.toLp 2 (((a : ℂ) • Matrix.vecMulVec u (star u)) *ᵥ (b k).ofLp) =
        ((a : ℂ) * inner ℂ uLp (b k)) • uLp := by
      ext i; simp only [Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Pi.star_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.smul_apply, uLp]
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [abs_eigenvalue_eq_norm_inner hM k, hmul, inner_smul_right, norm_mul, norm_mul,
      norm_inner_symm uLp, Complex.norm_real, Real.norm_eq_abs, mul_assoc, sq]
  exact le_of_eq <| by
    calc graphEnergy hM = |a| * ∑ k : V, ‖inner ℂ (b k) uLp‖ ^ 2 := by
          simp [graphEnergy_def, Finset.mul_sum, heig]
      _ = |a| * ∑ i : V, Complex.normSq (u i) := by
          rw [b.sum_sq_norm_inner_right uLp]
          simp [EuclideanSpace.norm_sq_eq, uLp, Complex.normSq_eq_norm_sq]

private lemma sum_eq_sum_emb {W V E : Type*} [Fintype W] [Fintype V] [AddCommMonoid E]
    (e : W ↪ V) {f : V → E} (hf : ∀ v, v ∉ Set.range e → f v = 0) :
    ∑ v : V, f v = ∑ j : W, f (e j) := by
  classical
  rw [← Finset.sum_image (f := f) (g := e) (s := Finset.univ) (fun _ _ _ _ h ↦ e.injective h)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ hf v (by simpa using hv)).symm

/-- Extending a Hermitian matrix `A` along an injection `e : W ↪ V` by zeros outside `range e`
does not increase graph energy: `E(M) ≤ E(A)`. -/
theorem graphEnergy_extendByZero_le {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (e : W ↪ V)
    {A : Matrix W W ℂ} (hA : A.IsHermitian) {M : Matrix V V ℂ} (hM : M.IsHermitian)
    (hagree : ∀ i j : W, M (e i) (e j) = A i j)
    (hzero : ∀ u v : V, (u ∉ Set.range e ∨ v ∉ Set.range e) → M u v = 0) :
    graphEnergy hM ≤ graphEnergy hA := by
  let extV (x : EuclideanSpace ℂ W) : EuclideanSpace ℂ V :=
    WithLp.toLp 2 fun v ↦ ∑ i : W, if e i = v then x.ofLp i else 0
  let resV (y : EuclideanSpace ℂ V) : EuclideanSpace ℂ W := WithLp.toLp 2 fun i ↦ y.ofLp (e i)
  have hext (x) : ‖extV x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_eq_sum_emb e
      (f := fun v ↦ ‖(extV x).ofLp v‖ ^ 2) fun v hv ↦ by
        simp [extV, Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ hv]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [extV, e.injective.eq_iff]
  have hadj (x y) : inner ℂ (extV x) y = inner ℂ x (resV y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, extV, resV, Pi.star_apply]; simp_rw [star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (e i) (fun v _ hv ↦ by simp [hv.symm]) (by simp)]; simp
  have hquad (y) : inner ℂ y (WithLp.toLp 2 (M *ᵥ y.ofLp)) =
      inner ℂ (resV y) (WithLp.toLp 2 (A *ᵥ (resV y).ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, resV, Pi.star_apply]
    rw [sum_eq_sum_emb e (f := fun u ↦ (∑ v : V, M u v * y.ofLp v) * star (y.ofLp u)) fun u hu ↦
      mul_eq_zero.mpr <| .inl <| Finset.sum_eq_zero fun v _ ↦ by rw [hzero u v (.inl hu), zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * star (y.ofLp (e i))) ?_
    rw [sum_eq_sum_emb e (f := fun v ↦ M (e i) v * y.ofLp v) fun v hv ↦ by
      rw [hzero (e i) v (.inr hv), zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hagree i j]
  let b := hM.eigenvectorBasis; let eA := hA.eigenvectorBasis
  calc graphEnergy hM = ∑ r : V, |hM.eigenvalues r| := graphEnergy_def hM
    _ ≤ ∑ r : V, ∑ k : W, |hA.eigenvalues k| * ‖inner ℂ (extV (eA k)) (b r)‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [abs_eigenvalue_eq_norm_inner hM r, hquad (b r),
            inner_toLp_mulVec_eq_sum_eigenvalues hA (resV (b r))]
          exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
            simp [Complex.norm_real, hadj (eA k) (b r), eA]
    _ = ∑ k : W, |hA.eigenvalues k| * ∑ r : V, ‖inner ℂ (b r) (extV (eA k))‖ ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, norm_inner_symm]
    _ = graphEnergy hA := by simp [graphEnergy_def, b.sum_sq_norm_inner_right, hext, eA.norm_eq_one]

/-- Skew-symmetric imaginary matrix with upper-triangular entries `b * I`, lower-triangular
entries `-b * I`, and zero diagonal. -/
def skewAllOnes (b : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
  if i.val < j.val then (b : ℂ) * Complex.I else if j.val < i.val then -(b : ℂ) * Complex.I else 0

theorem skewAllOnes_def (b : ℝ) (n : ℕ) : skewAllOnes b n = Matrix.of fun i j ↦
    if i.val < j.val then (b : ℂ) * Complex.I
    else if j.val < i.val then -(b : ℂ) * Complex.I else 0 := by unfold skewAllOnes; rfl

@[simp] theorem skewAllOnes_apply (b : ℝ) (n : ℕ) (i j : Fin n) : skewAllOnes b n i j =
    if i.val < j.val then (b : ℂ) * Complex.I
    else if j.val < i.val then -(b : ℂ) * Complex.I else 0 := by rw [skewAllOnes_def]; simp

theorem skewAllOnes_isHermitian (b : ℝ) (n : ℕ) : (skewAllOnes b n).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, skewAllOnes_apply, Complex.star_def]
  rcases lt_trichotomy i.val j.val with h | h | h <;> simp [h, h.not_gt]

private lemma isHermitian_mask {V : Type*} (M : Matrix V V ℂ) (hM : M.IsHermitian)
    (P : V → Prop) [DecidablePred P] :
    (Matrix.of fun i j ↦ if P i ∧ P j then M i j else 0).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, and_comm (a := P j)]
  split_ifs <;> [exact congrFun (congrFun hM.eq i) j; exact star_zero ℂ]

private lemma graphEnergy_skewAllOnes_mask_le {b : ℝ} {n k : ℕ} (e : Fin k ↪ Fin n)
    (P : Fin n → Prop) [DecidablePred P] (hlt : ∀ i j : Fin k, (e i).1 < (e j).1 ↔ i.1 < j.1)
    (hP : ∀ i, P (e i)) (hrange : ∀ u, P u → u ∈ Set.range e) :
    graphEnergy (isHermitian_mask (skewAllOnes b n) (skewAllOnes_isHermitian b n) P) ≤
      graphEnergy (skewAllOnes_isHermitian b k) :=
  graphEnergy_extendByZero_le e (skewAllOnes_isHermitian b k) _ (fun i j ↦ by
      simp only [Matrix.of_apply, hP i, hP j, and_self, ↓reduceIte, skewAllOnes_apply, hlt])
    fun u v huv ↦ ite_eq_right_iff.mpr fun ⟨hu, hv⟩ ↦
      False.elim <| huv.elim (· (hrange u hu)) (· (hrange v hv))

/-- Dyadic bound on the graph energy of `skewAllOnes b n`:
`E(skewAllOnes b n) ≤ |b| n ⌈log₂ n⌉`. -/
theorem graphEnergy_skewAllOnes_le (b : ℝ) (n : ℕ) :
    graphEnergy (skewAllOnes_isHermitian b n) ≤ |b| * (n : ℝ) * (Nat.clog 2 n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · interval_cases n
      · simp [graphEnergy_def]
      · rw [graphEnergy_congr (by ext i j; fin_cases i; fin_cases j; simp : skewAllOnes b 1 = 0)
          _ Matrix.isHermitian_zero, graphEnergy_zero]; simp
    · let m : ℕ := n / 2; have hm_lt : m < n := Nat.div_lt_self (by omega) one_lt_two
      have hrm_lt : n - m < n := Nat.sub_lt (by omega) (Nat.div_pos hn2 zero_lt_two)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos one_lt_two hn2).ne'
      have hp := Nat.le_pow_clog one_lt_two n; rw [hk, pow_succ'] at hp
      have hcl : Nat.clog 2 m ≤ k ∧ Nat.clog 2 (n - m) ≤ k :=
        ⟨(Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega),
          (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)⟩
      let ML := Matrix.of fun i j : Fin n ↦ if i.1 < m ∧ j.1 < m then skewAllOnes b n i j else 0
      let MR := Matrix.of fun i j : Fin n ↦ if m ≤ i.1 ∧ m ≤ j.1 then skewAllOnes b n i j else 0
      let wM : Fin n → ℂ := fun i ↦ if i.1 < m then 1 else -Complex.I
      let wP : Fin n → ℂ := fun i ↦ if i.1 < m then 1 else Complex.I
      let C1 := ((b / 2 : ℝ) : ℂ) • Matrix.vecMulVec wM (star wM)
      let C2 := ((-b / 2 : ℝ) : ℂ) • Matrix.vecMulVec wP (star wP)
      have hML := isHermitian_mask (skewAllOnes b n) (skewAllOnes_isHermitian b n) (·.1 < m)
      have hMR := isHermitian_mask (skewAllOnes b n) (skewAllOnes_isHermitian b n) (m ≤ ·.1)
      have hC1 := isHermitian_ofReal_smul_vecMulVec (b / 2) wM
      have hC2 := isHermitian_ofReal_smul_vecMulVec (-b / 2) wP
      have hdecomp : ML + MR + (C1 + C2) = skewAllOnes b n := by
        ext i j; simp only [Matrix.add_apply, ML, MR, C1, C2, Matrix.of_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_neg, wM, wP, Pi.star_apply, Complex.star_def, skewAllOnes_apply]
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp [hi, hj, not_le.mpr hi]; ring
        · have := lt_of_lt_of_le hi (not_lt.mp hj)
          simp [hi, hj, not_lt.mp hj, this, not_le.mpr hi]; ring
        · have hji := lt_of_lt_of_le hj (not_lt.mp hi)
          simp [hi, hj, not_lt.mp hi, hji, not_lt.mpr hji.le, not_le.mpr hj]; ring
        · simp [hi, hj, not_lt.mp hi, not_lt.mp hj]; ring
      have hC_le (c : ℝ) (w : Fin n → ℂ) (hw : ∀ i, Complex.normSq (w i) = 1)
          (hC : ((c : ℂ) • Matrix.vecMulVec w (star w)).IsHermitian) :
          graphEnergy hC ≤ |c| * (n : ℝ) :=
        (graphEnergy_vecMulVec_le c w hC).trans_eq (by simp [hw])
      have hEL : graphEnergy hML ≤ graphEnergy (skewAllOnes_isHermitian b m) :=
        graphEnergy_skewAllOnes_mask_le ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext
          (Fin.mk.inj h)⟩ (·.1 < m) (fun _ _ ↦ .rfl) (·.isLt) fun u hu ↦ ⟨⟨u.1, hu⟩, rfl⟩
      have hER : graphEnergy hMR ≤ graphEnergy (skewAllOnes_isHermitian b (n - m)) :=
        graphEnergy_skewAllOnes_mask_le ⟨fun i ↦ ⟨m + i.1, by omega⟩, fun _ _ h ↦ Fin.ext
          (by have := Fin.mk.inj h; omega)⟩ (m ≤ ·.1) (fun _ _ ↦ Nat.add_lt_add_iff_left)
          (fun _ ↦ Nat.le_add_right _ _) fun u hu ↦ ⟨⟨u.1 - m, by omega⟩, Fin.ext
            (by change m + (u.1 - m) = u.1; omega)⟩
      calc graphEnergy (skewAllOnes_isHermitian b n)
          ≤ graphEnergy hML + graphEnergy hMR + (graphEnergy hC1 + graphEnergy hC2) := by
            rw [← graphEnergy_congr hdecomp ((hML.add hMR).add (hC1.add hC2)) _]
            exact (graphEnergy_add_le (hML.add hMR) (hC1.add hC2)).trans
              (add_le_add (graphEnergy_add_le hML hMR) (graphEnergy_add_le hC1 hC2))
        _ ≤ |b| * (m : ℝ) * (k : ℝ) + |b| * ((n - m : ℕ) : ℝ) * (k : ℝ) +
              (|b| / 2 * (n : ℝ) + |b| / 2 * (n : ℝ)) := add_le_add
            (add_le_add (hEL.trans ((ih m hm_lt).trans (by gcongr; exact hcl.1)))
              (hER.trans ((ih (n - m) hrm_lt).trans (by gcongr; exact hcl.2))))
            (add_le_add ((hC_le _ _ (fun i ↦ by by_cases hi : i.1 < m <;> simp [wM, hi])
                hC1).trans_eq (by rw [abs_div]; norm_num))
              ((hC_le _ _ (fun i ↦ by by_cases hi : i.1 < m <;> simp [wP, hi]) hC2).trans_eq
                (by rw [abs_div, abs_neg]; norm_num)))
        _ = |b| * (n : ℝ) * (Nat.clog 2 n : ℝ) := by
            have hsub : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hm_lt.le]; ring
            rw [hk, Nat.cast_succ]; linear_combination hsub * (|b| * (k : ℝ))

private lemma pow_four_le_64_mul_two_pow : ∀ k : ℕ, k ^ 4 ≤ 64 * 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := pow_four_le_64_mul_two_pow k; rcases lt_or_ge k 6 with hk | hk
    · interval_cases k <;> norm_num
    · have : 6 * k ^ 3 ≤ k ^ 4 ∧ 6 * k ^ 2 ≤ k ^ 3 ∧ 6 * k ≤ k ^ 2 := ⟨(Nat.mul_le_mul_right _
        hk).trans_eq (by ring), (Nat.mul_le_mul_right _ hk).trans_eq (by ring),
        (Nat.mul_le_mul_right _ hk).trans_eq (by ring)⟩
      have h4 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
        have h : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := (by ring); omega
      exact (h4.trans (Nat.mul_le_mul_left 2 ih)).trans_eq (by rw [pow_succ]; ring)

/-- The `O(n log n)` skew-mean energy bound vanishes under `n^{-3/2}` scaling as `n → ∞`. -/
theorem tendsto_inv_rpow_three_halves_mul_clog (b : ℝ) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) *
      (|b| * (n + 1 : ℝ) * (Nat.clog 2 (n + 1) : ℝ))) atTop (𝓝 0) := by
  simp_rw [show ∀ n : ℕ, (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) * (|b| * (n + 1 : ℝ) *
      (Nat.clog 2 (n + 1) : ℝ)) = |b| * ((Nat.clog 2 (n + 1) : ℝ) / Real.sqrt (n + 1 : ℝ)) from
    fun n ↦ by have hn : (0 : ℝ) < n + 1 := by positivity
               rw [Real.rpow_neg hn.le, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
                 Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]; field_simp [hn.ne']]
  suffices h : Tendsto (fun n : ℕ ↦ (Nat.clog 2 (n + 1) : ℝ) / Real.sqrt (n + 1 : ℝ)) atTop
      (𝓝 0) by simpa only [mul_zero] using h.const_mul |b|
  have h4 : Tendsto (fun n : ℕ ↦ ((Nat.clog 2 (n + 1) : ℝ) / Real.sqrt (n + 1 : ℝ)) ^ 4)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) <| by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul (128 : ℝ)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hclog_pow4 : (Nat.clog 2 (n + 1) : ℝ) ^ 4 ≤ 128 * (n + 1 : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 1)
        have h2pow : 2 ^ Nat.clog 2 (n + 1) ≤ 2 * (n + 1) := by cases hc : Nat.clog 2 (n + 1) with
          | zero => omega | succ k => simp [hc, pow_succ'] at hlt ⊢; omega
        exact_mod_cast (pow_four_le_64_mul_two_pow _).trans (by omega)
    rw [div_pow, show (Real.sqrt (n + 1 : ℝ)) ^ 4 = (n + 1 : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn.le], div_le_iff₀ (pow_pos hn 2)]
    exact hclog_pow4.trans_eq (by dsimp only [Function.comp_def]; field_simp [hn.ne'])
  rw [Metric.tendsto_atTop] at h4 ⊢; intro ε hε; obtain ⟨N, hN⟩ := h4 (ε ^ 4) (pow_pos hε 4)
  refine ⟨N, fun n hn ↦ ?_⟩; have hdn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdn ⊢
  exact lt_of_pow_lt_pow_left₀ 4 hε.le hdn

private lemma trace_sq_re_eq_sum_normSq {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) :
    (B ^ 2).trace.re = ∑ i : V, ∑ j : V, Complex.normSq (B i j) := by
  rw [sq, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : B j i = starRingEnd ℂ (B i j) := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using (congrFun (congrFun hB.eq j) i).symm
  rw [hji, Complex.mul_conj, Complex.ofReal_re]

/-- Frobenius / Cauchy–Schwarz upper bound on Hermitian graph energy:
`E(B) ≤ √|V| * √(∑_{i, j} |B_{ij}|^2)`. -/
theorem graphEnergy_le_sqrt_card_mul_frobenius {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) :
    graphEnergy hB ≤ Real.sqrt (Fintype.card V) *
      Real.sqrt (∑ i : V, ∑ j : V, Complex.normSq (B i j)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ))
    (fun i ↦ |hB.eigenvalues i|)
  have htr : ∑ i : V, |hB.eigenvalues i| ^ 2 = ∑ i : V, ∑ j : V, Complex.normSq (B i j) := by
    simp_rw [sq_abs]; have hpow := congrArg Complex.re (hB.trace_pow_eq_sum_eigenvalues_pow 2)
    rw [trace_sq_re_eq_sum_normSq hB, Complex.re_sum] at hpow
    simpa [← Complex.ofReal_pow] using hpow.symm
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [← graphEnergy_def hB, htr] at hcs
  rw [← Real.sqrt_sq (graphEnergy_nonneg hB), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

private lemma charpoly_eq_prod_sub_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : M.IsHermitian) :
    M.charpoly = ((Finset.univ.val.map fun k : V ↦ (hM.eigenvalues k : ℂ)).map
      fun a ↦ Polynomial.X - Polynomial.C a).prod := by
  simpa [RCLike.ofReal_eq_complex_ofReal, Multiset.map_map, Function.comp_def] using hM.charpoly_eq

/-- Block-diagonal additivity of Hermitian graph energy:
`E(fromBlocks W₁ 0 0 W₂) = E(W₁) + E(W₂)`. -/
theorem graphEnergy_fromBlocks {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {W₁ : Matrix V₁ V₁ ℂ} {W₂ : Matrix V₂ V₂ ℂ}
    (hW₁ : W₁.IsHermitian) (hW₂ : W₂.IsHermitian)
    (hdiag : (Matrix.fromBlocks W₁ 0 0 W₂).IsHermitian :=
      Matrix.isHermitian_fromBlocks_iff.mpr ⟨hW₁, by simp, by simp, hW₂⟩) :
    graphEnergy hdiag = graphEnergy hW₁ + graphEnergy hW₂ := by
  have hprod : ((Finset.univ.val.map fun k : V₁ ⊕ V₂ ↦ (hdiag.eigenvalues k : ℂ)).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod =
      (((Finset.univ.val.map fun i : V₁ ↦ (hW₁.eigenvalues i : ℂ)) +
        (Finset.univ.val.map fun j : V₂ ↦ (hW₂.eigenvalues j : ℂ))).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.map_add, Multiset.prod_add]
    rw [← charpoly_eq_prod_sub_eigenvalues hdiag, ← charpoly_eq_prod_sub_eigenvalues hW₁,
      ← charpoly_eq_prod_sub_eigenvalues hW₂, Matrix.charpoly_fromBlocks_zero₂₁ W₁ 0 W₂]
  have hroots := congrArg Polynomial.roots hprod
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hmult : Finset.univ.val.map hdiag.eigenvalues =
      Finset.univ.val.map hW₁.eigenvalues + Finset.univ.val.map hW₂.eigenvalues :=
    Multiset.map_injective Complex.ofReal_injective
      (by simpa [Multiset.map_add, Multiset.map_map] using hroots)
  have hsum := congrArg (fun m : Multiset ℝ ↦ (m.map abs).sum) hmult
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def] at hsum
  simpa only [graphEnergy_def, Finset.sum_eq_multiset_sum] using hsum

/-- Stochastic-block-model (SBM) energy perturbation bound (`cplx-weights.tex:505`): if
`W = fromBlocks W₁ 0 0 W₂ + B` with Hermitian inter-block perturbation `B`, then
`|E(W) - (E(W₁) + E(W₂))| ≤ √(N₁ + N₂) * √(∑_{i, j} |B_{ij}|^2)`. -/
theorem sbm_block_energy_perturbation {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {W₁ : Matrix V₁ V₁ ℂ} {W₂ : Matrix V₂ V₂ ℂ} {B : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℂ}
    (hW₁ : W₁.IsHermitian) (hW₂ : W₂.IsHermitian) (hB : B.IsHermitian)
    (hW : (Matrix.fromBlocks W₁ 0 0 W₂ + B).IsHermitian :=
      (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hW₁, by simp, by simp, hW₂⟩).add hB) :
    |graphEnergy hW - (graphEnergy hW₁ + graphEnergy hW₂)| ≤
      Real.sqrt (Fintype.card V₁ + Fintype.card V₂) *
        Real.sqrt (∑ i : V₁ ⊕ V₂, ∑ j : V₁ ⊕ V₂, Complex.normSq (B i j)) := by
  let hdiag : (Matrix.fromBlocks W₁ 0 0 W₂).IsHermitian :=
    Matrix.isHermitian_fromBlocks_iff.mpr ⟨hW₁, by simp, by simp, hW₂⟩
  have h1 := abs_graphEnergy_sub_le hW hdiag
  rw [graphEnergy_fromBlocks hW₁ hW₂ hdiag,
    graphEnergy_congr (add_sub_cancel_left _ _) (hW.sub hdiag) hB] at h1
  exact h1.trans <| (graphEnergy_le_sqrt_card_mul_frobenius hB).trans_eq (by simp)

/-- Off-diagonal SBM block-energy perturbation bound (`cplx-weights.tex:505`) for
`W = fromBlocks W₁ C Cᴴ W₂`:
`|E(W) - (E(W₁) + E(W₂))| ≤ √(N₁ + N₂) * √(2 * ∑_{i, j} |C_{ij}|^2)`. -/
theorem sbm_block_energy_offDiag_perturbation {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {W₁ : Matrix V₁ V₁ ℂ} {W₂ : Matrix V₂ V₂ ℂ} (C : Matrix V₁ V₂ ℂ)
    (hW₁ : W₁.IsHermitian) (hW₂ : W₂.IsHermitian)
    (hW : (Matrix.fromBlocks W₁ C Cᴴ W₂).IsHermitian :=
      Matrix.isHermitian_fromBlocks_iff.mpr ⟨hW₁, rfl, Matrix.conjTranspose_conjTranspose C, hW₂⟩) :
    |graphEnergy hW - (graphEnergy hW₁ + graphEnergy hW₂)| ≤
      Real.sqrt (Fintype.card V₁ + Fintype.card V₂) *
        Real.sqrt (2 * ∑ i : V₁, ∑ j : V₂, Complex.normSq (C i j)) := by
  let B : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℂ := Matrix.fromBlocks 0 C Cᴴ 0
  have hB : B.IsHermitian := Matrix.isHermitian_fromBlocks_iff.mpr
    ⟨Matrix.isHermitian_zero, rfl, Matrix.conjTranspose_conjTranspose C, Matrix.isHermitian_zero⟩
  have hB_norm : ∑ i : V₁ ⊕ V₂, ∑ j : V₁ ⊕ V₂, Complex.normSq (B i j) =
      2 * ∑ i : V₁, ∑ j : V₂, Complex.normSq (C i j) := by
    simp only [Fintype.sum_sum_type, B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero,
      Finset.sum_const_zero, zero_add, add_zero, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.normSq_conj]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), two_mul]
  have hpert := sbm_block_energy_perturbation hW₁ hW₂ hB
    ((Matrix.isHermitian_fromBlocks_iff.mpr ⟨hW₁, by simp, by simp, hW₂⟩).add hB)
  rwa [graphEnergy_congr (by ext (i | i) (j | j) <;> simp [B]) _ hW, hB_norm] at hpert

end DeterministicEnergyToolkit

section SemicircleGraphEnergyLimit

private lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = x⁻¹ * (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]

private lemma integrable_spectralMeasure_of_continuous {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (A.spectralMeasure hA : Measure ℝ) := by
  let M : ℝ := ∑ k : V, |f (hA.eigenvalues k)|
  refine (MemLp.of_bound hf.aestronglyMeasurable M (ae_iff.mpr ?_)).integrable one_le_two
  have hm : MeasurableSet {x : ℝ | M < |f x|} :=
    measurableSet_lt measurable_const (continuous_abs.comp hf).measurable
  rw [show {x : ℝ | ¬ ‖f x‖ ≤ M} = {x : ℝ | M < |f x|} by ext x; simp [Real.norm_eq_abs],
    Matrix.spectralMeasure_apply A hA hm, Finset.sum_eq_zero fun k _ ↦
      Set.indicator_of_notMem (not_lt.mpr <| Finset.single_le_sum
        (fun i _ ↦ abs_nonneg (f (hA.eigenvalues i))) (Finset.mem_univ k)) _, mul_zero]

/-- If the empirical spectral measures of Hermitian matrices `A i` converge weakly along `l` to
`semicircleReal 0 v` and their normalized second spectral moments `(card)⁻¹ Re Tr(A i ^ 2)` are
eventually bounded by `C`, then `∫ |x| dμ_i → erNormalizedEnergyFactor (v : ℝ)`. -/
theorem tendsto_integral_abs_spectralMeasure_of_tendsto_of_trace_sq_le
    {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    [∀ i, Nonempty (d i)] {l : Filter ι}
    (A : ∀ i, Matrix (d i) (d i) ℂ) (hA : ∀ i, (A i).IsHermitian) {v : ℝ≥0} {C : ℝ}
    (htend : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l
      (nhds (semicircleReal 0 v).toProbabilityMeasure))
    (hbound : ∀ᶠ i in l, (Fintype.card (d i) : ℝ)⁻¹ * ((A i) ^ 2).trace.re ≤ C) :
    Tendsto (fun i ↦ ∫ x, |x| ∂((A i).spectralMeasure (hA i) : Measure ℝ)) l
      (nhds (erNormalizedEnergyFactor (v : ℝ))) := by
  let sc := semicircleReal 0 v
  have hv_sq : v = ⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ :=
    Subtype.ext (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  rw [← show ∫ x, |x| ∂sc = erNormalizedEnergyFactor (v : ℝ) by
    dsimp [sc]; conv_lhs => rw [hv_sq]
    rw [integral_abs_semicircleReal (Real.sqrt_nonneg _), erNormalizedEnergyFactor_def],
    Metric.tendsto_nhds]; intro ε hε
  let C₀ : ℝ := max C 0; let R : ℝ := 6 * (C₀ + (v : ℝ)) / ε + 1; have hR : 0 < R := by positivity
  have hdiv_lt {x : ℝ} (_ : 0 ≤ x) (_ : x ≤ C₀ + (v : ℝ)) : x / R < ε / 3 := by
    rw [div_lt_iff₀ hR]; nlinarith [(div_lt_iff₀ hε).mp (lt_add_one (6 * (C₀ + (v : ℝ)) / ε))]
  let fR := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ min |x| R)
    (continuous_abs.min continuous_const) R fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) hR.le)]; exact min_le_right _ _
  let S : Set ℝ := {x : ℝ | R ≤ |x|}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have htrunc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ |x|) μ) :
      |∫ x, |x| ∂μ - ∫ x, fR x ∂μ| ≤ ∫ x in S, |x| ∂μ := by
    have hfR := BoundedContinuousFunction.integrable μ fR
    rw [← integral_sub hint hfR, abs_of_nonneg (integral_nonneg fun x ↦ by
      change 0 ≤ |x| - min |x| R; linarith [min_le_left |x| R]), ← integral_indicator hS]
    refine integral_mono (hint.sub hfR) (hint.indicator hS) fun x ↦ ?_
    change |x| - min |x| R ≤ S.indicator (fun x ↦ |x|) x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, min_eq_right hx]; linarith
    · rw [Set.indicator_of_notMem hx, min_eq_left (lt_of_not_ge hx).le, sub_self]
  have hint_sc : Integrable (fun x : ℝ ↦ |x|) sc :=
    ((integrable_pow_semicircleReal 0 v 2).add (integrable_const 1)).mono'
      continuous_abs.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs, Pi.add_apply]; nlinarith [abs_nonneg x, sq_abs x])
  have hsc_tail : ∫ x in S, |x| ∂sc < ε / 3 := by
    have hmono := integral_mono (hint_sc.indicator hS)
      ((integrable_pow_semicircleReal 0 v 2).div_const R) fun x ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, le_div_iff₀ hR]
          simpa [sq, mul_comm, sq_abs] using mul_le_mul_of_nonneg_left hx (abs_nonneg x)
        · rw [Set.indicator_of_notMem hx]; exact div_nonneg (sq_nonneg x) hR.le
    have hsc_sq : ∫ x, x ^ 2 ∂sc = (v : ℝ) := by
      dsimp [sc]; conv_lhs => rw [hv_sq]
      rw [integral_sq_semicircleReal, Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [integral_indicator hS, integral_div, hsc_sq] at hmono
    exact hmono.trans_lt (hdiv_lt (NNReal.coe_nonneg v) (le_add_of_nonneg_left (le_max_right C 0)))
  filter_upwards [hbound, Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) fR) (ε / 3)
    (by positivity)] with i hi hwi
  let μi : Measure ℝ := (A i).spectralMeasure (hA i)
  have htail_i : ∫ x in S, |x| ∂μi < ε / 3 := by
    have h1 := Matrix.setIntegral_abs_pow_spectralMeasure_le_trace_pow (A i) (hA i)
      (p := 1) (k := 1) (by omega) hR
    simp only [pow_one, mul_one, Nat.add_one_sub_one, RCLike.re_to_complex] at h1
    exact h1.trans_lt ((div_le_div_of_nonneg_right (hi.trans (le_max_left C 0)) hR.le).trans_lt
      (hdiv_lt (le_max_right C 0) (le_add_of_nonneg_right (NNReal.coe_nonneg v))))
  have ht_i := htrunc μi (integrable_spectralMeasure_of_continuous (hA i) continuous_abs)
  have ht_sc := htrunc sc hint_sc
  dsimp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] at hwi
  rw [Real.dist_eq] at hwi ⊢
  have h1 := abs_sub_le (∫ x, |x| ∂μi) (∫ x, fR x ∂μi) (∫ x, |x| ∂sc)
  have h2 := abs_sub_le (∫ x, fR x ∂μi) (∫ x, fR x ∂sc) (∫ x, |x| ∂sc)
  rw [abs_sub_comm (∫ x, fR x ∂sc)] at h2; linarith

/-- Weak convergence of probability measures on `ℝ` to `Measure.dirac 0` whenever their second
moments converge to `0`. -/
theorem tendsto_dirac_zero_of_tendsto_integral_sq {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure ℝ)
    (hint : ∀ i, Integrable (fun x : ℝ ↦ x ^ 2) (μs i : Measure ℝ))
    (htend : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (nhds 0)) :
    Tendsto μs l (nhds (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk, integral_dirac]
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0))
    (ε / 2) (half_pos hε)
  let K : ℝ := 2 * ‖f‖ / δ ^ 2; have hK : 0 ≤ K := by positivity
  have hpt (x : ℝ) : |f x - f 0| ≤ ε / 2 + K * x ^ 2 := by
    by_cases hx : |x| < δ
    · have hfx := (hball (by simpa [Real.dist_eq] using hx)).le
      rw [Real.dist_eq] at hfx; linarith [mul_nonneg hK (sq_nonneg x)]
    · have hfx : |f x - f 0| ≤ 2 * ‖f‖ := (abs_sub _ _).trans (by
        linarith [Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x,
          Real.norm_eq_abs (f 0) ▸ f.norm_coe_le_norm 0])
      have hx2 : 2 * ‖f‖ ≤ K * x ^ 2 :=
        (le_mul_of_one_le_right (by positivity) <| (one_le_div (sq_pos_of_pos hδ)).mpr <|
          (sq_abs x) ▸ pow_le_pow_left₀ hδ.le (not_lt.mp hx) 2).trans_eq (by dsimp [K]; ring)
      linarith
  filter_upwards [Metric.tendsto_nhds.mp htend (ε / (2 * (K + 1))) (by positivity)] with i hi
  have hint_sub : ∫ x, (f x - f 0) ∂(μs i : Measure ℝ) = ∫ x, f x ∂(μs i : Measure ℝ) - f 0 := by
    rw [integral_sub (BoundedContinuousFunction.integrable _ f) (integrable_const (f 0)),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hrhs := integral_add (μ := (μs i : Measure ℝ)) (integrable_const (ε / 2))
    ((hint i).const_mul K)
  have hbound : |∫ x, f x ∂(μs i : Measure ℝ) - f 0| ≤
      ε / 2 + K * ∫ x, x ^ 2 ∂(μs i : Measure ℝ) :=
    hint_sub ▸ abs_integral_le_integral_abs.trans
      ((integral_mono
        ((BoundedContinuousFunction.integrable _ f).sub (integrable_const (f 0))).abs
        ((integrable_const (ε / 2)).add ((hint i).const_mul K)) hpt).trans_eq <| by
        dsimp only [Pi.add_apply]; rw [hrhs, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul, integral_const_mul])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hi
  rw [Real.dist_eq]; nlinarith [mul_le_mul_of_nonneg_left hi.le hK,
    show (K + 1) * (ε / (2 * (K + 1))) = ε / 2 by field_simp [show K + 1 ≠ 0 by positivity]]

private lemma tau_wignerMatrix_eq {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : TauCeti.wignerMatrix ξ η n ω = wignerMatrix ξ η n ω := by
  ext i j; rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h, wignerMatrix_apply]
  · have heq : i = j := Fin.ext h; subst heq; simp [wignerMatrix_apply]
  · simp [h, h.not_gt, wignerMatrix_apply]

private lemma integral_pow_norm_le_of_ae_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {B : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ B) (k : ℕ) : ∫ ω, ‖f ω‖ ^ k ∂P ≤ B ^ k :=
  (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (integrable_const (B ^ k)) (hb.mono fun _ h ↦ pow_le_pow_left₀ (norm_nonneg _) h k)).trans_eq
    (by simp)

/-- **Appendix B, Eq. (B1) and truncated graph-energy limit for bounded Wigner matrices:**
under independent centered off-diagonal entries of variance `v` and bounded entries
`‖ξ ij ω‖ ≤ B`, `|η i ω| ≤ B` a.s., `P`-almost surely:
(a) `(wignerMatrix ξ η (n + 1) ω).spectralMeasure` converges weakly to `semicircleReal 0 v`,
(b) `(n + 1)^(-3/2) * graphEnergy (unnormalizedWignerMatrix ξ η (n + 1) ω)` converges to
    `erNormalizedEnergyFactor (v : ℝ)`, and
(c) `((n + 1)⁻¹ • unnormalizedWignerMatrix ξ η (n + 1) ω).spectralMeasure` converges weakly to
    `Measure.dirac 0`. -/
theorem ae_tendsto_spectralMeasure_and_graphEnergy_boundedWigner
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} {B : ℝ} {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_meas : ∀ ij, AEStronglyMeasurable (ξ ij) P) (hξ_bound : ∀ ij, ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v)
    (hη_meas : ∀ i, AEStronglyMeasurable (η i) P) (hη_bound : ∀ i, ∀ᵐ ω ∂P, |η i ω| ≤ B) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (isHermitian_wignerMatrix ξ η (n + 1) ω))
        atTop (nhds (semicircleReal 0 v).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          graphEnergy (isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω))
        atTop (nhds (erNormalizedEnergyFactor (v : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η
            (n + 1) ω).spectralMeasure (isHermitian_ofReal_smul
            (isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω) ((n + 1 : ℕ) : ℝ)⁻¹))
        atTop (nhds (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  let B₀ : ℝ := max B 0
  have hξB0 (ij) : ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B₀ := (hξ_bound ij).mono fun _ h ↦ h.trans (le_max_left _ _)
  have hηB0 (i) : ∀ᵐ ω ∂P, ‖η i ω‖ ≤ B₀ :=
    (hη_bound i).mono fun _ h ↦ (Real.norm_eq_abs _).trans_le (h.trans (le_max_left _ _))
  have hae_sc := ae_tendsto_spectralMeasure_wignerMatrix hindep
    (fun ij ↦ MemLp.of_bound (hξ_meas ij) B₀ (hξB0 ij)) hξ_mean hξ_var
    (fun ij ↦ integral_pow_norm_le_of_ae_le (hξB0 ij) 4)
    (fun i ↦ MemLp.of_bound (hη_meas i) B₀ (hηB0 i))
    (fun i ↦ by simpa [sq_abs] using integral_pow_norm_le_of_ae_le (hηB0 i) 2)
  filter_upwards [hae_sc, ae_all_iff.mpr hξB0, ae_all_iff.mpr hηB0] with ω hsc hξB hηB
  let X (n : ℕ) := unnormalizedWignerMatrix ξ η (n + 1) ω
  let hX (n : ℕ) := isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω
  let W (n : ℕ) := wignerMatrix ξ η (n + 1) ω
  let hW (n : ℕ) := isHermitian_wignerMatrix ξ η (n + 1) ω
  have heq (n : ℕ) : W n = (((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • X n := by
    simpa [W, X] using wignerMatrix_eq_inv_sqrt_smul_unnormalized ξ η (n + 1) ω
  have hsc' : Tendsto (fun n ↦ (W n).spectralMeasure (hW n)) atTop
      (nhds (semicircleReal 0 v).toProbabilityMeasure) := hsc.congr fun n ↦
    Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly (tau_wignerMatrix_eq ..))
  have hsum_normSq (n : ℕ) : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Complex.normSq (X n i j) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * B₀ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (by
      dsimp only [X]; rw [unnormalizedWignerMatrix_apply, Complex.normSq_eq_norm_sq]
      split_ifs <;> [exact pow_le_pow_left₀ (norm_nonneg _) (hξB _) 2;
        (rw [norm_star]; exact pow_le_pow_left₀ (norm_nonneg _) (hξB _) 2);
        (rw [Complex.norm_real]; exact pow_le_pow_left₀ (norm_nonneg _) (hηB _) 2)] :
      Complex.normSq (X n i j) ≤ B₀ ^ 2)).trans_eq (by simp [sq]; ring)
  have hsm_sq (n : ℕ) (c : ℝ) (hS : (((c : ℝ) : ℂ) • X n).IsHermitian) :
      ∫ x : ℝ, x ^ 2 ∂(((((c : ℝ) : ℂ) • X n).spectralMeasure hS : Measure ℝ)) ≤
        c ^ 2 * ((n + 1 : ℕ) : ℝ) * B₀ ^ 2 := by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [integral_sq_spectralMeasure_smul (hX n) c hS, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (hsum_normSq n) (by positivity)).trans_eq
      (by field_simp [hn.ne'])
  have hwig_tr (n : ℕ) : (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ * ((W n) ^ 2).trace.re ≤ B₀ ^ 2 := by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let hS := isHermitian_ofReal_smul (hX n) (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹
    have hm1 := Matrix.integral_pow_spectralMeasure (W n) (hW n) 2
    have hspec_eq : ((W n).spectralMeasure (hW n) : Measure ℝ) =
        ((((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • X n).spectralMeasure hS :=
      congrArg Subtype.val (Matrix.spectralMeasure_eq_of_charpoly_eq _ _
        (congrArg Matrix.charpoly (heq n)))
    rw [RCLike.re_to_complex] at hm1; rw [← hm1, hspec_eq]
    refine (hsm_sq n _ hS).trans_eq ?_; rw [inv_pow, Real.sq_sqrt hn.le]; field_simp [hn.ne']
  have henergy_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
      graphEnergy (hX n)) atTop (nhds (erNormalizedEnergyFactor (v : ℝ))) :=
    (tendsto_integral_abs_spectralMeasure_of_tendsto_of_trace_sq_le
      W hW hsc' (Filter.Eventually.of_forall hwig_tr)).congr fun n ↦ by
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      let hS := isHermitian_ofReal_smul (hX n) (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹
      rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul, ← graphEnergy_def (hW n),
        graphEnergy_congr (heq n) (hW n) hS, graphEnergy_ofReal_smul (hX n) _,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_assoc, rpow_neg_three_halves hn]
  have hdirac_sq : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, x ^ 2 ∂(((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • X n).spectralMeasure
        (isHermitian_ofReal_smul (hX n) ((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) <| by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul (B₀ ^ 2)
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    refine (hsm_sq n _ _).trans_eq ?_
    dsimp only [Function.comp_def]; push_cast; field_simp [hn.ne']
  exact ⟨hsc', henergy_lim, tendsto_dirac_zero_of_tendsto_integral_sq _
    (fun n ↦ integrable_spectralMeasure_of_continuous _ (continuous_pow 2)) hdirac_sq⟩

private lemma iIndepFun_sumElim_const {Ω ι κ β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace β] {ξ : ι → Ω → β} (hind : iIndepFun ξ P)
    (c : κ → β) : iIndepFun (fun k : ι ⊕ κ ↦ Sum.elim ξ (fun j _ ↦ c j) k) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets; classical
  let S₁ : Finset ι := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (i | j) <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩; simp at h2
  by_cases hall : ∀ j ∈ S₂, c j ∈ sets (Sum.inr j)
  · have hinter : (⋂ k ∈ S, (Sum.elim ξ (fun j _ ↦ c j) k) ⁻¹' sets k) =
        ⋂ i ∈ S₁, ξ i ⁻¹' sets (Sum.inl i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h i hi ↦ h (Sum.inl i) (Finset.mem_preimage.mp hi), fun h ↦ by
        rintro (i | j) hk <;> [exact h i (Finset.mem_preimage.mpr hk);
          exact hall j (Finset.mem_preimage.mpr hk)]⟩
    have hprod : (∏ k ∈ S, P ((Sum.elim ξ (fun j _ ↦ c j) k) ⁻¹' sets k)) =
        ∏ i ∈ S₁, P (ξ i ⁻¹' sets (Sum.inl i)) := by
      have h2 : ∏ j ∈ S₂, P ((fun _ : Ω ↦ c j) ⁻¹' sets (Sum.inr j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by rw [show (fun _ : Ω ↦ c j) ⁻¹' sets (Sum.inr j) =
          Set.univ from by ext; simp [hall j hj], measure_univ]
      rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; simp [h2]
    rw [hinter, hprod]; exact hind.measure_inter_preimage_eq_mul S₁
      fun i hi ↦ hsets (Sum.inl i) (Finset.mem_preimage.mp hi)
  · push Not at hall; obtain ⟨j₀, hj₀, hnot⟩ := hall
    have hk₀ : Sum.inr j₀ ∈ S := Finset.mem_preimage.mp hj₀
    have hnull : P ((fun k ↦ Sum.elim ξ (fun j _ ↦ c j) k) (Sum.inr j₀) ⁻¹' sets (Sum.inr j₀)) =
        0 := by change P ((fun _ : Ω ↦ c j₀) ⁻¹' sets (Sum.inr j₀)) = 0; rw [show
        (fun _ : Ω ↦ c j₀) ⁻¹' sets (Sum.inr j₀) = ∅ from by ext; simp [hnot], measure_empty]
    exact (measure_mono_null (Set.biInter_subset_of_mem hk₀) hnull).trans
      (Finset.prod_eq_zero hk₀ hnull).symm

private lemma shiftedWigner_decomp {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (μ : ℂ) (n : ℕ)
    (ω : Ω) : unnormalizedWignerMatrix (fun ij ω ↦ ξ ij ω + μ) (fun _ _ ↦ 0) (n + 1) ω =
      unnormalizedWignerMatrix ξ (fun _ _ ↦ -μ.re) (n + 1) ω +
        (((μ.re : ℝ) : ℂ) • Matrix.vecMulVec (fun _ : Fin (n + 1) ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) +
          skewAllOnes μ.im (n + 1)) := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    mul_one, unnormalizedWignerMatrix_apply, skewAllOnes_apply]
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp only [h, ↓reduceDIte, ↓reduceIte]; apply Complex.ext <;> simp
  · simp [show ¬ i.val < j.val by omega, show ¬ j.val < i.val by omega]
  · simp only [h, not_lt_of_gt h, ↓reduceDIte, ↓reduceIte, Complex.star_def, map_add]
    apply Complex.ext <;> simp

private lemma ae_boundedWigner_constDiag
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} {B : ℝ} {ξ : StrictUpper → Ω → ℂ} (c : ℝ) (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ ij, AEStronglyMeasurable (ξ ij) P) (hξ_bound : ∀ ij, ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (wignerMatrix ξ (fun _ _ ↦ c) (n + 1) ω).spectralMeasure
        (isHermitian_wignerMatrix ξ (fun _ _ ↦ c) (n + 1) ω))
        atTop (nhds (semicircleReal 0 v).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          graphEnergy (isHermitian_unnormalizedWignerMatrix ξ (fun _ _ ↦ c) (n + 1) ω))
        atTop (nhds (erNormalizedEnergyFactor (v : ℝ))) := by
  have hae := ae_tendsto_spectralMeasure_and_graphEnergy_boundedWigner (η := fun _ _ ↦ c)
    (B := max B |c|) (iIndepFun_sumElim_const hindep (fun _ ↦ (c : ℂ))) hξ_meas
    (fun ij ↦ (hξ_bound ij).mono fun _ h ↦ h.trans (le_max_left _ _)) hξ_mean hξ_var
    (fun _ ↦ aestronglyMeasurable_const)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
  filter_upwards [hae] with ω hω; exact ⟨hω.1, hω.2.1⟩

/-- Almost-sure normalized graph-energy limit for zero-diagonal Hermitian Wigner matrices whose
upper-triangular entries have a fixed nonzero complex mean `μ = a + b i` and centered bounded
independent fluctuations `ξ` of variance `v`. -/
theorem ae_tendsto_graphEnergy_shiftedBoundedWigner
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} {B : ℝ} {ξ : StrictUpper → Ω → ℂ} (μ : ℂ) (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ ij, AEStronglyMeasurable (ξ ij) P) (hξ_bound : ∀ ij, ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        graphEnergy (isHermitian_unnormalizedWignerMatrix
          (fun ij ω ↦ ξ ij ω + μ) (fun _ _ ↦ 0) (n + 1) ω))
      atTop (nhds (erNormalizedEnergyFactor (v : ℝ))) := by
  let η : ℕ → Ω → ℝ := fun _ _ ↦ -μ.re
  have hrank1_lim : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (|μ.re| * ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
    ((by simpa only [mul_zero, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))).const_mul |μ.re| :
      Tendsto (fun n : ℕ ↦ |μ.re| * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0))).congr
      fun n ↦ by
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [rpow_neg_three_halves hn]; field_simp [hn.ne']
  have hclog_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
      (|μ.im| * ((n + 1 : ℕ) : ℝ) * (Nat.clog 2 (n + 1) : ℝ))) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_inv_rpow_three_halves_mul_clog μ.im
  filter_upwards [ae_boundedWigner_constDiag (-μ.re) hindep hξ_meas hξ_bound hξ_mean hξ_var]
    with ω hω
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * graphEnergy (isHermitian_unnormalizedWignerMatrix
        (fun ij ω ↦ ξ ij ω + μ) (fun _ _ ↦ 0) (n + 1) ω) - ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        graphEnergy (isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [add_zero] using hrank1_lim.add hclog_lim))
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hn]
    let u : Fin (n + 1) → ℂ := fun _ ↦ 1
    let hW := isHermitian_unnormalizedWignerMatrix (fun ij ω ↦ ξ ij ω + μ) (fun _ _ ↦ 0) (n + 1) ω
    let hX := isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω
    let hJ := isHermitian_ofReal_smul_vecMulVec μ.re u
    let hS := skewAllOnes_isHermitian μ.im (n + 1)
    have hsub : unnormalizedWignerMatrix (fun ij ω ↦ ξ ij ω + μ) (fun _ _ ↦ 0) (n + 1) ω -
        unnormalizedWignerMatrix ξ η (n + 1) ω =
        (((μ.re : ℝ) : ℂ) • Matrix.vecMulVec u (star u)) + skewAllOnes μ.im (n + 1) := by
      have hu_star : star u = fun _ ↦ (1 : ℂ) := by ext; simp [u]
      change _ - unnormalizedWignerMatrix ξ (fun _ _ ↦ -μ.re) (n + 1) ω = _
      rw [shiftedWigner_decomp ξ μ n ω, hu_star, add_sub_cancel_left]
    have hab := abs_graphEnergy_sub_le hW hX
    rw [graphEnergy_congr hsub (hW.sub hX) (hJ.add hS)] at hab
    have hJle : graphEnergy hJ ≤ |μ.re| * ((n + 1 : ℕ) : ℝ) :=
      (graphEnergy_vecMulVec_le μ.re u hJ).trans_eq (by simp [u])
    refine (mul_le_mul_of_nonneg_left (hab.trans <| (graphEnergy_add_le hJ hS).trans <|
      add_le_add hJle (graphEnergy_skewAllOnes_le _ _)) hn).trans_eq (by ring)
  have hadd := hdiff.add hω.2; rw [zero_add] at hadd; exact hadd.congr fun n ↦ by ring

/-- When the fixed off-diagonal shift `μ` is real (`μ.im = 0`), the normalized spectral measures of
`W_{n+1} / √(n + 1)` also converge weakly `P`-a.s. to `semicircleReal 0 v`, by a rank-1
perturbation argument (`Matrix.tendsto_spectralMeasure_add_iff_of_rank_le`). -/
theorem ae_tendsto_spectralMeasure_shiftedBoundedWigner_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} {B : ℝ} {ξ : StrictUpper → Ω → ℂ} {a : ℝ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ ij, AEStronglyMeasurable (ξ ij) P) (hξ_bound : ∀ ij, ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (wignerMatrix (fun ij ω ↦ ξ ij ω + (a : ℂ)) (fun _ _ ↦ 0)
        (n + 1) ω).spectralMeasure (isHermitian_wignerMatrix
        (fun ij ω ↦ ξ ij ω + (a : ℂ)) (fun _ _ ↦ 0) (n + 1) ω))
      atTop (nhds (semicircleReal 0 v).toProbabilityMeasure) := by
  let η : ℕ → Ω → ℝ := fun _ _ ↦ -a
  filter_upwards [ae_boundedWigner_constDiag (-a) hindep hξ_meas hξ_bound hξ_mean hξ_var] with ω hω
  let A (n : ℕ) := wignerMatrix ξ η (n + 1) ω
  let Pert (n : ℕ) := (((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * a : ℝ) : ℂ) •
    Matrix.vecMulVec (fun _ : Fin (n + 1) ↦ (1 : ℂ)) (star (fun _ : Fin (n + 1) ↦ (1 : ℂ)))
  have hrank : ∀ᶠ n in atTop, (Pert n).rank ≤ 1 := Filter.Eventually.of_forall fun n ↦ by
    rw [show Pert n = Matrix.vecMulVec (fun _ : Fin (n + 1) ↦
        (((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * a : ℝ) : ℂ)) (fun _ ↦ (1 : ℂ)) by
      ext i j; simp [Pert, Matrix.smul_apply, Matrix.vecMulVec_apply]]
    exact Matrix.rank_vecMulVec_le _ _
  refine ((Matrix.tendsto_spectralMeasure_add_iff_of_rank_le A Pert
    (fun n ↦ isHermitian_wignerMatrix ξ η (n + 1) ω)
    (fun n ↦ isHermitian_ofReal_smul_vecMulVec _ _)
    (by simpa only [Fintype.card_fin] using tendsto_add_atTop_nat 1) hrank
    (μ := (semicircleReal 0 v).toProbabilityMeasure)).mpr hω.1).congr
    fun n ↦ Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly ?_)
  have hdecomp := shiftedWigner_decomp ξ (a : ℂ) n ω
  have hskew0 : skewAllOnes (0 : ℝ) (n + 1) = 0 := by ext i j; simp
  rw [Complex.ofReal_re, Complex.ofReal_im, hskew0, add_zero] at hdecomp; dsimp only [A, Pert]
  rw [wignerMatrix_eq_inv_sqrt_smul_unnormalized ξ η (n + 1) ω,
    wignerMatrix_eq_inv_sqrt_smul_unnormalized _ (fun _ _ ↦ 0) (n + 1) ω, hdecomp, smul_add]
  congr 1; ext i j; simp [Matrix.smul_apply, Matrix.vecMulVec_apply]

end SemicircleGraphEnergyLimit

section ErdosRenyiGraphEnergyAsymptotics

private lemma integral_eval_infinitePi {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ] (ij : ι) {g : α → E}
    (hg : AEStronglyMeasurable g μ) :
    ∫ ω : ι → α, g (ω ij) ∂(Measure.infinitePi fun _ ↦ μ) = ∫ x, g x ∂μ := by
  have hp := measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) ij
  rw [← integral_map (measurable_pi_apply ij).aemeasurable (hp.map_eq.symm ▸ hg), hp.map_eq]

private lemma ae_tendsto_infinitePi_shiftedWigner {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (Z : α → ℂ) (m : ℂ) (v : ℝ≥0) (B : ℝ)
    (hZ_meas : Measurable Z) (hZ_bound : ∀ᵐ x ∂μ, ‖Z x‖ ≤ B)
    (hZ_mean : ∫ x, Z x ∂μ = m) (hZ_var : ∫ x, ‖Z x - m‖ ^ 2 ∂μ = v) :
    let P := Measure.infinitePi (fun _ : StrictUpper ↦ μ)
    let w : StrictUpper → (StrictUpper → α) → ℂ := fun ij ω ↦ Z (ω ij)
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        graphEnergy (isHermitian_unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω))
      atTop (nhds (erNormalizedEnergyFactor (v : ℝ)))) ∧
    (m.im = 0 → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (wignerMatrix w (fun _ _ ↦ 0) (n + 1) ω).spectralMeasure
          (isHermitian_wignerMatrix w (fun _ _ ↦ 0) (n + 1) ω))
      atTop (nhds (semicircleReal 0 v).toProbabilityMeasure)) ∧
    (m = 0 → ∀ᵐ ω ∂P, Tendsto (fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω).spectralMeasure
        (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω)
          ((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (nhds (Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  intro P w; let ξ : StrictUpper → (StrictUpper → α) → ℂ := fun ij ω ↦ Z (ω ij) - m
  have hindep := iIndepFun_infinitePi (P := fun _ : StrictUpper ↦ μ) (X := fun _ x ↦ Z x - m)
    fun _ ↦ hZ_meas.sub measurable_const
  have hξ_meas (ij) : AEStronglyMeasurable (ξ ij) P :=
    ((hZ_meas.sub measurable_const).comp (measurable_pi_apply ij)).aestronglyMeasurable
  have hξ_bound (ij) : ∀ᵐ ω ∂P, ‖ξ ij ω‖ ≤ B + ‖m‖ :=
    ((measurePreserving_eval_infinitePi (fun _ ↦ μ) ij).quasiMeasurePreserving.ae hZ_bound).mono
      fun _ h ↦ (norm_sub_le _ _).trans (add_le_add h le_rfl)
  have hξ_mean (ij) : ∫ ω, ξ ij ω ∂P = 0 := by
    rw [integral_eval_infinitePi ij (g := fun x ↦ Z x - m) (hZ_meas.sub
        measurable_const).aestronglyMeasurable, integral_sub (Integrable.of_bound
        hZ_meas.aestronglyMeasurable B hZ_bound) (integrable_const m)]; simp [hZ_mean]
  have hξ_var (ij) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = (v : ℝ) := by
    rw [integral_eval_infinitePi ij (g := fun x ↦ ‖Z x - m‖ ^ 2)
      ((hZ_meas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable, hZ_var]
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_tendsto_graphEnergy_shiftedBoundedWigner (μ := m) hindep hξ_meas hξ_bound hξ_mean
      hξ_var).mono fun ω hω ↦ hω.congr fun n ↦ congrArg (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ·)
        (graphEnergy_congr (by congr 1; ext ij _; exact sub_add_cancel _ _) _ _)
  · intro hm_im; have hm_real : m = (m.re : ℂ) := Complex.ext rfl hm_im
    exact (ae_tendsto_spectralMeasure_shiftedBoundedWigner_real (a := m.re) hindep hξ_meas
      hξ_bound hξ_mean hξ_var).mono fun ω hω ↦ hω.congr fun n ↦
        Matrix.spectralMeasure_eq_of_charpoly_eq _ _
          (congrArg Matrix.charpoly (by congr 2; ext ij _; rw [← hm_real, sub_add_cancel]))
  · rintro rfl; have hξ_eq : ξ = w := by ext ij ω; simp [ξ, w]
    exact (ae_tendsto_spectralMeasure_and_graphEnergy_boundedWigner (ξ := w)
      (η := fun _ _ ↦ (0 : ℝ)) (B := max B 0) (iIndepFun_sumElim_const (hξ_eq ▸ hindep)
        (fun _ : ℕ ↦ (0 : ℂ))) (hξ_eq ▸ hξ_meas) (fun ij ↦ ((hξ_eq ▸ hξ_bound) ij).mono fun _ h ↦
        by simp only [norm_zero, add_zero] at h; exact h.trans (le_max_left B 0))
      (hξ_eq ▸ hξ_mean) (hξ_eq ▸ hξ_var) (fun _ ↦ aestronglyMeasurable_const)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp)).mono fun _ hω ↦ hω.2.2

private lemma tendsto_measureReal_abs_sub_ge_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (L : ℝ)
    (hmeas : ∀ n, Measurable (X n)) (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds L))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - L|}) atTop (nhds 0) := by
  let T : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, {ω | ε ≤ |X n ω - L|}
  have hInter_null : P (⋂ N, T N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae); intro hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    simp only [Set.mem_iInter, T, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω
    obtain ⟨n, hn, _⟩ := hω N; have hlt := hN n hn; rw [Real.dist_eq] at hlt; linarith
  have hT_lim : Tendsto (fun N ↦ P (T N)) atTop (nhds 0) := hInter_null ▸
    tendsto_measure_iInter_atTop (fun N ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion
      fun _ ↦ (isClosed_Ici.preimage (continuous_abs.comp
        (continuous_id.sub continuous_const))).measurableSet.preimage (hmeas n)).nullMeasurableSet)
      (fun _ _ hN _ hω ↦ by simp only [T, Set.mem_iUnion, exists_prop] at hω ⊢; exact
        ⟨hω.choose, hN.trans hω.choose_spec.1, hω.choose_spec.2⟩) ⟨0, measure_ne_top P _⟩
  simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hT_lim (fun _ ↦ bot_le) fun n ↦
      measure_mono (Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset le_rfl .rfl)))

private lemma measurable_graphEnergy_matrix {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] (W : Ω → Matrix V V ℂ) (hW : ∀ ω, (W ω).IsHermitian)
    (hmeas : ∀ i j, Measurable (fun ω ↦ W ω i j)) : Measurable (fun ω ↦ graphEnergy (hW ω)) := by
  have hW_meas : Measurable (fun ω ↦ (⟨W ω, hW ω⟩ : {A : Matrix V V ℂ // A.IsHermitian})) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmeas i j).subtype_mk
  simp only [graphEnergy_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦
    continuous_abs.measurable.comp ((measurable_pi_apply i).comp
      (Matrix.measurable_eigenvalues.comp hW_meas))

/-- Infinite-product probability measure on upper-triangular edge indicators
`StrictUpper → Bool` for binary Erdős–Rényi random graphs `G(N, p)`. -/
noncomputable def erBinaryInfMeasure (p : unitInterval) : Measure (StrictUpper → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false p

theorem erBinaryInfMeasure_def (p : unitInterval) : erBinaryInfMeasure p =
    Measure.infinitePi fun _ ↦ bernoulliMeasure true false p := by unfold erBinaryInfMeasure; rfl

scoped instance instIsProbabilityMeasureErBinaryInfMeasure (p : unitInterval) :
    IsProbabilityMeasure (erBinaryInfMeasure p) := by rw [erBinaryInfMeasure_def]; infer_instance

/-- Canonical injection from non-diagonal unordered pairs `{e : Sym2 (Fin n) // ¬ e.IsDiag}` into
`StrictUpper`. -/
def sym2ToStrictUpper (n : ℕ) (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) : StrictUpper :=
  Quot.liftOn e.1 (fun p ↦ if h : p.1.1 < p.2.1 then ⟨(p.1.1, p.2.1), h⟩
    else if h' : p.2.1 < p.1.1 then ⟨(p.2.1, p.1.1), h'⟩ else ⟨(0, 1), Nat.zero_lt_one⟩)
    fun _ y hrel ↦ by
      rcases Sym2.eq_iff.mp (Quot.sound hrel) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; rcases lt_trichotomy y.2.1 y.1.1 with h | h | h <;> simp [h, h.not_gt]

private lemma sym2ToStrictUpper_mk {n : ℕ} (a b : Fin n) (h : ¬ s(a, b).IsDiag) :
    (sym2ToStrictUpper n ⟨s(a, b), h⟩).1 = if a.1 < b.1 then (a.1, b.1) else (b.1, a.1) := by
  dsimp only [sym2ToStrictUpper, Quot.liftOn]; rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · simp [h1]
  · exact absurd (Fin.ext h1) (Sym2.mk_isDiag_iff.not.mp h)
  · simp [h1, h1.not_gt]

theorem sym2ToStrictUpper_injective (n : ℕ) : Function.Injective (sym2ToStrictUpper n) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  have hval := congrArg Subtype.val heq
  rw [sym2ToStrictUpper_mk a b he₁, sym2ToStrictUpper_mk c d he₂] at hval
  by_cases h1 : a.1 < b.1 <;> by_cases h2 : c.1 < d.1 <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hval <;>
    exact Subtype.ext (Sym2.eq_iff.mpr (by first | exact .inl ⟨Fin.ext hval.1, Fin.ext hval.2⟩ |
      exact .inr ⟨Fin.ext hval.1, Fin.ext hval.2⟩ | exact .inr ⟨Fin.ext hval.2, Fin.ext hval.1⟩ |
      exact .inl ⟨Fin.ext hval.2, Fin.ext hval.1⟩))

/-- Finite simple graph on `Fin n` induced by `ω : StrictUpper → Bool`. -/
noncomputable def graphOfInfConfig (n : ℕ) (ω : StrictUpper → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.edgeBoolEquiv (Fin n) fun e ↦ ω (sym2ToStrictUpper n e)

theorem graphOfInfConfig_def (n : ℕ) (ω : StrictUpper → Bool) : graphOfInfConfig n ω =
    SimpleGraph.edgeBoolEquiv (Fin n) fun e ↦ ω (sym2ToStrictUpper n e) := by
  unfold graphOfInfConfig; rfl

theorem graphOfInfConfig_adj_iff (n : ℕ) (ω : StrictUpper → Bool) (i j : Fin n) :
    (graphOfInfConfig n ω).Adj i j ↔ (i ≠ j ∧ if h : i.1 < j.1 then ω ⟨(i.1, j.1), h⟩ = true
      else if h' : j.1 < i.1 then ω ⟨(j.1, i.1), h'⟩ = true else False) := by
  rw [graphOfInfConfig_def, SimpleGraph.edgeBoolEquiv_adj]
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · have hne := Fin.ne_of_lt h
    have hm : sym2ToStrictUpper n ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩ = ⟨(i.1, j.1), h⟩ :=
      Subtype.ext (by simpa [h] using sym2ToStrictUpper_mk i j _)
    simp [hne, h, hm]
  · have : i = j := Fin.ext h; subst this; simp
  · have hne := (Fin.ne_of_lt h).symm
    have hm : sym2ToStrictUpper n ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩ = ⟨(j.1, i.1), h⟩ :=
      Subtype.ext (by simpa [h.not_gt] using sym2ToStrictUpper_mk i j _)
    simp [hne, h, h.not_gt, hm]

theorem graphOfInfConfig_adjMatrix_eq (n : ℕ) (ω : StrictUpper → Bool)
    [DecidableRel (graphOfInfConfig n ω).Adj] :
    ((graphOfInfConfig n ω).adjMatrix ℝ).map Complex.ofReal = unnormalizedWignerMatrix
      (fun ij ω ↦ if ω ij then (1 : ℂ) else 0) (fun _ _ ↦ 0) n ω := by
  ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply, unnormalizedWignerMatrix_apply]
  rcases lt_trichotomy i.val j.val with h | h | h
  · by_cases hω : ω ⟨(i.val, j.val), h⟩ = true <;>
      simp [h, graphOfInfConfig_adj_iff, Fin.ne_of_lt h, hω]
  · have := Fin.ext h; subst this; simp
  · by_cases hω : ω ⟨(j.val, i.val), h⟩ = true <;>
      simp [h, not_lt_of_gt h, graphOfInfConfig_adj_iff, (Fin.ne_of_lt h).symm, hω]

theorem measurable_graphOfInfConfig (n : ℕ) : Measurable (graphOfInfConfig n) :=
  (SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).measurable.comp
    (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (sym2ToStrictUpper n e))

/-- Pushing `erBinaryInfMeasure p` forward along `graphOfInfConfig n` produces the canonical
Erdős–Rényi random graph measure `erdosRenyiMeasure (Fin n) p`. -/
theorem map_graphOfInfConfig_erBinaryInfMeasure (n : ℕ) (p : unitInterval) :
    (erBinaryInfMeasure p).map (graphOfInfConfig n) = erdosRenyiMeasure (Fin n) p := by
  rw [erdosRenyiMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    erBinaryInfMeasure_def, show graphOfInfConfig n = (SimpleGraph.edgeBoolMeasurableEquiv
      (Fin n)) ∘ fun ω e ↦ ω (sym2ToStrictUpper n e) from rfl,
    ← Measure.map_map (SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).measurable
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (sym2ToStrictUpper n e)),
    Measure.map_infinitePi_infinitePi_of_inj (sym2ToStrictUpper_injective n)]; rfl

/-- **Section V, Eq. (24) (almost-sure form):** on `erBinaryInfMeasure p`, almost surely both the
rescaled adjacency spectral measure `(G.adjMatrix ℝ / √(n + 1)).spectralMeasure` converges weakly to
`semicircleReal 0 (erBinaryVar p).toNNReal` and `(n + 1)^(-3/2) * G.energy → (8/(3π))√(p(1-p))`. -/
theorem ae_tendsto_spectralMeasure_and_energy_erBinary (p : unitInterval) :
    ∀ᵐ ω ∂(erBinaryInfMeasure p),
      Tendsto (fun n : ℕ ↦
          ((((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
            ((@SimpleGraph.adjMatrix ℝ _ (graphOfInfConfig (n + 1) ω)
              (Classical.decRel _)).map Complex.ofReal)).spectralMeasure
            (isHermitian_ofReal_smul
              (@isHermitian_adjMatrix_complex _ (graphOfInfConfig (n + 1) ω) (Classical.decRel _))
              (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹))
        atTop (nhds (semicircleReal 0 (Real.toNNReal (erBinaryVar (p : ℝ)))).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          @SimpleGraph.energy _ _ _ (graphOfInfConfig (n + 1) ω) (Classical.decRel _))
        atTop (nhds (erNormalizedEnergyFactor (erBinaryVar (p : ℝ)))) := by
  classical
  let Z : Bool → ℂ := fun b ↦ if b then 1 else 0; let v := Real.toNNReal (erBinaryVar (p : ℝ))
  have hv_coe : (v : ℝ) = erBinaryVar (p : ℝ) :=
    Real.coe_toNNReal _ (erBinaryVar_nonneg (unitInterval.nonneg p) (unitInterval.le_one p))
  let μB := bernoulliMeasure true false p
  have hmean : ∫ x, Z x ∂μB = ((p : ℝ) : ℂ) := by rw [integral_bernoulliMeasure]; simp [Z]
  have hvar : ∫ x, ‖Z x - (p : ℂ)‖ ^ 2 ∂μB = (v : ℝ) := by
    rw [integral_bernoulliMeasure, hv_coe, erBinaryVar_def]
    simp only [Z, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, zero_sub, norm_neg,
      show ‖(1 : ℂ) - (p : ℂ)‖ = |(1 - (p : ℝ))| from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
      Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hae := ae_tendsto_infinitePi_shiftedWigner μB Z (p : ℂ) v 1 (measurable_of_countable _)
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [Z]) hmean hvar
  rw [← erBinaryInfMeasure_def p] at hae; filter_upwards [hae.2.1 rfl, hae.1] with ω hs he
  refine ⟨hs.congr fun n ↦ Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly
    (by rw [wignerMatrix_eq_inv_sqrt_smul_unnormalized,
      ← @graphOfInfConfig_adjMatrix_eq (n + 1) ω (Classical.decRel _)])),
    (hv_coe ▸ he).congr fun n ↦ by
      rw [@energy_eq_graphEnergy _ _ _ (graphOfInfConfig (n + 1) ω) (Classical.decRel _)]
      exact congrArg (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ·) (graphEnergy_congr
        (@graphOfInfConfig_adjMatrix_eq (n + 1) ω (Classical.decRel _)).symm _ _)⟩

private lemma tendsto_erdosRenyiMeasure_real_of_ae (p : unitInterval)
    (F : (n : ℕ) → SimpleGraph (Fin (n + 1)) → ℝ) (L : ℝ)
    (hae : ∀ᵐ ω ∂(erBinaryInfMeasure p),
      Tendsto (fun n ↦ F n (graphOfInfConfig (n + 1) ω)) atTop (nhds L)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin (n + 1)) p).real
        {G : SimpleGraph (Fin (n + 1)) | ε ≤ |F n G - L|}) atTop (nhds 0) := by
  classical
  have hm_top : ∀ {n : ℕ} {β : Type} [MeasurableSpace β] (f : SimpleGraph (Fin (n + 1)) → β),
      Measurable f := fun f ↦ measurable_iff_comap_le.mpr
    (le_top.trans_eq (SimpleGraph.measurableSpace_simpleGraph_eq_top _).symm)
  refine (tendsto_measureReal_abs_sub_ge_of_ae_tendsto _ L
    (fun n ↦ (hm_top (F n)).comp (measurable_graphOfInfConfig (n + 1))) hae hε).congr fun n ↦ ?_
  have hm : MeasurableSet {G : SimpleGraph (Fin (n + 1)) | ε ≤ |F n G - L|} := by
    rw [show {G : SimpleGraph (Fin (n + 1)) | ε ≤ |F n G - L|} =
        (fun G ↦ decide (ε ≤ |F n G - L|)) ⁻¹' {true} from by ext G; simp]
    exact hm_top _ (measurableSet_singleton true)
  simp only [Measure.real]; rw [← map_graphOfInfConfig_erBinaryInfMeasure (n + 1) p,
    Measure.map_apply (measurable_graphOfInfConfig (n + 1)) hm]; rfl

/-- **Section V, Eq. (24) (convergence in `erdosRenyiMeasure` probability):** for every `p : [0, 1]`
and every `ε > 0`,
`P_{G(n+1, p)}(| (n + 1)^(-3/2) E(G) - (8 / (3π)) √(p(1 - p)) | ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_measureReal_energy_erBinary_erdosRenyiMeasure (p : unitInterval) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin (n + 1)) p).real
        {G : SimpleGraph (Fin (n + 1)) | ε ≤ |((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
            @SimpleGraph.energy _ _ _ G (Classical.decRel _) -
          erNormalizedEnergyFactor (erBinaryVar (p : ℝ))|})
      atTop (nhds 0) := fun _ hε ↦ tendsto_erdosRenyiMeasure_real_of_ae p _ _
  ((ae_tendsto_spectralMeasure_and_energy_erBinary p).mono fun _ h ↦ h.2) hε

/-- Weak semicircle convergence in `erdosRenyiMeasure` probability
(`Section V & Appendix B, Eq. (B1)`): for every bounded continuous test function `f : ℝ →ᵇ ℝ` and
`ε > 0`, `P_{G(n+1, p)}(|∫ f dμ_{A(G)/√(n+1)} - ∫ f d sc(0, p(1-p))| ≥ ε) → 0`. -/
theorem tendsto_measureReal_spectralMeasure_erBinary_erdosRenyiMeasure (p : unitInterval)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin (n + 1)) p).real
        {G : SimpleGraph (Fin (n + 1)) |
          ε ≤ |∫ x, f x ∂(((((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
                ((@SimpleGraph.adjMatrix ℝ _ G (Classical.decRel _)).map
                  Complex.ofReal)).spectralMeasure
              (isHermitian_ofReal_smul
                (@isHermitian_adjMatrix_complex _ G (Classical.decRel _))
                (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) : Measure ℝ) -
            ∫ x, f x ∂(semicircleReal 0 (Real.toNNReal (erBinaryVar (p : ℝ))))|})
      atTop (nhds 0) := fun _ hε ↦ tendsto_erdosRenyiMeasure_real_of_ae p _ _
  ((ae_tendsto_spectralMeasure_and_energy_erBinary p).mono fun _ hω ↦ by
    simpa [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω.1) f) hε

/-- Infinite-product probability measure on `StrictUpper → Bool × ℝ` for real-weighted Erdős–Rényi
networks with Bernoulli(`p`)-thinned `Uniform[0, 4 / 3)` weights (Appendix B, Eq. (B4)). -/
noncomputable def erUniformRealInfMeasure (p : unitInterval) :
    Measure (StrictUpper → Bool × ℝ) := Measure.infinitePi fun _ ↦ thinnedUniformMeasure p 0 (4 / 3)

theorem erUniformRealInfMeasure_def (p : unitInterval) : erUniformRealInfMeasure p =
    Measure.infinitePi fun _ ↦ thinnedUniformMeasure p 0 (4 / 3) := by
  unfold erUniformRealInfMeasure; rfl

scoped instance instIsProbabilityMeasureErUniformRealInfMeasure (p : unitInterval) :
    IsProbabilityMeasure (erUniformRealInfMeasure p) := by
  have := isProbabilityMeasure_thinnedUniformMeasure p (by norm_num : (0 : ℝ) < 4 / 3)
  rw [erUniformRealInfMeasure_def]; infer_instance

/-- **Appendix B, Eq. (B4):** for real-weighted Erdős–Rényi matrices with Bernoulli(`p`)-thinned
`Uniform[0, 4 / 3)` weights, almost surely both the rescaled spectral measure converges weakly to
`semicircleReal 0 (erUniformRealVar p 0 (4/3)).toNNReal` and `(n + 1)^(-3/2) * graphEnergy`
converges to `erNormalizedEnergyFactor (erUniformRealVar (p : ℝ) 0 (4 / 3))`. -/
theorem ae_tendsto_spectralMeasure_and_graphEnergy_erUniformReal (p : unitInterval) :
    let w : StrictUpper → (StrictUpper → Bool × ℝ) → ℂ :=
      fun ij ω ↦ ((if (ω ij).1 then (ω ij).2 else 0 : ℝ) : ℂ)
    ∀ᵐ ω ∂(erUniformRealInfMeasure p),
      Tendsto (fun n : ℕ ↦ (wignerMatrix w (fun _ _ ↦ 0) (n + 1) ω).spectralMeasure
          (isHermitian_wignerMatrix w (fun _ _ ↦ 0) (n + 1) ω))
        atTop (nhds (semicircleReal 0
          (Real.toNNReal (erUniformRealVar (p : ℝ) 0 (4 / 3)))).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          graphEnergy (isHermitian_unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω))
        atTop (nhds (erNormalizedEnergyFactor (erUniformRealVar (p : ℝ) 0 (4 / 3)))) := by
  intro w; let μ := thinnedUniformMeasure p 0 (4 / 3)
  let Z : Bool × ℝ → ℂ := fun x ↦ ((if x.1 then x.2 else 0 : ℝ) : ℂ)
  let m : ℝ := (p : ℝ) * (2 / 3); let v : ℝ≥0 := Real.toNNReal (erUniformRealVar (p : ℝ) 0 (4 / 3))
  have hv_coe : (v : ℝ) = erUniformRealVar (p : ℝ) 0 (4 / 3) := Real.coe_toNNReal _
    (erUniformRealVar_zero_four_thirds_nonneg (unitInterval.nonneg p) (unitInterval.le_one p))
  have h043 : (0 : ℝ) < 4 / 3 := by norm_num
  have := isProbabilityMeasure_thinnedUniformMeasure p h043
  have hZ_meas : Measurable Z := Complex.measurable_ofReal.comp
    (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const)
  have hZ_bound : ∀ᵐ x ∂μ, ‖Z x‖ ≤ 4 / 3 :=
    (show ∀ᵐ x ∂μ, x.2 ∈ Set.Ioc (0 : ℝ) (4 / 3) from by
      rw [show μ = _ from thinnedUniformMeasure_def p 0 (4 / 3)]
      exact Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioc_uniformMeasure).mono fun x hx ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; cases x.1 <;> simp [abs_of_nonneg, hx.1.le, hx.2]
      norm_num
  have hid : (4 / 3 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(4 / 3), x = 2 / 3 := by
    simpa using integral_uniform_zero_four_thirds_mean
  have hZ_mean : ∫ x, Z x ∂μ = (m : ℂ) := by
    dsimp only [Z]; rw [integral_complex_ofReal, integral_thinnedUniformMeasure p h043, hid]
  have hZ_var : ∫ x, ‖Z x - (m : ℂ)‖ ^ 2 ∂μ = (v : ℝ) := by
    have hvar_eq := variance_thinnedUniformMeasure p h043
    rw [variance_eq_integral (memLp_thinnedUniformMeasure p h043).aestronglyMeasurable.aemeasurable,
      integral_thinnedUniformMeasure p h043, hid] at hvar_eq
    rw [show (fun x : Bool × ℝ ↦ ‖Z x - (m : ℂ)‖ ^ 2) = fun x ↦ ((if x.1 then x.2 else 0) - m) ^ 2
      from funext fun x ↦ by dsimp only [Z]; rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs], hvar_eq, hv_coe]
  have hae := ae_tendsto_infinitePi_shiftedWigner μ Z (m : ℂ) v (4 / 3) hZ_meas hZ_bound hZ_mean
    hZ_var; rw [← erUniformRealInfMeasure_def p] at hae
  exact (hae.2.1 rfl).and (hae.1.mono fun _ h ↦ hv_coe ▸ h)

/-- Infinite-product probability measure on `StrictUpper → (Bool × ℝ) × ℝ` for complex-weighted
Erdős–Rényi networks with first-quadrant polar weights (Appendix B, Eq. (B5)). -/
noncomputable def erComplexInfMeasure (p : unitInterval) : Measure (StrictUpper → (Bool × ℝ) × ℝ) :=
  Measure.infinitePi fun _ ↦ complexPolarERMeasure p

theorem erComplexInfMeasure_def (p : unitInterval) : erComplexInfMeasure p =
    Measure.infinitePi fun _ ↦ complexPolarERMeasure p := by unfold erComplexInfMeasure; rfl

scoped instance instIsProbabilityMeasureErComplexInfMeasure (p : unitInterval) :
    IsProbabilityMeasure (erComplexInfMeasure p) := by rw [erComplexInfMeasure_def]; infer_instance

private lemma measurable_polarERWeight : Measurable fun x : (Bool × ℝ) × ℝ ↦
    ((if x.1.1 then Real.sqrt x.1.2 else 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ)) :=
  (Complex.measurable_ofReal.comp (Measurable.ite
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton true))
    (Real.continuous_sqrt.measurable.comp (measurable_snd.comp measurable_fst))
    measurable_const)).mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd)))

/-- **Appendix B, Eq. (B5) (almost-sure form):** for complex-weighted Erdős–Rényi networks with
`w_{ij} = 1_p * √ε * exp(i φ)`, `ε ~ U[0, 1)`, `φ ~ U[0, π / 2)`, almost surely
`(n + 1)^(-3/2) * graphEnergy → (8 / (3π)) √(p / 2 - 32 p^2 / (9 π^2))`. -/
theorem ae_tendsto_graphEnergy_erComplex (p : unitInterval) :
    let w : StrictUpper → (StrictUpper → (Bool × ℝ) × ℝ) → ℂ :=
      fun ij ω ↦ ((if (ω ij).1.1 then Real.sqrt (ω ij).1.2 else 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ω ij).2 : ℂ))
    ∀ᵐ ω ∂(erComplexInfMeasure p),
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          graphEnergy (isHermitian_unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω))
        atTop (nhds (erNormalizedEnergyFactor (erComplexVar (p : ℝ)))) := by
  intro w; let μ := complexPolarERMeasure p
  let Z0 : (Bool × ℝ) × ℝ → ℂ := fun x ↦
    ((if x.1.1 then Real.sqrt x.1.2 else 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ))
  let a : ℝ := (p : ℝ) * (4 / (3 * Real.pi)); let mC : ℂ := (a : ℂ) + Complex.I * (a : ℂ)
  let v : ℝ≥0 := Real.toNNReal (erComplexVar (p : ℝ))
  have hv_coe : (v : ℝ) = erComplexVar (p : ℝ) :=
    Real.coe_toNNReal _ (erComplexVar_nonneg (unitInterval.nonneg p) (unitInterval.le_one p))
  have := isProbabilityMeasure_uniformMeasure Real.pi_div_two_pos
  have hZ0_norm : ∀ᵐ x ∂μ, ‖Z0 x‖ ≤ 1 :=
    (show ∀ᵐ x ∂μ, x.1.2 ∈ Set.Ioc (0 : ℝ) 1 from by
      rw [show μ = _ from complexPolarERMeasure_def p]
      exact Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioc_uniformMeasure)).mono fun x hx ↦ by
      dsimp only [Z0]; rw [norm_mul, Complex.norm_real, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      cases x.1.1 <;> simp [abs_of_nonneg, Real.sqrt_le_one.mpr hx.2]
  have hR_prod (g : ℝ → ℝ) : ∫ x : (Bool × ℝ) × ℝ, (if x.1.1 then Real.sqrt x.1.2 else 0) *
      g x.2 ∂μ = ((p : ℝ) * (2 / 3)) * ((2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi / 2, g t) := by
    have hR1 : ∫ y : Bool × ℝ, (if y.1 then Real.sqrt y.2 else 0) ∂
        ((bernoulliMeasure true false p).prod (uniformMeasure 0 1)) = (p : ℝ) * (2 / 3) := by
      rw [show (fun y : Bool × ℝ ↦ if y.1 then Real.sqrt y.2 else 0) = fun y ↦
          (fun c : Bool ↦ if c then (1 : ℝ) else 0) y.1 * Real.sqrt y.2 by
            ext y; cases y.1 <;> simp,
        integral_prod_mul (fun c : Bool ↦ if c then (1 : ℝ) else 0) Real.sqrt,
        integral_bernoulliMeasure, integral_uniformMeasure zero_le_one, integral_sqrt_unitInterval]
      simp
    rw [show μ = _ from complexPolarERMeasure_def p,
      integral_prod_mul (fun y : Bool × ℝ ↦ if y.1 then Real.sqrt y.2 else 0) g, hR1,
      integral_uniformMeasure Real.pi_div_two_pos.le, smul_eq_mul,
      show (Real.pi / 2 - 0 : ℝ)⁻¹ = 2 / Real.pi by rw [sub_zero, inv_div]]
  have hZ0_re_mean : ∫ x, (Z0 x).re ∂μ = a := by
    rw [show (fun x ↦ (Z0 x).re) = fun x ↦ (if x.1.1 then Real.sqrt x.1.2 else 0) * Real.cos x.2
      from by ext x; simp [Z0, mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_re,
        Complex.sin_ofReal_im], hR_prod Real.cos, mean_cos_quarter_period]; dsimp [a]; ring
  have hZ0_im_mean : ∫ x, (Z0 x).im ∂μ = a := by
    rw [show (fun x ↦ (Z0 x).im) = fun x ↦ (if x.1.1 then Real.sqrt x.1.2 else 0) * Real.sin x.2
      from by ext x; simp [Z0, mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re], hR_prod Real.sin, mean_sin_quarter_period]; dsimp [a]; ring
  have hZ_mean : ∫ x, Z0 x ∂μ = mC := by
    have hZ0_int := Integrable.of_bound measurable_polarERWeight.aestronglyMeasurable 1 hZ0_norm
    refine Complex.ext
      ((ContinuousLinearMap.integral_comp_comm Complex.reCLM hZ0_int).symm.trans
        (by change ∫ x, (Z0 x).re ∂μ = mC.re; rw [hZ0_re_mean]; simp [mC]))
      ((ContinuousLinearMap.integral_comp_comm Complex.imCLM hZ0_int).symm.trans
        (by change ∫ x, (Z0 x).im ∂μ = mC.im; rw [hZ0_im_mean]; simp [mC]))
  have hZ_var : ∫ x, ‖Z0 x - mC‖ ^ 2 ∂μ = (v : ℝ) := by
    have hsq (f : ℂ → ℝ) (hf : Measurable f) (hfb : ∀ z, |f z| ≤ ‖z‖) :
        Integrable (fun x ↦ (f (Z0 x) - a) ^ 2) μ := Integrable.of_bound
      (((hf.comp measurable_polarERWeight).sub_const a).pow_const 2).aestronglyMeasurable
      ((1 + |a|) ^ 2) (hZ0_norm.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add ((hfb (Z0 x)).trans hx) le_rfl)) 2)
    simp_rw [show ∀ x, ‖Z0 x - mC‖ ^ 2 = ((Z0 x).re - a) ^ 2 + ((Z0 x).im - a) ^ 2 from fun x ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [mC, sq]]
    rw [integral_add (hsq Complex.re Complex.measurable_re Complex.abs_re_le_norm)
      (hsq Complex.im Complex.measurable_im Complex.abs_im_le_norm)]
    nth_rw 1 [← hZ0_re_mean]; rw [← hZ0_im_mean, ← variance_eq_integral (X := fun x ↦ (Z0 x).re)
        (Complex.measurable_re.comp measurable_polarERWeight).aemeasurable,
      ← variance_eq_integral (X := fun x ↦ (Z0 x).im)
        (Complex.measurable_im.comp measurable_polarERWeight).aemeasurable, ← complexVariance_def]
    exact (complexVariance_complexPolarERMeasure p).trans hv_coe.symm
  have hae := ae_tendsto_infinitePi_shiftedWigner μ Z0 mC v 1 measurable_polarERWeight hZ0_norm
    hZ_mean hZ_var; rw [← erComplexInfMeasure_def p] at hae; exact hae.1.mono fun _ h ↦ hv_coe ▸ h

/-- **Appendix B, Eq. (B5) (convergence in probability):** for every `p : [0, 1]` and `ε > 0`,
`P(| (n + 1)^(-3/2) E(W_{n+1}) - erNormalizedEnergyFactor (erComplexVar p) | ≥ ε) → 0`. -/
theorem tendsto_measureReal_graphEnergy_erComplex (p : unitInterval) :
    let w : StrictUpper → (StrictUpper → (Bool × ℝ) × ℝ) → ℂ :=
      fun ij ω ↦ ((if (ω ij).1.1 then Real.sqrt (ω ij).1.2 else 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ω ij).2 : ℂ))
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (erComplexInfMeasure p).real {ω |
        ε ≤ |((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
            graphEnergy (isHermitian_unnormalizedWignerMatrix w (fun _ _ ↦ 0) (n + 1) ω) -
          erNormalizedEnergyFactor (erComplexVar (p : ℝ))|})
      atTop (nhds 0) := by
  intro w ε hε; refine tendsto_measureReal_abs_sub_ge_of_ae_tendsto _ _ (fun n ↦ ?_)
    (ae_tendsto_graphEnergy_erComplex p) hε
  refine measurable_const.mul (measurable_graphEnergy_matrix _ _ fun i j ↦ ?_)
  have hZ_meas (ij) : Measurable fun ω ↦ w ij ω :=
    measurable_polarERWeight.comp (measurable_pi_apply ij)
  simp_rw [unnormalizedWignerMatrix_apply]
  split_ifs <;> first | exact hZ_meas _ | exact continuous_star.measurable.comp (hZ_meas _) |
    exact measurable_const

end ErdosRenyiGraphEnergyAsymptotics

section RademacherWignerScalingWitness

/-- Mean-zero Rademacher `±1` probability-space counterexample for the Appendix B line 700
`X_N / N` vs `X_N / √N` scaling discrepancy: under `P = ∏_{i < j} Ber(1, -1, 1/2)`, almost surely
`X_{n+1} / (n + 1)` converges weakly to `δ_0`, while `X_{n+1} / √(n + 1) → semicircleReal 0 1`. -/
theorem erratum_appB_wigner_scaling_rademacher_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (StrictUpper → ℂ) := Measure.infinitePi fun _ ↦ bernoulliMeasure (1 : ℂ) (-1) p
    let ξ : StrictUpper → (StrictUpper → ℂ) → ℂ := fun ij ω ↦ ω ij
    let η : ℕ → (StrictUpper → ℂ) → ℝ := fun _ _ ↦ 0
    (semicircleReal 0 1).toProbabilityMeasure ≠ (Measure.dirac (0 : ℝ)).toProbabilityMeasure ∧
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
          (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η (n + 1) ω).spectralMeasure
            (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix ξ η (n + 1) ω)
              ((n + 1 : ℕ) : ℝ)⁻¹))
        atTop (nhds (Measure.dirac (0 : ℝ)).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ (wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (isHermitian_wignerMatrix ξ η (n + 1) ω))
        atTop (nhds (semicircleReal 0 1).toProbabilityMeasure) := by
  intro p P ξ η
  have hne : (semicircleReal 0 1).toProbabilityMeasure ≠
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure := fun heq ↦ by
    have h1 := integral_sq_semicircleReal 1
    rw [show semicircleReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ = semicircleReal 0 1 from
      congrArg _ (NNReal.eq (one_pow 2)),
      show (semicircleReal 0 1 : Measure ℝ) = Measure.dirac 0 from congrArg Subtype.val heq] at h1
    simp at h1
  let μ := bernoulliMeasure (1 : ℂ) (-1 : ℂ) p
  have hber_norm : ∀ᵐ z ∂μ, ‖z‖ ≤ 1 := ae_iff.mpr <| by
    simpa [not_le] using bernoulliMeasure_apply_of_notMem_of_notMem p
      (isOpen_lt continuous_const continuous_norm).measurableSet (by norm_num) (by norm_num)
  have hmean : ∫ z, z ∂μ = 0 := by
    change ∫ z, id z ∂μ = 0; rw [integral_bernoulliMeasure]; simp [p, Complex.real_smul]; ring
  have hvar : ∫ z, ‖z - 0‖ ^ 2 ∂μ = ((1 : ℝ≥0) : ℝ) := by
    simp only [sub_zero]; rw [integral_bernoulliMeasure]; simp [p, smul_eq_mul]
  have hae := ae_tendsto_infinitePi_shiftedWigner μ id 0 1 1 measurable_id hber_norm hmean hvar
  exact ⟨hne, (hae.2.2 rfl).and (hae.2.1 (by simp))⟩

end RademacherWignerScalingWitness

end

end Papers.arxiv_2212_06257
