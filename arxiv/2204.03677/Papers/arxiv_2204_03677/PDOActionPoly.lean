module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.HolomorphicPDO
public import Papers.arxiv_2204_03677.SubleadingCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exponential-Conjugated Action of Holomorphic PDOs on Polynomial Families

This module establishes, under standard Lean axioms, non-emptiness of the regular
Calogero–Moser–Sutherland domain `cfg.regularLocus` for every root configuration `cfg` and the
exponential-conjugated action `pdoActionPoly` of holomorphic partial differential operators on
polynomial families $P(x)(z) e^{\langle z, x \rangle}$, together with coefficient analyticity,
degree bounds, iterated conjugated derivatives, and leading homogeneous symbol factorization.

## Main declarations

* `RootConfig.regularLocus_nonempty`: non-emptiness of the regular CMS locus `cfg.regularLocus` for
  every root/vector configuration `cfg`.
* `coeffPartialDeriv`, `conjDeriv`, `conjDeriv_conjDeriv_eq`: coordinatewise polynomial partial
  derivative $\partial_{x_i} P(x)$ and exponential-conjugated first-order operator
  $\partial_{x_i} + z_i$, with degree drop when the top homogeneous component is $x$-independent.
* `iterConjDeriv`, `pdoActionPoly`, `pdoActionPoly_apply_exp`, `pdoActionPoly_analytic_and_deg`:
  iterated conjugated partial derivatives and polynomial action satisfying
  $(L(P(\cdot) e^{\langle z, \cdot \rangle}))(x) = (\mathrm{pdoActionPoly}(L, P)(x))(z)
  e^{\langle z, x \rangle}$, analyticity of coefficients, degree bound, and top homogeneous
  component factorization.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  (lines 372–378):
  `RootConfig.regularLocus_nonempty`, `pdoActionPoly`, `pdoActionPoly_apply_exp`,
  `pdoActionPoly_analytic_and_deg`.
*  (lines 515–523):
  `coeffPartialDeriv`, `conjDeriv`, `conjDeriv_conjDeriv_eq`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Non-Emptiness of the Regular CMS Locus -/

private lemma sinh_ne_zero_of_norm_pos_lt_pi {z : ℂ} (hpos : 0 < ‖z‖) (hlt : ‖z‖ < Real.pi) :
    Complex.sinh z ≠ 0 := by
  intro hsinh
  have h2 := Complex.two_sinh z
  rw [hsinh, mul_zero] at h2
  have hexp_eq : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp h2.symm
  have hexp2 : Complex.exp (2 * z) = 1 := by
    calc Complex.exp (2 * z) = Complex.exp (z + z) := by congr 1; ring
      _ = Complex.exp z * Complex.exp z := Complex.exp_add z z
      _ = Complex.exp z * Complex.exp (-z) := by rw [hexp_eq]
      _ = Complex.exp (z + -z) := (Complex.exp_add z (-z)).symm
      _ = 1 := by simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp2
  have hzk : z = (k : ℂ) * (Real.pi * Complex.I) := by linear_combination hk / 2
  by_cases hk0 : k = 0
  · subst hk0; simp [hzk] at hpos
  · have hnorm : ‖z‖ = |(k : ℝ)| * Real.pi := by
      rw [hzk, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : Real.pi ≤ ‖z‖ := by rw [hnorm]; nlinarith [Real.pi_pos]
    linarith

/-- For every root/vector configuration `cfg`, the regular CMS locus `cfg.regularLocus` is
non-empty. -/
theorem RootConfig.regularLocus_nonempty {n : ℕ} (cfg : RootConfig n) :
    cfg.regularLocus.Nonempty := by
  classical
  have hdense := dense_compl_finset_hyperplanes cfg.posRoots (fun γ ↦ γ) (fun _ ↦ 0)
    (fun γ hγ ↦ cfg.ne_zero_of_mem_posRoots hγ)
  obtain ⟨w, hw⟩ := hdense.nonempty
  have hw' : ∀ γ ∈ cfg.posRoots, bilinPair γ w ≠ 0 := hw
  let M : ℝ := 1 + ∑ γ ∈ cfg.posRoots, ‖bilinPair γ w‖
  have hsum_nonneg : 0 ≤ ∑ γ ∈ cfg.posRoots, ‖bilinPair γ w‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_gt : ∀ γ ∈ cfg.posRoots, ‖bilinPair γ w‖ < M := fun γ hγ ↦ by
    have hle : ‖bilinPair γ w‖ ≤ ∑ δ ∈ cfg.posRoots, ‖bilinPair δ w‖ :=
      Finset.single_le_sum (f := fun δ ↦ ‖bilinPair δ w‖) (fun _ _ ↦ norm_nonneg _) hγ
    dsimp only [M]; linarith
  let t : ℝ := Real.pi / (2 * M)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  refine ⟨(t : ℂ) • w, fun γ hγ ↦ ?_⟩
  have hpair : bilinPair γ ((t : ℂ) • w) = (t : ℂ) * bilinPair γ w :=
    bilinPair_smul_right (t : ℂ) γ w
  have hpos : 0 < ‖bilinPair γ ((t : ℂ) • w)‖ := by
    rw [hpair, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact mul_pos ht_pos (norm_pos_iff.mpr (hw' γ hγ))
  have hlt : ‖bilinPair γ ((t : ℂ) • w)‖ < Real.pi := by
    rw [hpair, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖bilinPair γ w‖ ≤ t * M :=
          mul_le_mul_of_nonneg_left (hM_gt γ hγ).le ht_pos.le
      _ = Real.pi / 2 := by dsimp only [t]; field_simp [hM_pos.ne']
      _ < Real.pi := by linarith [Real.pi_pos]
  exact sinh_ne_zero_of_norm_pos_lt_pi hpos hlt

/-! ### 2. Homogeneous Components and Exponential-Conjugated Derivatives -/

section ExponentialConjugation

private def expLeIdx (n B : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (B + 1)).biUnion fun d ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag d

private lemma mem_expLeIdx_iff {n B : ℕ} {ν : Fin n →₀ ℕ} :
    ν ∈ expLeIdx n B ↔ ν.degree ≤ B := by
  simp only [expLeIdx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, ← Finsupp.degree_eq_sum]
  exact ⟨fun ⟨_, hd, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hd, fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩⟩

private lemma analyticOnNhd_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} (hU : IsOpen U)
    {f g : E → F} (hf : AnalyticOnNhd ℂ f U) (hfg : EqOn f g U) :
    AnalyticOnNhd ℂ g U := fun x hx ↦
  (hf x hx).congr (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ hfg hy)

private lemma analyticOnNhd_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) {U : Set E}
    {f : ι → E → F} (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U) :
    AnalyticOnNhd ℂ (fun x ↦ ∑ a ∈ s, f a x) U := fun x hx ↦
  Finset.analyticAt_fun_sum s fun a ha ↦ hf a ha x hx

private lemma coeff_X_mul_eq {n : ℕ} (i : Fin n) (Q : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (MvPolynomial.X i * Q).coeff μ =
      if 1 ≤ μ i then Q.coeff (μ - Finsupp.single i 1) else 0 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.coeff_mul]
  by_cases hi : 1 ≤ μ i
  · simp only [hi, ↓reduceIte]
    have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr hi
    have hmem : (Finsupp.single i 1, μ - Finsupp.single i 1) ∈ Finset.antidiagonal μ :=
      Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)
    rw [Finset.sum_eq_single (Finsupp.single i 1, μ - Finsupp.single i 1)]
    · simp
    · intro ab hab hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h1
      · exfalso; apply hne
        have heq := Finset.mem_antidiagonal.mp hab
        rw [← h1] at heq
        exact Prod.ext h1.symm (by rw [← heq, add_tsub_cancel_left])
      · simp
    · intro hnot; exact (hnot hmem).elim
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1
    · exfalso; apply hi
      have heq := congrArg (fun f : Fin n →₀ ℕ ↦ f i) (Finset.mem_antidiagonal.mp hab)
      rw [← h1] at heq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at heq; omega
    · simp

/-- Multiplying a polynomial `Q` by a homogeneous polynomial `P₀` of degree `N` shifts homogeneous
components by `N`: `(Q * P₀).homogeneousComponent (N + k) = Q.homogeneousComponent k * P₀`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {n : ℕ}
    (Q P₀ : MvPolynomial (Fin n) ℂ) {N : ℕ} (hP₀ : P₀.IsHomogeneous N) (k : ℕ) :
    (Q * P₀).homogeneousComponent (N + k) = Q.homogeneousComponent k * P₀ := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with ha
    · rfl
    · have hb_ne : ab.2.degree ≠ N := by omega
      rw [hP₀.coeff_eq_zero hb_ne, mul_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with ha
    · have hb_ne : ab.2.degree ≠ N := by omega
      rw [hP₀.coeff_eq_zero hb_ne, mul_zero]
    · simp

/-- Homogeneous component of `X i * Q` at degree `k + 1`. -/
theorem homogeneousComponent_X_mul {n : ℕ} (i : Fin n) (Q : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    (MvPolynomial.X i * Q).homogeneousComponent (k + 1) =
      MvPolynomial.X i * Q.homogeneousComponent k := by
  rw [mul_comm, show k + 1 = 1 + k by omega,
    homogeneousComponent_mul_of_isHomogeneous Q (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) k,
    mul_comm]

/-- Coordinate partial derivative `∂_{x_i}` applied coefficientwise to a polynomial family
`P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ` of uniform degree `≤ B`. -/
noncomputable def coeffPartialDeriv {n : ℕ} (B : ℕ) (i : Fin n)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ ν ∈ expLeIdx n B,
    MvPolynomial.C (TauCeti.partialDeriv i (fun y ↦ (P y).coeff ν) x) *
      MvPolynomial.monomial ν 1

/-- Conjugated first-order differential operator `∂_{x_i} + z_i` acting on polynomial families of
uniform degree `≤ B` so that
`∂_{x_i} (P(x)(z) e^{⟨z, x⟩}) = (conjDeriv B i P x)(z) e^{⟨z, x⟩}`. -/
noncomputable def conjDeriv {n : ℕ} (B : ℕ) (i : Fin n)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  coeffPartialDeriv B i P x + MvPolynomial.X i * P x

/-- Definitional expansion of `conjDeriv`. -/
theorem conjDeriv_apply {n : ℕ} (B : ℕ) (i : Fin n)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    conjDeriv B i P x = coeffPartialDeriv B i P x + MvPolynomial.X i * P x := by rfl

private lemma coeff_coeffPartialDeriv {n : ℕ} (B : ℕ) (i : Fin n)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (μ : Fin n →₀ ℕ) :
    (coeffPartialDeriv B i P x).coeff μ =
      if μ ∈ expLeIdx n B then TauCeti.partialDeriv i (fun y ↦ (P y).coeff μ) x else 0 := by
  classical
  simp only [coeffPartialDeriv, MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial,
    MvPolynomial.coeff_monomial, mul_one]
  by_cases hμ : μ ∈ expLeIdx n B
  · simp only [hμ, ↓reduceIte]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne; exact ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim
    · intro hnot; exact (hnot hμ).elim
  · simp only [hμ, ↓reduceIte]
    exact Finset.sum_eq_zero fun ν hν ↦ ite_eq_right_iff.mpr fun h0 ↦ (hμ (h0 ▸ hν)).elim

/-- On any open set `U` where `(P y).totalDegree ≤ B`, every multi-index coefficient of
`coeffPartialDeriv B i P x` is the coordinate partial derivative of `y ↦ (P y).coeff μ`. -/
theorem coeff_coeffPartialDeriv_of_deg_le {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {B : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U)
    (μ : Fin n →₀ ℕ) :
    (coeffPartialDeriv B i P x).coeff μ =
      TauCeti.partialDeriv i (fun y ↦ (P y).coeff μ) x := by
  rw [coeff_coeffPartialDeriv]
  split_ifs with hμ
  · rfl
  · have hlt : B < μ.degree := not_le.mp (mt mem_expLeIdx_iff.mpr hμ)
    have hzero : EqOn (fun y ↦ (P y).coeff μ) 0 U := fun y hy ↦ by
      dsimp only
      rw [Pi.zero_apply, MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact (hdeg y hy).trans_lt hlt)]
    rw [partialDeriv_congr_of_isOpen hU i hzero hx, TauCeti.partialDeriv_zero_fun, Pi.zero_apply]

private lemma totalDegree_C_mul_le {n : ℕ} (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.C c * q).totalDegree ≤ q.totalDegree := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.totalDegree_smul_le c q

/-- Total degree bound `(coeffPartialDeriv B i P x).totalDegree ≤ B`. -/
theorem totalDegree_coeffPartialDeriv_le {n : ℕ} (B : ℕ) (i : Fin n)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (coeffPartialDeriv B i P x).totalDegree ≤ B :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν hν ↦
    (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_monomial_le _ _).trans (by
      simp only [Finsupp.sum, id_eq, ← Finsupp.degree_apply]
      exact mem_expLeIdx_iff.mp hν)))

/-- Refined total degree bound: if `(P y).totalDegree ≤ d` on an open set `U`, then
`(coeffPartialDeriv B i P x).totalDegree ≤ d` for all `x ∈ U` (for any truncation bound `B`). -/
theorem totalDegree_coeffPartialDeriv_le_of_deg_le {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (B : ℕ) {d : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ d) (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    (coeffPartialDeriv B i P x).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν _ ↦ ?_)
  by_cases hgt : d < ν.degree
  · have hzero : EqOn (fun y ↦ (P y).coeff ν) 0 U := fun y hy ↦ by
      dsimp only
      rw [Pi.zero_apply, MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact (hdeg y hy).trans_lt hgt)]
    rw [partialDeriv_congr_of_isOpen hU i hzero hx, TauCeti.partialDeriv_zero_fun, Pi.zero_apply,
      map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le d
  · refine (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_monomial_le _ _).trans ?_)
    simp only [Finsupp.sum, id_eq, ← Finsupp.degree_apply]; omega

/-- If `P` is constant on an open set `U`, `coeffPartialDeriv B i P` vanishes on `U`. -/
theorem coeffPartialDeriv_eq_zero_of_eqOn_const {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (B : ℕ) {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ} {P₀ : MvPolynomial (Fin n) ℂ}
    (hconst : ∀ y ∈ U, P y = P₀) (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    coeffPartialDeriv B i P x = 0 := by
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have hzero : EqOn (fun y ↦ (P y).coeff ν) (fun _ ↦ P₀.coeff ν) U := fun y hy ↦ by
    dsimp only; rw [hconst y hy]
  rw [partialDeriv_congr_of_isOpen hU i hzero hx]
  simp [TauCeti.partialDeriv_apply]

/-- Degree drop under `coeffPartialDeriv`: if `1 ≤ B`, `(P y).totalDegree ≤ B`, and
`(P y).homogeneousComponent B = P₀` is independent of `y ∈ U`, then
`(coeffPartialDeriv B i P x).totalDegree ≤ B - 1` on `U`. -/
theorem totalDegree_coeffPartialDeriv_le_sub_one_of_homogeneousComponent_const
    {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {B : ℕ} (hB : 1 ≤ B)
    {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ} {P₀ : MvPolynomial (Fin n) ℂ}
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B)
    (htop : ∀ y ∈ U, (P y).homogeneousComponent B = P₀)
    (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    (coeffPartialDeriv B i P x).totalDegree ≤ B - 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν _ ↦ ?_)
  by_cases hge : B ≤ ν.degree
  · let c : ℂ := if ν.degree = B then P₀.coeff ν else 0
    have hc_on : EqOn (fun y ↦ (P y).coeff ν) (fun _ ↦ c) U := fun y hy ↦ by
      dsimp only [c]
      by_cases heq : ν.degree = B
      · have hcomp := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff ν) (htop y hy)
        simpa [MvPolynomial.coeff_homogeneousComponent, heq] using hcomp
      · simp only [heq, ↓reduceIte]
        have hgt : B < ν.degree := lt_of_le_of_ne hge (Ne.symm heq)
        exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          (by rw [← Finsupp.degree_apply]; exact (hdeg y hy).trans_lt hgt)
    have h0 : TauCeti.partialDeriv i (fun y ↦ (P y).coeff ν) x = 0 := by
      rw [partialDeriv_congr_of_isOpen hU i hc_on hx]
      simp [TauCeti.partialDeriv_apply]
    rw [h0, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_monomial_le _ _).trans ?_)
    simp only [Finsupp.sum, id_eq, ← Finsupp.degree_apply]; omega

/-- Analyticity of coefficients of `coeffPartialDeriv B i P` on an open domain `U`. -/
theorem analyticOnNhd_coeff_coeffPartialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (B : ℕ) (i : Fin n) {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U) (μ : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (coeffPartialDeriv B i P x).coeff μ) U := by
  by_cases hμ : μ ∈ expLeIdx n B
  · exact analyticOnNhd_congr hU (analyticOnNhd_partialDeriv hU (hanal μ) i) fun x _ ↦ by
      simp [coeff_coeffPartialDeriv, hμ]
  · exact analyticOnNhd_congr hU (analyticOnNhd_const (v := (0 : ℂ))) fun x _ ↦ by
      simp [coeff_coeffPartialDeriv, hμ]

private lemma analyticOnNhd_coeff_X_mul {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (i : Fin n) {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U) (μ : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (MvPolynomial.X i * P x).coeff μ) U := by
  by_cases hi : 1 ≤ μ i
  · exact analyticOnNhd_congr hU (hanal (μ - Finsupp.single i 1)) fun x _ ↦ by
      simp [coeff_X_mul_eq, hi]
  · exact analyticOnNhd_congr hU (analyticOnNhd_const (v := (0 : ℂ))) fun x _ ↦ by
      simp [coeff_X_mul_eq, hi]

/-- Analyticity of coefficients of `conjDeriv B i P` on an open domain `U`. -/
theorem analyticOnNhd_coeff_conjDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (B : ℕ) (i : Fin n) {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U) (μ : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (conjDeriv B i P x).coeff μ) U :=
  analyticOnNhd_congr hU
    ((analyticOnNhd_coeff_coeffPartialDeriv hU B i hanal μ).add
      (analyticOnNhd_coeff_X_mul hU i hanal μ))
    fun x _ ↦ by simp [conjDeriv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Total degree bound `(conjDeriv B i P x).totalDegree ≤ B + 1` when `(P x).totalDegree ≤ B`. -/
theorem totalDegree_conjDeriv_le {n : ℕ} {U : Set (Fin n → ℂ)}
    {B : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    (conjDeriv B i P x).totalDegree ≤ B + 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((totalDegree_coeffPartialDeriv_le B i P x).trans (Nat.le_succ B)) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
    (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
  have hPx := hdeg x hx
  omega

/-- Second-order conjugated derivative expansion
$(\partial_{x_i} + z_i)^2 P = \partial_{x_i}^2 P + 2 z_i \partial_{x_i} P + z_i^2 P$ on an open
domain `U`. -/
theorem conjDeriv_conjDeriv_eq {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {B : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U)
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    conjDeriv (B + 1) i (conjDeriv B i P) x =
      coeffPartialDeriv (B + 1) i (coeffPartialDeriv B i P) x +
        MvPolynomial.C 2 * (MvPolynomial.X i * coeffPartialDeriv B i P x) +
        MvPolynomial.X i ^ 2 * P x := by
  have hcomm : coeffPartialDeriv (B + 1) i (fun y ↦ MvPolynomial.X i * P y) x =
      MvPolynomial.X i * coeffPartialDeriv B i P x := by
    ext μ
    rw [coeff_coeffPartialDeriv_of_deg_le hU
      (fun y hy ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
        have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
          (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
        have := hdeg y hy; omega)) i hx μ]
    by_cases hi : 1 ≤ μ i
    · have hsub : EqOn (fun y ↦ (MvPolynomial.X i * P y).coeff μ)
          (fun y ↦ (P y).coeff (μ - Finsupp.single i 1)) U := fun y _ ↦ by
        simp [coeff_X_mul_eq, hi]
      rw [partialDeriv_congr_of_isOpen hU i hsub hx,
        coeff_X_mul_eq, coeff_coeffPartialDeriv_of_deg_le hU hdeg i hx _]
      simp only [hi, ↓reduceIte]
    · have hzero : EqOn (fun y ↦ (MvPolynomial.X i * P y).coeff μ) 0 U :=
        fun y _ ↦ by simp [coeff_X_mul_eq, hi]
      rw [partialDeriv_congr_of_isOpen hU i hzero hx,
        TauCeti.partialDeriv_zero_fun, Pi.zero_apply, coeff_X_mul_eq]
      simp only [hi, ↓reduceIte]
  have hcpd_add : coeffPartialDeriv (B + 1) i (conjDeriv B i P) x =
      coeffPartialDeriv (B + 1) i (coeffPartialDeriv B i P) x +
        coeffPartialDeriv (B + 1) i (fun y ↦ MvPolynomial.X i * P y) x := by
    ext μ
    rw [coeff_coeffPartialDeriv_of_deg_le hU
      (fun _ hy ↦ totalDegree_conjDeriv_le hdeg i hy) i hx μ,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_coeffPartialDeriv_of_deg_le hU
      (fun y _ ↦ (totalDegree_coeffPartialDeriv_le B i P y).trans (Nat.le_succ _))
      i hx μ,
      coeff_coeffPartialDeriv_of_deg_le hU
      (fun y hy ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
        have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
          (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
        have := hdeg y hy; omega)) i hx μ]
    exact partialDeriv_add_of_isOpen
      (analyticOnNhd_coeff_coeffPartialDeriv hU B i hanal μ)
      (analyticOnNhd_coeff_X_mul hU i hanal μ) i hx
  have hC2 : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin n) ℂ) = 2 :=
    map_ofNat MvPolynomial.C 2
  rw [conjDeriv, hcpd_add, hcomm, conjDeriv, hC2]
  ring

/-- First-order exponential conjugation rule
`∂_{x_i} (P(y)(z) e^{⟨z, y⟩})|_{y = x} = (conjDeriv B i P x)(z) e^{⟨z, x⟩}` on an open set `U`. -/
theorem partialDeriv_eval_mul_exp {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {B : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U)
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (i : Fin n) (z : Fin n → ℂ)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i (fun y ↦ MvPolynomial.eval z (P y) * Complex.exp (bilinPair z y)) x =
      MvPolynomial.eval z (conjDeriv B i P x) * Complex.exp (bilinPair z x) := by
  have heval_eq : EqOn (fun y ↦ MvPolynomial.eval z (P y))
      (fun y ↦ ∑ ν ∈ expLeIdx n B, (P y).coeff ν * ∏ j : Fin n, z j ^ ν j) U := fun y hy ↦ by
    dsimp only
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_subset (fun ν hν ↦ mem_expLeIdx_iff.mpr (by
      rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hν).trans (hdeg y hy)))
      fun ν _ hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot]
  have heval_anal : AnalyticOnNhd ℂ (fun y ↦ MvPolynomial.eval z (P y)) U :=
    analyticOnNhd_congr hU
      (analyticOnNhd_sum (expLeIdx n B) fun ν _ ↦
        (hanal ν).mul (analyticOnNhd_const (v := ∏ j : Fin n, z j ^ ν j)))
      fun _ hy ↦ (heval_eq hy).symm
  have hexp_anal : AnalyticOnNhd ℂ (fun y ↦ Complex.exp (bilinPair z y)) U :=
    ((analyticOnNhd_bilinPair_right z).cexp).mono (subset_univ U)
  rw [partialDeriv_mul_of_isOpen heval_anal hexp_anal i hx, partialDeriv_congr_of_isOpen hU i
    heval_eq hx, partialDeriv_sum_of_isOpen (expLeIdx n B)
    (fun ν _ ↦ (hanal ν).mul (analyticOnNhd_const (v := ∏ j : Fin n, z j ^ ν j))) i hx,
    partialDeriv_exp_bilinPair]
  have hterm : ∀ ν ∈ expLeIdx n B,
      TauCeti.partialDeriv i (fun y ↦ (P y).coeff ν * ∏ j : Fin n, z j ^ ν j) x =
        TauCeti.partialDeriv i (fun y ↦ (P y).coeff ν) x * ∏ j : Fin n, z j ^ ν j := by
    intro ν _
    rw [partialDeriv_mul_of_isOpen (hanal ν)
      (analyticOnNhd_const (v := ∏ j : Fin n, z j ^ ν j)) i hx]
    simp [TauCeti.partialDeriv_apply]
  rw [Finset.sum_congr rfl hterm]
  have h1 : MvPolynomial.eval z (coeffPartialDeriv B i P x) =
      ∑ ν ∈ expLeIdx n B,
        TauCeti.partialDeriv i (fun y ↦ (P y).coeff ν) x * ∏ j : Fin n, z j ^ ν j := by
    rw [coeffPartialDeriv, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun j _ ↦ pow_zero (z j))]
  rw [conjDeriv, map_add, map_mul, MvPolynomial.eval_X, h1]; ring

/-- Iterated conjugated differential operator $\prod_{i} (\partial_{x_i} + z_i)^{\alpha_i}$
acting on polynomial families of uniform degree `≤ B`. -/
noncomputable def iterConjDeriv {n : ℕ} (B : ℕ) (α : Fin n →₀ ℕ)
    (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ) : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ :=
  (List.finRange n).foldr (fun i Q ↦ (conjDeriv (B + α.degree) i)^[α i] Q) P

private lemma iterConjDeriv_props {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {B : ℕ} {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U)
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (α : Fin n →₀ ℕ) :
    (∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (iterConjDeriv B α P y).coeff ν) U) ∧
    (∀ y ∈ U, (iterConjDeriv B α P y).totalDegree ≤ B + α.degree) ∧
    (∀ y ∈ U, (iterConjDeriv B α P y).homogeneousComponent (B + α.degree) =
      MvPolynomial.monomial α 1 * (P y).homogeneousComponent B) ∧
    (∀ z : Fin n → ℂ, ∀ y ∈ U,
      iterPartialDeriv α (fun w ↦ MvPolynomial.eval z (P w) * Complex.exp (bilinPair z w)) y =
        MvPolynomial.eval z (iterConjDeriv B α P y) * Complex.exp (bilinPair z y)) := by
  let M := B + α.degree
  have hit_congr : ∀ (i : Fin n) (k : ℕ) {f g : (Fin n → ℂ) → ℂ},
      EqOn f g U → EqOn ((TauCeti.partialDeriv i)^[k] f) ((TauCeti.partialDeriv i)^[k] g) U := by
    intro i k f g hfg; induction k with
    | zero => exact hfg
    | succ k ih =>
      intro y hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact partialDeriv_congr_of_isOpen hU i ih hy
  have hit : ∀ (i : Fin n) (k : ℕ) (d : ℕ), d + k ≤ M →
      ∀ (Q : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
      (∀ ν, AnalyticOnNhd ℂ (fun y ↦ (Q y).coeff ν) U) →
      (∀ y ∈ U, (Q y).totalDegree ≤ d) →
      (∀ ν, AnalyticOnNhd ℂ (fun y ↦ ((conjDeriv M i)^[k] Q y).coeff ν) U) ∧
      (∀ y ∈ U, ((conjDeriv M i)^[k] Q y).totalDegree ≤ d + k) ∧
      (∀ y ∈ U, ((conjDeriv M i)^[k] Q y).homogeneousComponent (d + k) =
        (MvPolynomial.X i) ^ k * (Q y).homogeneousComponent d) ∧
      (∀ z : Fin n → ℂ, ∀ y ∈ U,
        (TauCeti.partialDeriv i)^[k]
          (fun w ↦ MvPolynomial.eval z (Q w) * Complex.exp (bilinPair z w)) y =
          MvPolynomial.eval z ((conjDeriv M i)^[k] Q y) * Complex.exp (bilinPair z y)) := by
    intro i k; induction k with
    | zero =>
      intro d _ Q ha hd
      refine ⟨ha, hd, fun y _ ↦ ?_, fun z y _ ↦ by simp⟩
      simp only [Nat.add_zero, Function.iterate_zero, id_eq, pow_zero, one_mul]
    | succ k ih =>
      intro d hdk Q ha hd
      obtain ⟨ha1, hd1, hh1, he1⟩ := ih d (by dsimp only [M] at hdk ⊢; omega) Q ha hd
      refine ⟨fun ν ↦ by
          simpa only [Function.iterate_succ_apply'] using
            analyticOnNhd_coeff_conjDeriv hU M i ha1 ν,
        fun y hy ↦ ?_, fun y hy ↦ ?_, fun z y hy ↦ ?_⟩
      · rw [Function.iterate_succ_apply', conjDeriv]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_coeffPartialDeriv_le_of_deg_le hU M hd1 i hy).trans (Nat.le_succ _)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
            (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
          have hdk' := hd1 y hy; omega
      · have hcpd_deg : (coeffPartialDeriv M i ((conjDeriv M i)^[k] Q) y).totalDegree ≤ d + k :=
          totalDegree_coeffPartialDeriv_le_of_deg_le hU M hd1 i hy
        rw [Function.iterate_succ_apply', conjDeriv, map_add,
          MvPolynomial.homogeneousComponent_eq_zero (d + (k + 1)) _
            (hcpd_deg.trans_lt (by omega)),
          zero_add, ← add_assoc, homogeneousComponent_X_mul, hh1 y hy, pow_succ', mul_assoc]
      · have hd1_M : ∀ w ∈ U, ((conjDeriv M i)^[k] Q w).totalDegree ≤ M := fun w hw ↦
          (hd1 w hw).trans (by dsimp only [M] at hdk ⊢; omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          partialDeriv_congr_of_isOpen hU i (fun w hw ↦ he1 z w hw) hy,
          partialDeriv_eval_mul_exp hU ha1 hd1_M i z hy]
  have hfold : ∀ l : List (Fin n), l.Nodup → (l.map ⇑α).sum ≤ α.degree →
      (∀ ν, AnalyticOnNhd ℂ
        (fun y ↦ (l.foldr (fun i Q ↦ (conjDeriv M i)^[α i] Q) P y).coeff ν) U) ∧
      (∀ y ∈ U, (l.foldr (fun i Q ↦ (conjDeriv M i)^[α i] Q) P y).totalDegree ≤
        B + (l.map ⇑α).sum) ∧
      (∀ y ∈ U, (l.foldr (fun i Q ↦ (conjDeriv M i)^[α i] Q) P y).homogeneousComponent
        (B + (l.map ⇑α).sum) =
        (l.map fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i).prod *
          (P y).homogeneousComponent B) ∧
      (∀ z : Fin n → ℂ, ∀ y ∈ U,
        l.foldr (fun i g ↦ (TauCeti.partialDeriv i)^[α i] g)
          (fun w ↦ MvPolynomial.eval z (P w) * Complex.exp (bilinPair z w)) y =
          MvPolynomial.eval z (l.foldr (fun i Q ↦ (conjDeriv M i)^[α i] Q) P y) *
            Complex.exp (bilinPair z y)) := by
    intro l hl hsum_le; induction l with
    | nil =>
      refine ⟨hanal, fun y hy ↦ by simpa using hdeg y hy, fun y _ ↦ ?_, fun _ _ _ ↦ rfl⟩
      simp
    | cons i l ih =>
      obtain ⟨_, hl_nd⟩ := List.nodup_cons.mp hl
      have hsum_cons : ((i :: l).map ⇑α).sum = α i + (l.map ⇑α).sum := by simp
      obtain ⟨ha1, hd1, hh1, he1⟩ := ih hl_nd (by omega)
      obtain ⟨ha2, hd2, hh2, he2⟩ := hit i (α i) (B + (l.map ⇑α).sum)
        (by dsimp only [M]; omega) _ ha1 hd1
      refine ⟨ha2, fun y hy ↦ ?_, fun y hy ↦ ?_, fun z y hy ↦ ?_⟩
      · rw [List.foldr_cons, hsum_cons, ← add_assoc, add_right_comm]
        exact hd2 y hy
      · have hdeg_eq : B + ((i :: l).map ⇑α).sum = (B + (l.map ⇑α).sum) + α i := by omega
        rw [List.foldr_cons, hdeg_eq, hh2 y hy, hh1 y hy, List.map_cons, List.prod_cons, mul_assoc]
      · rw [List.foldr_cons, List.foldr_cons,
          hit_congr i (α i) (fun w hw ↦ he1 z w hw) hy, he2 z y hy]
  have hsum_deg : ((List.finRange n).map ⇑α).sum = α.degree := by
    rw [← Fin.sum_univ_def, ← Finsupp.degree_eq_sum]
  obtain ⟨ha_fin, hd_fin, hh_fin, he_fin⟩ :=
    hfold (List.finRange n) (List.nodup_finRange n) hsum_deg.le
  have hprod_mon :
      ((List.finRange n).map fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i).prod =
        MvPolynomial.monomial α 1 := by
    rw [← Fin.prod_univ_def, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ pow_zero _)]
  refine ⟨ha_fin, fun y hy ↦ ?_, fun y hy ↦ ?_, fun z y hy ↦ ?_⟩
  · simpa [iterConjDeriv, M, hsum_deg] using hd_fin y hy
  · simpa [iterConjDeriv, M, hsum_deg, hprod_mon] using hh_fin y hy
  · rw [iterPartialDeriv_def, iterConjDeriv]
    exact he_fin z y hy

/-- Exponential-conjugated action of `L : HolomorphicPDO n U` on a polynomial family
`P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ` of uniform degree `≤ B` so that
`L (P(x)(z) e^{⟨z, x⟩}) = (pdoActionPoly B L P x)(z) e^{⟨z, x⟩}` on `U`. -/
noncomputable def pdoActionPoly {n : ℕ} {U : Set (Fin n → ℂ)} (B : ℕ)
    (L : HolomorphicPDO n U) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ α ∈ L.toFinsupp.support, MvPolynomial.C (L.coeff α x) * iterConjDeriv B α P x

/-- Conjugated action identity
`L (P(x)(z) e^{⟨z, x⟩}) = (pdoActionPoly B L P x)(z) e^{⟨z, x⟩}` on an open set `U`. -/
theorem pdoActionPoly_apply_exp {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {B : ℕ}
    (L : HolomorphicPDO n U) {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U)
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) (z : Fin n → ℂ) {x : Fin n → ℂ} (hx : x ∈ U) :
    L.apply (fun y ↦ MvPolynomial.eval z (P y) * Complex.exp (bilinPair z y)) x =
      MvPolynomial.eval z (pdoActionPoly B L P x) * Complex.exp (bilinPair z x) := by
  rw [L.apply_def, pdoActionPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  obtain ⟨_, _, _, he⟩ := iterConjDeriv_props hU hanal hdeg α
  rw [he z x hx, map_mul, MvPolynomial.eval_C]; ring

/-- Coefficient analyticity, total degree bound `B + k`, and top degree-`(B + k)` homogeneous
symbol factorization of `pdoActionPoly B L P` for any `L : HolomorphicPDO n U` of order `≤ k`. -/
theorem pdoActionPoly_analytic_and_deg {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {B k : ℕ} {L : HolomorphicPDO n U} (hord : L.order ≤ (k : WithBot ℕ))
    {P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hanal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (P y).coeff ν) U)
    (hdeg : ∀ y ∈ U, (P y).totalDegree ≤ B) :
    (∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (pdoActionPoly B L P y).coeff ν) U) ∧
    (∀ y ∈ U, (pdoActionPoly B L P y).totalDegree ≤ B + k) ∧
    (∀ y ∈ U, (pdoActionPoly B L P y).homogeneousComponent (B + k) =
      (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k,
        MvPolynomial.C (L.coeff α y) * MvPolynomial.monomial α 1) *
        (P y).homogeneousComponent B) := by
  have hα_le : ∀ α ∈ L.toFinsupp.support, α.degree ≤ k := fun α hα ↦ by
    by_contra hgt; push Not at hgt
    exact Finsupp.mem_support_iff.mp hα ((L.order_le_coe_iff k).mp hord α hgt)
  refine ⟨fun ν ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact analyticOnNhd_congr hU
      (analyticOnNhd_sum L.toFinsupp.support fun α _ ↦
        (L.analytic_coeff hU α).mul ((iterConjDeriv_props hU hanal hdeg α).1 ν))
      fun y _ ↦ by simp [pdoActionPoly]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
    refine (totalDegree_C_mul_le _ _).trans ?_
    have h1 := (iterConjDeriv_props hU hanal hdeg α).2.1 y hy
    have h2 := hα_le α hα
    omega
  · classical
    rw [pdoActionPoly, map_sum, Finset.sum_mul]
    let s := L.toFinsupp.support ∪ (Finset.univ : Finset (Fin n)).finsuppAntidiag k
    have h1 : (∑ α ∈ L.toFinsupp.support,
        (MvPolynomial.C (L.coeff α y) * iterConjDeriv B α P y).homogeneousComponent (B + k)) =
        ∑ α ∈ s,
          (MvPolynomial.C (L.coeff α y) * iterConjDeriv B α P y).homogeneousComponent (B + k) :=
      Finset.sum_subset Finset.subset_union_left fun α _ hnot ↦ by
        simp [HolomorphicPDO.coeff_def, Finsupp.notMem_support_iff.mp hnot]
    have h2 : (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k,
        (MvPolynomial.C (L.coeff α y) * MvPolynomial.monomial α 1) *
          (P y).homogeneousComponent B) =
        ∑ α ∈ s,
          (if α.degree = k then
            (MvPolynomial.C (L.coeff α y) * MvPolynomial.monomial α 1) *
              (P y).homogeneousComponent B else 0) := by
      have hsub : (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k,
          (if α.degree = k then
            (MvPolynomial.C (L.coeff α y) * MvPolynomial.monomial α 1) *
              (P y).homogeneousComponent B else 0)) =
          ∑ α ∈ s,
            (if α.degree = k then
              (MvPolynomial.C (L.coeff α y) * MvPolynomial.monomial α 1) *
                (P y).homogeneousComponent B else 0) :=
        Finset.sum_subset Finset.subset_union_right fun α _ hnot ↦ by
          have hne : α.degree ≠ k := by
            simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hnot
          simp [hne]
      rw [← hsub]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have heq : α.degree = k := by
        simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hα
      simp [heq]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun α hs ↦ ?_
    by_cases hαk : α.degree = k
    · simp only [hαk, ↓reduceIte]
      rw [MvPolynomial.homogeneousComponent_C_mul, ← hαk,
        (iterConjDeriv_props hU hanal hdeg α).2.2.1 y hy, mul_assoc]
    · simp only [hαk, ↓reduceIte]
      have hlt : α.degree < k := by
        rcases Finset.mem_union.mp hs with hL | hA
        · exact lt_of_le_of_ne (hα_le α hL) hαk
        · have heq : α.degree = k := by
            simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hA
          exact (hαk heq).elim
      have htd : (MvPolynomial.C (L.coeff α y) * iterConjDeriv B α P y).totalDegree ≤
          B + α.degree :=
        (totalDegree_C_mul_le _ _).trans
          ((iterConjDeriv_props hU hanal hdeg α).2.1 y hy)
      exact MvPolynomial.homogeneousComponent_eq_zero (B + k) _ (htd.trans_lt (by omega))

end ExponentialConjugation

end Papers.arxiv_2204_03677
