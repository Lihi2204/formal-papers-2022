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

public import Papers.arxiv_2204_03677.AG2Config
public import Papers.arxiv_2204_03677.BakerAkhiezerAxioms
public import Papers.arxiv_2204_03677.CMSHamiltonian
public import Papers.arxiv_2204_03677.ChalykhIteration
public import Papers.arxiv_2204_03677.ChalykhSeed
public import Papers.arxiv_2204_03677.DifferentialOperators
public import Papers.arxiv_2204_03677.FirstDualOperator
public import Papers.arxiv_2204_03677.SecondDualOperator
public import Papers.arxiv_2204_03677.ShiftOpFaithfulness
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases

/-!
# Explicit $AG_2$ Baker–Akhiezer Function, Bispectrality, and Commutativity $[\mathcal{D}_1,
\mathcal{D}_2] = 0$

This module establishes, under standard Lean axioms, the explicit Chalykh constructions of the
modified Baker–Akhiezer function $\psi(z, x)$ for the configuration $AG_2$ via both dual
difference operators $\mathcal{D}_1$ and $\mathcal{D}_2$, proves existence, uniqueness, and full
bispectrality on `(ag2Config ω hω m hm).regularLocus`, deduces exact commutativity
$[\mathcal{D}_1, \mathcal{D}_2] = 0$ in `RationalShiftOp 2` from operator faithfulness, and
supplies an explicit unconditional non-vacuity witness at $\omega = 1$, $m = 1$, $x = (1, 1)$.

## Main declarations

* `exists_chalykhFactor_ne_zero`, `exists_chalykhC_ne_zero_firstDualOp`,
  `exists_chalykhC_ne_zero_secondDualOp`: non-vanishing of the Chalykh normalization denominators
  $c_1(x)$ and $c_2(x)$ on open dense subsets of $\mathbb{C}^2$.
* `ag2FirstBAFormula`, `ag2FirstBAFormula_isBakerAkhiezerAt`, `ag2FirstBA`,
  `isBakerAkhiezer_ag2FirstBA`, `ag2FirstBA_eq_formula`, `ag2FirstBA_eigenfunction`: first Chalykh
  construction via $\mathcal{D}_1$, holomorphic extension to all of `(ag2Config ...).regularLocus`,
  and the eigenvalue equation $\mathcal{D}_1 \psi = \mu_1(x) \psi$.
* `exists_isBakerAkhiezer_ag2`, `ag2_bakerAkhiezer_unique`: existence and uniqueness of the
  modified Baker–Akhiezer function for $AG_2$.
* `ag2SecondBAFormula`, `ag2SecondBAFormula_isBakerAkhiezerAt`,
  `ag2FirstBA_eq_ag2SecondBAFormula`, `ag2SecondBA_eigenfunction`: second Chalykh construction via
  $\mathcal{D}_2$ and the eigenvalue equation $\mathcal{D}_2 \psi = \mu_2(x) \psi$ across
  `(ag2Config ...).regularLocus`.
* `ag2_bispectrality`, `commute_ag2FirstDualOp_ag2SecondDualOp`, `ag2_nonvacuity`: simultaneous
  CMS, differential-ring, and dual difference-operator bispectrality for $AG_2$, exact
  commutativity $[\mathcal{D}_1, \mathcal{D}_2] = 0$, and non-vacuity witness.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Proposition 1 (, lines 353–355):
  `ag2_bakerAkhiezer_unique`.
* Theorem 2.6 (lines 526–529): `exists_isBakerAkhiezer_ag2`.
* Theorem 5.3 (, lines 974–1037):
  `ag2FirstBAFormula`, `ag2FirstBAFormula_isBakerAkhiezerAt`, `ag2FirstBA`,
  `isBakerAkhiezer_ag2FirstBA`, `ag2FirstBA_eq_formula`, `ag2FirstBA_eigenfunction`.
* Theorem 6.3 (, lines 1213–1237):
  `ag2SecondBAFormula`, `ag2SecondBAFormula_isBakerAkhiezerAt`,
  `ag2FirstBA_eq_ag2SecondBAFormula`, `ag2SecondBA_eigenfunction`, `ag2_bispectrality`.
* Remark 6.1 (lines 1239–1241): `commute_ag2FirstDualOp_ag2SecondDualOp`.

## Formalization notes

See `ChalykhSeed.lean` (`ag2SeedPolyTeX_mul_exp_notMem_ag2QuasiInvariantSubring` for the typo
$s^2\gamma^2$ vs $(s\gamma^2)^2$ in $Q(z)$ at lines 986, 1000, and 1225).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Non-Vanishing of `chalykhFactor` and `chalykhC` on Dense Open Sets -/

section ChalykhNonVanishing

private lemma exp_inj_of_norm_sub_lt_two_pi {z₁ z₂ : ℂ}
    (hlt : ‖z₁ - z₂‖ < 2 * Real.pi) (hexp : Complex.exp z₁ = Complex.exp z₂) :
    z₁ = z₂ := by
  have hexp1 : Complex.exp (z₁ - z₂) = 1 := by
    rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero z₂)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul] at hk; exact sub_eq_zero.mp hk
  · exfalso
    have hnorm : ‖z₁ - z₂‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : 2 * Real.pi ≤ ‖z₁ - z₂‖ := by rw [hnorm]; nlinarith [Real.pi_pos]
    linarith

private lemma exp_natCast_mul (z : ℂ) (k : ℕ) :
    Complex.exp ((k : ℂ) * z) = Complex.exp z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; rw [add_mul, one_mul, Complex.exp_add, ih, pow_succ]

private lemma eq_zero_of_forall_sum_exp_bilinPair_eq_zero {n : ℕ}
    (S : Finset (Fin n → ℂ)) {c : (Fin n → ℂ) → ℂ}
    (hall : ∀ x : Fin n → ℂ, ∑ τ ∈ S, c τ * Complex.exp (bilinPair x τ) = 0)
    {τ₀ : Fin n → ℂ} (hτ₀ : τ₀ ∈ S) : c τ₀ = 0 := by
  classical
  by_contra hc₀
  let pairs : Finset ((Fin n → ℂ) × (Fin n → ℂ)) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  have hdense := dense_compl_finset_hyperplanes pairs (fun p ↦ p.1 - p.2) (fun _ ↦ 0)
    (fun p hp ↦ sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  obtain ⟨v, hv⟩ := hdense.nonempty
  have hv_sep : ∀ τ₁ ∈ S, ∀ τ₂ ∈ S, τ₁ ≠ τ₂ → bilinPair τ₁ v ≠ bilinPair τ₂ v := by
    intro τ₁ h₁ τ₂ h₂ hne heq
    have hp : (τ₁, τ₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hne⟩
    exact hv (τ₁, τ₂) hp (by rw [bilinPair_sub_left, heq, sub_self])
  let M : ℝ := 1 + ∑ τ ∈ S, ‖bilinPair τ v‖
  have hsum_nn : 0 ≤ ∑ τ ∈ S, ‖bilinPair τ v‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_le : ∀ τ ∈ S, ‖bilinPair τ v‖ ≤ M := fun τ hτ ↦ by
    have hle : ‖bilinPair τ v‖ ≤ ∑ σ ∈ S, ‖bilinPair σ v‖ :=
      Finset.single_le_sum (f := fun σ ↦ ‖bilinPair σ v‖) (fun _ _ ↦ norm_nonneg _) hτ
    dsimp only [M]; linarith
  let t : ℝ := Real.pi / (2 * M)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  let u : Fin n → ℂ := (t : ℂ) • v
  have hu_norm : ∀ τ ∈ S, ‖bilinPair τ u‖ ≤ Real.pi / 2 := fun τ hτ ↦ by
    rw [bilinPair_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖bilinPair τ v‖ ≤ t * M := mul_le_mul_of_nonneg_left (hM_le τ hτ) ht_pos.le
      _ = Real.pi / 2 := by dsimp only [t]; field_simp [hM_pos.ne']
  let m := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  let w : Fin m → ℂ := fun i ↦ Complex.exp (bilinPair (e i).1 u)
  have hw_inj : Function.Injective w := by
    intro i j hij
    have hlt : ‖bilinPair (e i).1 u - bilinPair (e j).1 u‖ < 2 * Real.pi := by
      calc ‖bilinPair (e i).1 u - bilinPair (e j).1 u‖
          ≤ ‖bilinPair (e i).1 u‖ + ‖bilinPair (e j).1 u‖ := norm_sub_le _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (hu_norm _ (e i).2) (hu_norm _ (e j).2)
        _ < 2 * Real.pi := by linarith [Real.pi_pos]
    have hpair_eq := exp_inj_of_norm_sub_lt_two_pi hlt hij
    simp only [u, bilinPair_smul_right] at hpair_eq
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hv_eq := mul_left_cancel₀ ht_ne hpair_eq
    by_contra hne
    have hval_ne : (e i).1 ≠ (e j).1 := fun hsub ↦ hne (e.injective (Subtype.ext hsub))
    exact hv_sep (e i).1 (e i).2 (e j).1 (e j).2 hval_ne hv_eq
  let cVec : Fin m → ℂ := fun i ↦ c (e i).1
  have hcVec_ne : cVec ≠ 0 := by
    intro h0
    have hi₀ := congrFun h0 (e.symm ⟨τ₀, hτ₀⟩)
    simp only [cVec, Equiv.apply_symm_apply, Pi.zero_apply] at hi₀
    exact hc₀ hi₀
  have hmulVec : Matrix.mulVec (Matrix.vandermonde w).transpose cVec = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hev := hall ((k.1 : ℂ) • u)
    rw [← Finset.sum_coe_sort S, ← e.sum_comp] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, cVec, bilinPair_comm ((k.1 : ℂ) • u), bilinPair_smul_right, exp_natCast_mul]
    ring
  have hdet0 : ((Matrix.vandermonde w).transpose).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨cVec, hcVec_ne, hmulVec⟩
  rw [Matrix.det_transpose] at hdet0
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj) hdet0

/-- General non-vanishing of `chalykhFactor S κ γ`: whenever `(2 : ℂ) • γ ∈ S`, `γ` is
non-isotropic (`bilinPair γ γ ≠ 0`), and `κ ((2 : ℂ) • γ) ≠ 0`, there exists `x : Fin 2 → ℂ`
with `chalykhFactor S κ γ x ≠ 0`. -/
theorem exists_chalykhFactor_ne_zero {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ}
    {γ : Fin 2 → ℂ} (hmem : (2 : ℂ) • γ ∈ S) (hγ : bilinPair γ γ ≠ 0)
    (hκ : κ ((2 : ℂ) • γ) ≠ 0) :
    ∃ x : Fin 2 → ℂ, chalykhFactor S κ γ x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hc0 : κ ((2 : ℂ) • γ) * bilinPair ((2 : ℂ) • γ) γ = 0 :=
    eq_zero_of_forall_sum_exp_bilinPair_eq_zero S (c := fun τ ↦ κ τ * bilinPair τ γ)
      (fun x ↦ by simpa only [chalykhFactor_apply] using hall x) hmem
  rw [bilinPair_smul_left] at hc0
  exact mul_ne_zero hκ (mul_ne_zero (by norm_num) hγ) hc0

private lemma dense_ne_zero_of_analyticOnNhd {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hne : ∃ x₀ : Fin n → ℂ, f x₀ ≠ 0) :
    Dense {x : Fin n → ℂ | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hy⟩
  by_contra hempty
  have hvan : ∀ z ∈ U, f z = 0 := fun z hz ↦ by
    by_contra hfz
    exact hempty ⟨z, hz, hfz⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact hx₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ y)
    (Filter.eventually_of_mem (hU.mem_nhds hy) hvan) (mem_univ x₀))

private lemma isOpen_and_dense_biInter {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (U : ι → Set α) (hopen : ∀ i ∈ s, IsOpen (U i))
    (hdense : ∀ i ∈ s, Dense (U i)) :
    IsOpen (⋂ i ∈ s, U i) ∧ Dense (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have ha_open := hopen a (Finset.mem_insert_self a s)
    have ha_dense := hdense a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi ↦ hopen i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdense i (Finset.mem_insert_of_mem hi))
    have hbi : (⋂ i ∈ insert a s, U i) = U a ∩ ⋂ i ∈ s, U i := by ext x; simp
    rw [hbi]
    exact ⟨ha_open.inter hs.1, ha_dense.inter_of_isOpen_left hs.2 ha_open⟩

private lemma exists_chalykhC_ne_zero_of_factors {ω : ℂ} (m : ℕ)
    {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ}
    (hfac : ∀ γ ∈ g2PosRoots ω, ∃ x : Fin 2 → ℂ, chalykhFactor S κ γ x ≠ 0) :
    ∃ x₀ : Fin 2 → ℂ, chalykhC ω m S κ x₀ ≠ 0 := by
  let U : (Fin 2 → ℂ) → Set (Fin 2 → ℂ) := fun γ ↦ {x : Fin 2 → ℂ | chalykhFactor S κ γ x ≠ 0}
  have hopen : ∀ γ ∈ g2PosRoots ω, IsOpen (U γ) := fun γ _ ↦
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x ↦
      (analyticOnNhd_chalykhFactor S κ γ x (mem_univ x)).continuousAt) continuous_const
  have hdense : ∀ γ ∈ g2PosRoots ω, Dense (U γ) := fun γ hγ ↦
    dense_ne_zero_of_analyticOnNhd (analyticOnNhd_chalykhFactor S κ γ) (hfac γ hγ)
  obtain ⟨_, h_int_dense⟩ := isOpen_and_dense_biInter (g2PosRoots ω) U hopen hdense
  obtain ⟨x₀, hx₀⟩ := h_int_dense.nonempty
  simp only [mem_iInter] at hx₀
  refine ⟨x₀, ?_⟩
  rw [chalykhC_apply]
  refine mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by norm_num))
    (Finset.prod_ne_zero_iff.mpr fun γ hγ ↦ pow_ne_zero _ (hx₀ γ hγ))

private lemma mem_g2Roots_and_nonisotropic_of_mem_g2PosRoots {ω : ℂ} (hω : ω ≠ 0)
    {γ : Fin 2 → ℂ} (hγ : γ ∈ g2PosRoots ω) :
    γ ∈ g2Roots ω ∧ bilinPair γ γ ≠ 0 := by
  rcases mem_g2PosRoots.mp hγ with hL | hS
  · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
    exact ⟨mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩)),
      bilinPair_ag2Alpha_self_ne_zero hω i⟩
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
    exact ⟨mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)),
      bilinPair_ag2Beta_self_ne_zero hω i⟩

/-- Non-vanishing of the Chalykh denominator $c_1(x)$ for `ag2FirstDualOp` at some point
`x₀ : Fin 2 → ℂ` (hence on an open dense subset of `ℂ²`) when `ω ≠ 0`. -/
theorem exists_chalykhC_ne_zero_firstDualOp (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) :
    ∃ x₀ : Fin 2 → ℂ, chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x₀ ≠ 0 := by
  refine exists_chalykhC_ne_zero_of_factors m fun γ hγ ↦ ?_
  obtain ⟨hγ_g2, hγ_ni⟩ := mem_g2Roots_and_nonisotropic_of_mem_g2PosRoots hω hγ
  have hmem : (2 : ℂ) • γ ∈ twoG2Shifts ω := mem_twoG2Shifts.mpr ⟨γ, hγ_g2, rfl⟩
  exact exists_chalykhFactor_ne_zero hmem hγ_ni (ag2FirstKappa_ne_zero hmem)

/-- Non-vanishing of the Chalykh denominator $c_2(x)$ for `ag2SecondDualOp` at some point
`x₀ : Fin 2 → ℂ` (hence on an open dense subset of `ℂ²`) when `ω ≠ 0` and `1 ≤ m`. -/
theorem exists_chalykhC_ne_zero_secondDualOp (ω : ℂ) (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x₀ : Fin 2 → ℂ, chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x₀ ≠ 0 := by
  refine exists_chalykhC_ne_zero_of_factors m fun γ hγ ↦ ?_
  obtain ⟨_, hγ_ni⟩ := mem_g2Roots_and_nonisotropic_of_mem_g2PosRoots hω hγ
  have hγ_ag2 : γ ∈ ag2Roots ω := mem_ag2Roots.mpr (Or.inl (mem_ag2PosRoots.mpr (Or.inl hγ)))
  have hmem : (2 : ℂ) • γ ∈ twoAG2Shifts ω := mem_twoAG2Shifts.mpr ⟨γ, hγ_ag2, rfl⟩
  exact exists_chalykhFactor_ne_zero hmem hγ_ni (ag2SecondLambda_ne_zero hω hm hmem)

end ChalykhNonVanishing

/-! ### 2. Shared Helpers for Chalykh Formulas and Eigenfunction Extension -/

section SharedHelpers

private lemma isEntireExtension_const_mul_arg {n : ℕ} {D : RationalShiftOp n} (c : ℂ)
    {p q : (Fin n → ℂ) → ℂ} (h : IsEntireExtension D p q) :
    IsEntireExtension D (fun z ↦ c * p z) (fun z ↦ c * q z) := by
  rw [isEntireExtension_iff] at h ⊢
  refine ⟨fun z _ ↦ analyticAt_const.mul (h.1 z (mem_univ z)), fun Q P hQ hP z ↦ ?_⟩
  rw [show MvPolynomial.eval z Q * (c * q z) = c * (MvPolynomial.eval z Q * q z) by ring,
    h.2 Q P hQ hP z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

private lemma applyEntire_const_mul_arg {n : ℕ} {D : RationalShiftOp n} (c : ℂ)
    {p : (Fin n → ℂ) → ℂ} (hp : HasEntireApplication D p) :
    applyEntire D (fun z ↦ c * p z) = fun z ↦ c * applyEntire D p z :=
  (isEntireExtension_const_mul_arg c (applyEntire_spec hp)).applyEntire_eq

private lemma chalykhFormula_isBakerAkhiezerAt {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {D : RationalShiftOp 2} {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℂ}
    (hc : chalykhC ω m S κ x ≠ 0)
    (hstep : ∃ P : MvPolynomial (Fin 2) ℂ,
      HasEntireApplication
        ((D - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∧
      applyRatExp
        ((D - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3)) x
        (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (ag2SeedPoly ω m)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P ∧
      applyEntire
        ((D - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) =
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∈
        ag2QuasiInvariantSubring ω m ∧
      P.totalDegree ≤ 12 * m + 3 ∧
      P.homogeneousComponent (12 * m + 3) =
        MvPolynomial.C (chalykhC ω m S κ x) * (ag2Config ω hω m hm).topHomogeneous) :
    IsBakerAkhiezerAt (ag2Config ω hω m hm) x (fun z ↦ (chalykhC ω m S κ x)⁻¹ *
      applyEntire
        ((D - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
        (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z) := by
  obtain ⟨P, _, _, hent, hmem, hdeg, hhot⟩ := hstep
  let cfg := ag2Config ω hω m hm
  let cInv : ℂ := (chalykhC ω m S κ x)⁻¹
  let P₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C cInv * P
  have hP₁_deg : P₁.totalDegree ≤ P.totalDegree := by
    dsimp only [P₁]
    rw [← MvPolynomial.smul_eq_C_mul]
    exact MvPolynomial.totalDegree_smul_le cInv P
  have hdeg₁ : P₁.totalDegree ≤ cfg.degSum := by
    rw [ag2Config_degSum ω hω m hm]
    exact hP₁_deg.trans hdeg
  have hhot₁ : P₁.homogeneousComponent cfg.degSum = cfg.topHomogeneous := by
    rw [ag2Config_degSum ω hω m hm]
    dsimp only [P₁]
    rw [MvPolynomial.homogeneousComponent_C_mul, hhot, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul]
  have hfac₁ : ∀ z : Fin 2 → ℂ, cInv * applyEntire
      ((D - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
      (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z =
      MvPolynomial.eval z P₁ * Complex.exp (bilinPair z x) := fun z ↦ by
    rw [hent]; dsimp only [P₁]; simp only [map_mul, MvPolynomial.eval_C]; ring
  have hinv_P : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) :=
    (mem_quasiInvariantAnalyticSubring.mp (ag2QuasiInvariantSubring_eq ω hω m hm ▸ hmem)).2
  refine (isBakerAkhiezerAt_iff cfg x _).mpr ⟨⟨P₁, hdeg₁, hhot₁, hfac₁⟩, ?_⟩
  intro α hα s hs z hz
  dsimp only
  rw [hent, hinv_P α hα s hs z hz]

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma eigenfunction_on_regularLocus_of_dense {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {D : RationalShiftOp n} {μ c : (Fin n → ℂ) → ℂ}
    (hμ_cont : Continuous μ) (hc_anal : AnalyticOnNhd ℂ c Set.univ)
    (hc_ne : ∃ x₀ : Fin n → ℂ, c x₀ ≠ 0)
    (hD_app : ∀ x ∈ cfg.regularLocus, HasEntireApplication D (fun w ↦ ψ w x))
    (hD_dense : ∀ x ∈ cfg.regularLocus, c x ≠ 0 →
      ∀ z : Fin n → ℂ, applyEntire D (fun w ↦ ψ w x) z = μ x * ψ z x) :
    ∀ {x : Fin n → ℂ}, x ∈ cfg.regularLocus →
      HasEntireApplication D (fun w ↦ ψ w x) ∧
        ∀ z : Fin n → ℂ, applyEntire D (fun w ↦ ψ w x) z = μ x * ψ z x := by
  intro x₀ hx₀
  refine ⟨hD_app x₀ hx₀, fun z ↦ ?_⟩
  obtain ⟨Q, P, hQ_ne, hP_clear⟩ := exists_commonDenom D
  have hcl := regularLocus_subset_closure_inter_ne_zero cfg hc_anal hc_ne hx₀
  have hsum_eq : ∀ z₀ : Fin n → ℂ,
      ∑ τ ∈ D.support, MvPolynomial.eval z₀ (P τ) * ψ (z₀ + τ) x₀ =
        MvPolynomial.eval z₀ Q * (μ x₀ * ψ z₀ x₀) := fun z₀ ↦ by
    let F : (Fin n → ℂ) → ℂ := fun x ↦
      (∑ τ ∈ D.support, MvPolynomial.eval z₀ (P τ) * ψ (z₀ + τ) x) -
        MvPolynomial.eval z₀ Q * (μ x * ψ z₀ x)
    have hF_cont : ContinuousAt F x₀ := by
      have hψ_cont : ∀ w : Fin n → ℂ, ContinuousAt (fun x ↦ ψ w x) x₀ := fun w ↦
        (analyticOnNhd_bakerAkhiezer_right hψ w x₀ hx₀).continuousAt
      refine ContinuousAt.sub ?_ (continuousAt_const.mul (hμ_cont.continuousAt.mul (hψ_cont z₀)))
      exact continuousAt_finset_sum' D.support fun τ _ ↦ continuousAt_const.mul (hψ_cont (z₀ + τ))
    have hF_van : ∀ y ∈ cfg.regularLocus ∩ {x : Fin n → ℂ | c x ≠ 0}, F y = 0 := by
      rintro y ⟨hy_reg, hy_c⟩
      dsimp only [F]
      have hext := ((isEntireExtension_iff _ _ _).mp
        (applyEntire_spec (hD_app y hy_reg))).2 Q P hQ_ne (fun τ _ ↦ hP_clear τ) z₀
      rw [← hext, hD_dense y hy_reg hy_c z₀, sub_self]
    have hF0 : F x₀ = 0 := by
      by_contra hne
      obtain ⟨y, hy_ne, hy_mem⟩ :=
        mem_closure_iff_nhds.mp hcl {y | F y ≠ 0} (hF_cont.eventually_ne hne)
      exact hy_ne (hF_van y hy_mem)
    exact sub_eq_zero.mp hF0
  have hdiff_cont : Continuous
      (fun z₀ : Fin n → ℂ ↦ applyEntire D (fun w ↦ ψ w x₀) z₀ - μ x₀ * ψ z₀ x₀) := by
    have h1 : Continuous (applyEntire D (fun w ↦ ψ w x₀)) :=
      continuous_iff_continuousAt.mpr fun w ↦
        (analyticOnNhd_applyEntire D _ w (mem_univ w)).continuousAt
    have hψ_fn : (fun z₀ ↦ ψ z₀ x₀) =
        fun z₀ ↦ MvPolynomial.eval z₀ (bakerAkhiezerPoly cfg ψ x₀) * Complex.exp (bilinPair z₀ x₀)
          :=
      funext (eval_bakerAkhiezerPoly_mul_exp hψ hx₀)
    have h2 : Continuous (fun z₀ ↦ ψ z₀ x₀) := by
      rw [hψ_fn]
      exact continuous_iff_continuousAt.mpr fun w ↦
        (analyticOnNhd_eval_mul_exp (bakerAkhiezerPoly cfg ψ x₀) x₀ w (mem_univ w)).continuousAt
    exact h1.sub (continuous_const.mul h2)
  have hmul0 := eq_zero_of_eval_mul_eq_zero hQ_ne hdiff_cont fun z₀ ↦ by
    have hext := ((isEntireExtension_iff _ _ _).mp
      (applyEntire_spec (hD_app x₀ hx₀))).2 Q P hQ_ne (fun τ _ ↦ hP_clear τ) z₀
    rw [mul_sub, hext, hsum_eq z₀, sub_self]
  exact sub_eq_zero.mp (by simpa only [Pi.zero_apply] using congrFun hmul0 z)

end SharedHelpers

/-! ### 3. First Chalykh Construction and Uniqueness ($\mathcal{D}_1$) -/

section FirstConstruction

/-- Chalykh normalization formula for the first dual construction of the $AG_2$ Baker–Akhiezer
function (`M = 12 * m + 3`):
$\psi_1(z, x) = c_1(x)^{-1} (\mathcal{D}_1 - \mu_1(x))^M [Q(z) e^{\langle z, x \rangle}]$. -/
noncomputable def ag2FirstBAFormula (ω : ℂ) (m : ℕ) (z x : Fin 2 → ℂ) : ℂ :=
  (chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x)⁻¹ *
    applyEntire
      ((ag2FirstDualOp ω m -
        algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
        (12 * m + 3))
      (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z

theorem ag2FirstBAFormula_def (ω : ℂ) (m : ℕ) :
    ag2FirstBAFormula ω m = fun z x ↦
      (chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x)⁻¹ *
        applyEntire
          ((ag2FirstDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
            (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z := by rfl

@[simp] theorem ag2FirstBAFormula_apply (ω : ℂ) (m : ℕ) (z x : Fin 2 → ℂ) :
    ag2FirstBAFormula ω m z x =
      (chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x)⁻¹ *
        applyEntire
          ((ag2FirstDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
            (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z := by rfl

/-- Wherever $c_1(x) \neq 0$, `z ↦ ag2FirstBAFormula ω m z x` satisfies `IsBakerAkhiezerAt`
for `ag2Config ω hω m hm` at `x`. -/
theorem ag2FirstBAFormula_isBakerAkhiezerAt {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hc : chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x ≠ 0) :
    IsBakerAkhiezerAt (ag2Config ω hω m hm) x (fun z ↦ ag2FirstBAFormula ω m z x) := by
  simpa only [ag2FirstBAFormula_apply] using
    chalykhFormula_isBakerAkhiezerAt hω hm hc (chalykh_M_step_firstDualOp hω hm x)

private lemma exists_ag2FirstBA_witness (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ ψ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ, IsBakerAkhiezer (ag2Config ω hω m hm) ψ ∧
      ∀ x ∈ (ag2Config ω hω m hm).regularLocus,
        chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x ≠ 0 →
        ∀ z : Fin 2 → ℂ, ψ z x = ag2FirstBAFormula ω m z x := by
  let cfg := ag2Config ω hω m hm
  let c₁ := chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω)
  let D₁ := cfg.regularLocus ∩ {x : Fin 2 → ℂ | c₁ x ≠ 0}
  obtain ⟨ψ, hψ, hagree⟩ := exists_isBakerAkhiezer_of_dense cfg Set.inter_subset_left
    (regularLocus_subset_closure_inter_ne_zero cfg (analyticOnNhd_chalykhC _ _ _ _)
      (exists_chalykhC_ne_zero_firstDualOp ω hω m))
    fun x hx ↦ ⟨fun z ↦ ag2FirstBAFormula ω m z x,
      ag2FirstBAFormula_isBakerAkhiezerAt hω hm hx.2⟩
  exact ⟨ψ, hψ, fun x hx hc z ↦
    hagree x ⟨hx, hc⟩ _ (ag2FirstBAFormula_isBakerAkhiezerAt hω hm hc) z⟩

/-- Canonical global modified Baker–Akhiezer function $\psi(z, x)$ for $AG_2$ extending
`ag2FirstBAFormula` from $\{x \in U_{\mathrm{reg}} \mid c_1(x) \neq 0\}$ to all of
`(ag2Config ω hω m hm).regularLocus`. -/
noncomputable def ag2FirstBA (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ :=
  Classical.choose (exists_ag2FirstBA_witness ω hω m hm)

/-- `ag2FirstBA ω hω m hm` is a modified Baker–Akhiezer function for `ag2Config ω hω m hm`. -/
theorem isBakerAkhiezer_ag2FirstBA (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    IsBakerAkhiezer (ag2Config ω hω m hm) (ag2FirstBA ω hω m hm) :=
  (Classical.choose_spec (exists_ag2FirstBA_witness ω hω m hm)).1

/-- Agreement of `ag2FirstBA` with the explicit Chalykh formula `ag2FirstBAFormula` on
`(ag2Config ω hω m hm).regularLocus` wherever $c_1(x) \neq 0$. -/
theorem ag2FirstBA_eq_formula {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus)
    (hc : chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x ≠ 0) (z : Fin 2 → ℂ) :
    ag2FirstBA ω hω m hm z x = ag2FirstBAFormula ω m z x :=
  (Classical.choose_spec (exists_ag2FirstBA_witness ω hω m hm)).2 x hx hc z

/-- **Theorem 5.3**: for every
`x ∈ (ag2Config ω hω m hm).regularLocus`, `ag2FirstDualOp ω m` acts on
`z ↦ ag2FirstBA ω hω m hm z x` as multiplication by
`chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x`. -/
theorem ag2FirstBA_eigenfunction {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) :
    HasEntireApplication (ag2FirstDualOp ω m) (fun z ↦ ag2FirstBA ω hω m hm z x) ∧
      ∀ z : Fin 2 → ℂ,
        applyEntire (ag2FirstDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) z =
          chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x * ag2FirstBA ω hω m hm z x := by
  let cfg := ag2Config ω hω m hm
  let ψ := ag2FirstBA ω hω m hm
  let hψ := isBakerAkhiezer_ag2FirstBA ω hω m hm
  let c₁ := chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω)
  let μ₁ := chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω)
  have hμ_cont : Continuous μ₁ := continuous_iff_continuousAt.mpr fun y ↦
    (analyticOnNhd_chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) y (mem_univ y)).continuousAt
  have h_app : ∀ y ∈ cfg.regularLocus,
      HasEntireApplication (ag2FirstDualOp ω m) (fun w ↦ ψ w y) := fun y hy ↦ by
    have hmem : (fun w ↦ ψ w y) ∈ ag2QuasiInvariantSubring ω m := by
      rw [ag2QuasiInvariantSubring_eq ω hω m hm, mem_quasiInvariantAnalyticSubring]
      have hfn : (fun w ↦ ψ w y) = fun w ↦
          MvPolynomial.eval w (bakerAkhiezerPoly cfg ψ y) * Complex.exp (bilinPair w y) :=
        funext (eval_bakerAkhiezerPoly_mul_exp hψ hy)
      exact ⟨by rw [hfn]; exact analyticOnNhd_eval_mul_exp _ y, (hψ y hy).2⟩
    exact hasEntireApplication_ag2FirstDualOp hω m hm hmem
  refine eigenfunction_on_regularLocus_of_dense cfg hψ hμ_cont (analyticOnNhd_chalykhC _ _ _ _)
    (exists_chalykhC_ne_zero_firstDualOp ω hω m) h_app (fun y hy hc z ↦ ?_) hx
  dsimp only [ψ, c₁, μ₁]
  have hfn : (fun w ↦ ag2FirstBA ω hω m hm w y) = fun w ↦
      (chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) y)⁻¹ *
        applyEntire
          ((ag2FirstDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) y)) ^
            (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w y)) w := by
    ext w
    rw [ag2FirstBA_eq_formula hω hm hy hc w, ag2FirstBAFormula_apply]
  obtain ⟨hM_app, _, hM_eig⟩ := chalykh_eigenfunction_firstDualOp hω hm hy
  rw [hfn, applyEntire_const_mul_arg _ hM_app]
  dsimp only [Pi.mul_apply]
  rw [hM_eig z, congrFun hfn z]
  ring

/-- **Theorem 2.6**: there exists a modified Baker–Akhiezer function for the configuration $AG_2$
(`ag2Config ω hω m hm`). -/
theorem exists_isBakerAkhiezer_ag2 (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ ψ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ, IsBakerAkhiezer (ag2Config ω hω m hm) ψ :=
  ⟨ag2FirstBA ω hω m hm, isBakerAkhiezer_ag2FirstBA ω hω m hm⟩

/-- **Proposition 1**: any two modified
Baker–Akhiezer functions for $AG_2$ agree identically on `(ag2Config ω hω m hm).regularLocus`. -/
theorem ag2_bakerAkhiezer_unique {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {ψ₁ ψ₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ}
    (h₁ : IsBakerAkhiezer (ag2Config ω hω m hm) ψ₁)
    (h₂ : IsBakerAkhiezer (ag2Config ω hω m hm) ψ₂)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) (z : Fin 2 → ℂ) :
    ψ₁ z x = ψ₂ z x :=
  h₁.eq_on_regularLocus h₂ hx z

end FirstConstruction

/-! ### 4. Second Chalykh Construction ($\mathcal{D}_2$), Bispectrality, and $[\mathcal{D}_1,
  \mathcal{D}_2] = 0$ -/

section SecondConstructionAndBispectrality

/-- Chalykh normalization formula for the second dual construction of the $AG_2$ Baker–Akhiezer
function (`M = 12 * m + 3`):
$\psi_2(z, x) = c_2(x)^{-1} (\mathcal{D}_2 - \mu_2(x))^M [Q(z) e^{\langle z, x \rangle}]$. -/
noncomputable def ag2SecondBAFormula (ω : ℂ) (m : ℕ) (z x : Fin 2 → ℂ) : ℂ :=
  (chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x)⁻¹ *
    applyEntire
      ((ag2SecondDualOp ω m -
        algebraMap ℂ (RationalShiftOp 2)
          (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^ (12 * m + 3))
      (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z

theorem ag2SecondBAFormula_def (ω : ℂ) (m : ℕ) :
    ag2SecondBAFormula ω m = fun z x ↦
      (chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x)⁻¹ *
        applyEntire
          ((ag2SecondDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2)
              (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^ (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z := by rfl

@[simp] theorem ag2SecondBAFormula_apply (ω : ℂ) (m : ℕ) (z x : Fin 2 → ℂ) :
    ag2SecondBAFormula ω m z x =
      (chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x)⁻¹ *
        applyEntire
          ((ag2SecondDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2)
              (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^ (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w x)) z := by rfl

/-- Wherever $c_2(x) \neq 0$, `z ↦ ag2SecondBAFormula ω m z x` satisfies `IsBakerAkhiezerAt`
for `ag2Config ω hω m hm` at `x`. -/
theorem ag2SecondBAFormula_isBakerAkhiezerAt {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hc : chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x ≠ 0) :
    IsBakerAkhiezerAt (ag2Config ω hω m hm) x (fun z ↦ ag2SecondBAFormula ω m z x) := by
  simpa only [ag2SecondBAFormula_apply] using
    chalykhFormula_isBakerAkhiezerAt hω hm hc (chalykh_M_step_secondDualOp hω hm x)

/-- Agreement of the canonical $AG_2$ Baker–Akhiezer function `ag2FirstBA` with the second
Chalykh formula `ag2SecondBAFormula` on `(ag2Config ω hω m hm).regularLocus` wherever
$c_2(x) \neq 0$. -/
theorem ag2FirstBA_eq_ag2SecondBAFormula {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus)
    (hc : chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x ≠ 0) (z : Fin 2 → ℂ) :
    ag2FirstBA ω hω m hm z x = ag2SecondBAFormula ω m z x :=
  congrFun (((isBakerAkhiezer_ag2FirstBA ω hω m hm x hx)).eq
    (ag2SecondBAFormula_isBakerAkhiezerAt hω hm hc) hx) z

/-- **Theorem 6.3**: for every
`x ∈ (ag2Config ω hω m hm).regularLocus`, `ag2SecondDualOp ω m` acts on
`z ↦ ag2FirstBA ω hω m hm z x` as multiplication by
`chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x`. -/
theorem ag2SecondBA_eigenfunction {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) :
    HasEntireApplication (ag2SecondDualOp ω m) (fun z ↦ ag2FirstBA ω hω m hm z x) ∧
      ∀ z : Fin 2 → ℂ,
        applyEntire (ag2SecondDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) z =
          chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x * ag2FirstBA ω hω m hm z x := by
  let cfg := ag2Config ω hω m hm
  let ψ := ag2FirstBA ω hω m hm
  let hψ := isBakerAkhiezer_ag2FirstBA ω hω m hm
  let c₂ := chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m)
  let μ₂ := chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m)
  have hμ_cont : Continuous μ₂ := continuous_iff_continuousAt.mpr fun y ↦
    (analyticOnNhd_chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) y (mem_univ y)).continuousAt
  have h_app : ∀ y ∈ cfg.regularLocus,
      HasEntireApplication (ag2SecondDualOp ω m) (fun w ↦ ψ w y) := fun y hy ↦ by
    have hmem : (fun w ↦ ψ w y) ∈ ag2QuasiInvariantSubring ω m := by
      rw [ag2QuasiInvariantSubring_eq ω hω m hm, mem_quasiInvariantAnalyticSubring]
      have hfn : (fun w ↦ ψ w y) = fun w ↦
          MvPolynomial.eval w (bakerAkhiezerPoly cfg ψ y) * Complex.exp (bilinPair w y) :=
        funext (eval_bakerAkhiezerPoly_mul_exp hψ hy)
      exact ⟨by rw [hfn]; exact analyticOnNhd_eval_mul_exp _ y, (hψ y hy).2⟩
    exact hasEntireApplication_ag2SecondDualOp hω m hm hmem
  refine eigenfunction_on_regularLocus_of_dense cfg hψ hμ_cont (analyticOnNhd_chalykhC _ _ _ _)
    (exists_chalykhC_ne_zero_secondDualOp ω hω hm) h_app (fun y hy hc z ↦ ?_) hx
  dsimp only [ψ, c₂, μ₂]
  have hfn : (fun w ↦ ag2FirstBA ω hω m hm w y) = fun w ↦
      (chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) y)⁻¹ *
        applyEntire
          ((ag2SecondDualOp ω m -
            algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) y)) ^
            (12 * m + 3))
          (fun w ↦ MvPolynomial.eval w (ag2SeedPoly ω m) * Complex.exp (bilinPair w y)) w := by
    ext w
    rw [ag2FirstBA_eq_ag2SecondBAFormula hω hm hy hc w, ag2SecondBAFormula_apply]
  obtain ⟨hM_app, _, hM_eig⟩ := chalykh_eigenfunction_secondDualOp hω hm hy
  rw [hfn, applyEntire_const_mul_arg _ hM_app]
  dsimp only [Pi.mul_apply]
  rw [hM_eig z, congrFun hfn z]
  ring

/-- **Full Bispectrality of the $AG_2$ Calogero–Moser–Sutherland System**:
the canonical Baker–Akhiezer function `ag2FirstBA ω hω m hm` simultaneously diagonalizes the
commutative ring of differential operators `bakerAkhiezerDiffOp` (including the generalised CMS
Hamiltonian $H = -\Delta + \sum_{\gamma \in AG_{2,+}} g_\gamma \sinh^{-2}\langle \gamma, x
\rangle$ via $H = -L_{\mathbf{z}^2}$) in the coordinate variables $x$, and both dual rational
difference operators $\mathcal{D}_1$ and $\mathcal{D}_2$ in the spectral variables $z$, across
all of `(ag2Config ω hω m hm).regularLocus`. -/
theorem ag2_bispectrality (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (∀ p : quasiInvariantPolySubring (ag2Config ω hω m hm),
      ∀ z : Fin 2 → ℂ, ∀ x ∈ (ag2Config ω hω m hm).regularLocus,
        (bakerAkhiezerDiffOp (ag2Config ω hω m hm) (isBakerAkhiezer_ag2FirstBA ω hω m hm) p).apply
          (fun y ↦ ag2FirstBA ω hω m hm z y) x =
          MvPolynomial.eval z p.1 * ag2FirstBA ω hω m hm z x) ∧
    (∀ z : Fin 2 → ℂ, ∀ x ∈ (ag2Config ω hω m hm).regularLocus,
      (cmsOperator (ag2Config ω hω m hm)).apply (fun y ↦ ag2FirstBA ω hω m hm z y) x =
        -MvPolynomial.eval z (MvPolynomial.normSq (Fin 2) ℂ) * ag2FirstBA ω hω m hm z x) ∧
    (∀ x ∈ (ag2Config ω hω m hm).regularLocus,
      HasEntireApplication (ag2FirstDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) ∧
      ∀ z : Fin 2 → ℂ,
        applyEntire (ag2FirstDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) z =
          chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x * ag2FirstBA ω hω m hm z x) ∧
    (∀ x ∈ (ag2Config ω hω m hm).regularLocus,
      HasEntireApplication (ag2SecondDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) ∧
      ∀ z : Fin 2 → ℂ,
        applyEntire (ag2SecondDualOp ω m) (fun w ↦ ag2FirstBA ω hω m hm w x) z =
          chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x * ag2FirstBA ω hω m hm z x) :=
  ⟨fun p z _ hx ↦
    bakerAkhiezerDiffOp_apply_bakerAkhiezer (ag2Config ω hω m hm)
      (isBakerAkhiezer_ag2FirstBA ω hω m hm) p z hx,
   fun z _ hx ↦
    cmsOperator_apply_bakerAkhiezer (ag2Config ω hω m hm)
      (isBakerAkhiezer_ag2FirstBA ω hω m hm) z hx,
   fun _ hx ↦ ag2FirstBA_eigenfunction hω hm hx,
   fun _ hx ↦ ag2SecondBA_eigenfunction hω hm hx⟩

/-- **Remark 6.1**: the two dual difference operators $\mathcal{D}_1$ and $\mathcal{D}_2$
commute (`[D₁, D₂] = 0`) in `RationalShiftOp 2` for every `ω ≠ 0` and `m ≥ 1`. -/
theorem commute_ag2FirstDualOp_ag2SecondDualOp (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    Commute (ag2FirstDualOp ω m) (ag2SecondDualOp ω m) := by
  let cfg := ag2Config ω hω m hm
  let ψ := ag2FirstBA ω hω m hm
  let hψ := isBakerAkhiezer_ag2FirstBA ω hω m hm
  let D₁ := ag2FirstDualOp ω m
  let D₂ := ag2SecondDualOp ω m
  have hlin₁ : HasLinearFactorDenominators D₁ := hasLinearFactorDenominators_ag2FirstDualOp hω m hm
  have hlin₂ : HasLinearFactorDenominators D₂ :=
    hasLinearFactorDenominators_ag2SecondDualOp hω m hm
  have h_act : ∀ x ∈ cfg.regularLocus,
      HasEntireApplication (D₁ * D₂) (fun z ↦ ψ z x) ∧
      HasEntireApplication (D₂ * D₁) (fun z ↦ ψ z x) ∧
      applyEntire (D₁ * D₂) (fun z ↦ ψ z x) = applyEntire (D₂ * D₁) (fun z ↦ ψ z x) := by
    intro x hx
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ ψ z x
    have hf_anal : AnalyticOnNhd ℂ f Set.univ := by
      have hfn : f = fun z ↦
          MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x) :=
        funext (eval_bakerAkhiezerPoly_mul_exp hψ hx)
      rw [hfn]
      exact analyticOnNhd_eval_mul_exp _ x
    have hf_mem : f ∈ ag2QuasiInvariantSubring ω m := by
      rw [ag2QuasiInvariantSubring_eq ω hω m hm, mem_quasiInvariantAnalyticSubring]
      exact ⟨hf_anal, (hψ x hx).2⟩
    have hconst_mem : ∀ c : ℂ, (fun _ : Fin 2 → ℂ ↦ c) ∈ ag2QuasiInvariantSubring ω m :=
      fun c ↦ mem_ag2QuasiInvariantSubring.mpr
        ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    obtain ⟨h₁_app, h₁_eig⟩ := ag2FirstBA_eigenfunction hω hm hx
    obtain ⟨h₂_app, h₂_eig⟩ := ag2SecondBA_eigenfunction hω hm hx
    let μ₁ := chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x
    let μ₂ := chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x
    have h₁_eq : applyEntire D₁ f = fun z ↦ μ₁ * f z := funext h₁_eig
    have h₂_eq : applyEntire D₂ f = fun z ↦ μ₂ * f z := funext h₂_eig
    have h₁₂_app : HasEntireApplication D₁ (applyEntire D₂ f) := by
      rw [h₂_eq]
      exact hasEntireApplication_ag2FirstDualOp hω m hm
        (mul_mem (hconst_mem μ₂) hf_mem)
    have h₂₁_app : HasEntireApplication D₂ (applyEntire D₁ f) := by
      rw [h₁_eq]
      exact hasEntireApplication_ag2SecondDualOp hω m hm
        (mul_mem (hconst_mem μ₁) hf_mem)
    refine ⟨HasEntireApplication.mul hf_anal h₂_app h₁₂_app,
      HasEntireApplication.mul hf_anal h₁_app h₂₁_app, ?_⟩
    rw [applyEntire_mul hf_anal h₂_app h₁₂_app, applyEntire_mul hf_anal h₁_app h₂₁_app]
    have hlhs : applyEntire D₁ (applyEntire D₂ f) = fun z ↦ μ₂ * (μ₁ * f z) := by
      rw [h₂_eq, applyEntire_const_mul_arg μ₂ h₁_app, h₁_eq]
    have hrhs : applyEntire D₂ (applyEntire D₁ f) = fun z ↦ μ₁ * (μ₂ * f z) := by
      rw [h₁_eq, applyEntire_const_mul_arg μ₁ h₂_app, h₂_eq]
    rw [hlhs, hrhs]
    ext z; ring
  exact ext_of_applyEntire_bakerAkhiezer_eq cfg hψ (hlin₁.mul hlin₂) (hlin₂.mul hlin₁)
    (fun x hx ↦ (h_act x hx).1) (fun x hx ↦ (h_act x hx).2.1) (fun x hx ↦ (h_act x hx).2.2)

end SecondConstructionAndBispectrality

/-! ### 5. Unconditional Non-Vacuity Witness ($\omega = 1$, $m = 1$) -/

section NonVacuity

private lemma sinh_ofReal_ne_zero {r : ℝ} (hr : r ≠ 0) : Complex.sinh (r : ℂ) ≠ 0 := by
  intro h
  have h2 := Complex.two_sinh (r : ℂ)
  rw [h, mul_zero] at h2
  have hexp : Complex.exp (r : ℂ) = Complex.exp ((-r : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]; exact sub_eq_zero.mp h2.symm
  have hreal : Real.exp r = Real.exp (-r) :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_exp] using hexp)
  exact hr (by linarith [Real.exp_strictMono.injective hreal])

private lemma bilinPair_ag2PosRoots_ones_ofReal :
    ∀ γ ∈ ag2PosRoots 1, ∃ r : ℝ, r ≠ 0 ∧ bilinPair γ ![1, 1] = (r : ℂ) := by
  have hsqrt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3 : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbil : ∀ i : Fin 3,
      (∃ r : ℝ, r ≠ 0 ∧ bilinPair (ag2Alpha 1 i) ![1, 1] = (r : ℂ)) ∧
      (∃ r : ℝ, r ≠ 0 ∧ bilinPair (ag2Beta 1 i) ![1, 1] = (r : ℂ)) := by
    intro i
    fin_cases i
    · refine ⟨⟨Real.sqrt 3, by linarith, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
      · rw [bilinPair_def, Fin.sum_univ_two]; simp [sqrt3C_def]
      · rw [bilinPair_def, Fin.sum_univ_two]; simp
    · refine ⟨⟨-3 / 2 + Real.sqrt 3 / 2, by linarith, ?_⟩,
        ⟨1 / 2 + Real.sqrt 3 / 2, by linarith, ?_⟩⟩
      · rw [bilinPair_def, Fin.sum_univ_two]; simp [sqrt3C_def]; ring
      · rw [bilinPair_def, Fin.sum_univ_two]; simp [sqrt3C_def]
    · refine ⟨⟨3 / 2 + Real.sqrt 3 / 2, by linarith, ?_⟩,
        ⟨-1 / 2 + Real.sqrt 3 / 2, by linarith, ?_⟩⟩
      · rw [bilinPair_def, Fin.sum_univ_two]; simp [sqrt3C_def]
      · rw [bilinPair_def, Fin.sum_univ_two]; simp [sqrt3C_def]; ring
  intro γ hγ
  simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
    mem_a2PosRoots] at hγ
  rcases hγ with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact (hbil i).1
  · exact (hbil i).2
  · obtain ⟨r, hr, hreq⟩ := (hbil i).2
    refine ⟨2 * r, mul_ne_zero two_ne_zero hr, ?_⟩
    rw [bilinPair_smul_left, hreq]
    push_cast; ring

/-- Explicit regular point witness `![1, 1] ∈ (ag2Config 1 one_ne_zero 1 le_rfl).regularLocus`. -/
theorem vecOnes_mem_ag2_regularLocus :
    (![1, 1] : Fin 2 → ℂ) ∈ (ag2Config 1 one_ne_zero 1 le_rfl).regularLocus := by
  rw [RootConfig.mem_regularLocus, ag2Config_posRoots]
  intro γ hγ
  obtain ⟨r, hr, hreq⟩ := bilinPair_ag2PosRoots_ones_ofReal γ hγ
  rw [hreq]
  exact sinh_ofReal_ne_zero hr

/-- Unconditional non-vacuity witness at `ω = 1`, `m = 1`, and regular parameter `x = ![1, 1]`:
verifies membership in `regularLocus`, non-triviality of `ag2FirstBA`, non-vanishing of both
operators and Chalykh denominators on `regularLocus`, and exact bispectrality + commutativity. -/
theorem ag2_nonvacuity :
    (![1, 1] : Fin 2 → ℂ) ∈ (ag2Config 1 one_ne_zero 1 le_rfl).regularLocus ∧
    (∃ z : Fin 2 → ℂ, ag2FirstBA 1 one_ne_zero 1 le_rfl z ![1, 1] ≠ 0) ∧
    (∃ x₁ ∈ (ag2Config 1 one_ne_zero 1 le_rfl).regularLocus,
      chalykhC 1 1 (twoG2Shifts 1) (ag2FirstKappa 1) x₁ ≠ 0) ∧
    (∃ x₂ ∈ (ag2Config 1 one_ne_zero 1 le_rfl).regularLocus,
      chalykhC 1 1 (twoAG2Shifts 1) (ag2SecondLambda 1 1) x₂ ≠ 0) ∧
    ag2FirstDualOp 1 1 ≠ 0 ∧
    ag2SecondDualOp 1 1 ≠ 0 ∧
    Commute (ag2FirstDualOp 1 1) (ag2SecondDualOp 1 1) := by
  let cfg := ag2Config 1 one_ne_zero 1 le_rfl
  let ψ := ag2FirstBA 1 one_ne_zero 1 le_rfl
  let hψ := isBakerAkhiezer_ag2FirstBA 1 one_ne_zero 1 le_rfl
  have hx11 : (![1, 1] : Fin 2 → ℂ) ∈ cfg.regularLocus := vecOnes_mem_ag2_regularLocus
  have hψ_ne : ∃ z : Fin 2 → ℂ, ψ z ![1, 1] ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : bakerAkhiezerPoly cfg ψ ![1, 1] = 0 := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [map_zero]
      have hz : ψ z ![1, 1] = 0 := hall z
      dsimp only [ψ] at hz
      rw [eval_bakerAkhiezerPoly_mul_exp hψ hx11 z] at hz
      exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
    have hcomp := bakerAkhiezerPoly_homogeneousComponent hψ hx11
    rw [hP0, map_zero] at hcomp
    exact cfg.topHomogeneous_ne_zero hcomp.symm
  have hx₁ : ∃ x₁ ∈ cfg.regularLocus,
      chalykhC 1 1 (twoG2Shifts 1) (ag2FirstKappa 1) x₁ ≠ 0 := by
    have hcl := regularLocus_subset_closure_inter_ne_zero cfg (analyticOnNhd_chalykhC _ _ _ _)
      (exists_chalykhC_ne_zero_firstDualOp 1 one_ne_zero 1) hx11
    have hne : (cfg.regularLocus ∩
        {x | chalykhC 1 1 (twoG2Shifts 1) (ag2FirstKappa 1) x ≠ 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, closure_empty] at hcl
      exact hcl
    exact ⟨hne.some, hne.some_mem.1, hne.some_mem.2⟩
  have hx₂ : ∃ x₂ ∈ cfg.regularLocus,
      chalykhC 1 1 (twoAG2Shifts 1) (ag2SecondLambda 1 1) x₂ ≠ 0 := by
    have hcl := regularLocus_subset_closure_inter_ne_zero cfg (analyticOnNhd_chalykhC _ _ _ _)
      (exists_chalykhC_ne_zero_secondDualOp 1 one_ne_zero le_rfl) hx11
    have hne : (cfg.regularLocus ∩
        {x | chalykhC 1 1 (twoAG2Shifts 1) (ag2SecondLambda 1 1) x ≠ 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, closure_empty] at hcl
      exact hcl
    exact ⟨hne.some, hne.some_mem.1, hne.some_mem.2⟩
  have hD₁_ne : ag2FirstDualOp 1 1 ≠ 0 := by
    intro h0
    have hS0 : (0 : Fin 2 → ℂ) ∉ twoG2Shifts 1 := by
      intro hmem0
      obtain ⟨u, hu, hu0⟩ := mem_twoG2Shifts.mp hmem0
      have hu_eq : u = 0 := (smul_eq_zero.mp hu0).resolve_left two_ne_zero
      subst hu_eq
      rcases mem_g2Roots.mp hu with hL | hS
      · rcases mem_g2LongRoots.mp hL with ⟨i, hi | hi⟩
        · exact absurd (by rw [← hi, bilinPair_zero_left])
            (bilinPair_ag2Alpha_self_ne_zero one_ne_zero i)
        · rw [eq_comm, neg_eq_zero] at hi
          exact absurd (by rw [hi, bilinPair_zero_left])
            (bilinPair_ag2Alpha_self_ne_zero one_ne_zero i)
      · rcases mem_g2ShortRoots.mp hS with ⟨i, hi | hi⟩
        · exact absurd (by rw [← hi, bilinPair_zero_left])
            (bilinPair_ag2Beta_self_ne_zero one_ne_zero i)
        · rw [eq_comm, neg_eq_zero] at hi
          exact absurd (by rw [hi, bilinPair_zero_left])
            (bilinPair_ag2Beta_self_ne_zero one_ne_zero i)
    have hτ : (2 : ℂ) • ag2Beta 1 0 ∈ twoG2Shifts 1 :=
      mem_twoG2Shifts.mpr ⟨ag2Beta 1 0, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨0,
        Or.inl rfl⟩)), rfl⟩
    have hc := congrArg (fun D : RationalShiftOp 2 ↦ D.coeff ((2 : ℂ) • ag2Beta 1 0)) h0
    rw [ag2FirstDualOp_def, coeff_diffOp_of_mem hS0 _ hτ, RationalShiftOp.coeff_zero] at hc
    have hdeg := ratFuncDeg_ag2FirstCoeff one_ne_zero 1 hτ
    rw [hc, ratFuncDeg_zero] at hdeg
    exact absurd hdeg (by decide)
  have hD₂_ne : ag2SecondDualOp 1 1 ≠ 0 := by
    intro h0
    have hS0 : (0 : Fin 2 → ℂ) ∉ twoAG2Shifts 1 :=
      (isWeylInvariantShifts_twoAG2Shifts one_ne_zero 1 le_rfl).1
    have hτ : (2 : ℂ) • ag2Beta 1 0 ∈ twoAG2Shifts 1 := two_smul_ag2Beta_mem_twoAG2Shifts 1 0
    have hc := congrArg (fun D : RationalShiftOp 2 ↦ D.coeff ((2 : ℂ) • ag2Beta 1 0)) h0
    rw [ag2SecondDualOp_def, coeff_diffOp_of_mem hS0 _ hτ, RationalShiftOp.coeff_zero] at hc
    have hdeg := ratFuncDeg_ag2SecondCoeff one_ne_zero le_rfl hτ
    rw [hc, ratFuncDeg_zero] at hdeg
    exact absurd hdeg (by decide)
  exact ⟨hx11, hψ_ne, hx₁, hx₂, hD₁_ne, hD₂_ne,
    commute_ag2FirstDualOp_ag2SecondDualOp 1 one_ne_zero 1 le_rfl⟩

end NonVacuity

end Papers.arxiv_2204_03677
