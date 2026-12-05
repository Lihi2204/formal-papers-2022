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

public import Papers.arxiv_2204_03677.PDOActionPoly
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Ring of Commuting Differential Operators for Modified Baker–Akhiezer Functions

This module establishes, under standard Lean axioms, faithfulness of holomorphic partial
differential operators on `cfg.regularLocus` acting on any modified multi-dimensional
Baker–Akhiezer function $\psi(z, x)$, together with existence, uniqueness, leading constant-symbol
asymptotics, injectivity, and pairwise commutativity of the ring homomorphism
$\mathcal{R} \hookrightarrow \mathrm{PDO}(\text{regularLocus})$ sending each quasi-invariant
polynomial $p \in \mathcal{R}$ to its intertwining differential operator $L_p$ satisfying
$L_p \psi(z, x) = p(z) \psi(z, x)$.

## Main declarations

* `isQuasiInvariant_apply_bakerAkhiezer`: preservation of the quasi-invariance axioms in $z$ under
  application of any `L : HolomorphicPDO n cfg.regularLocus` in $x$.
* `eq_zero_of_apply_bakerAkhiezer_eq_zero`: injectivity of `HolomorphicPDO n cfg.regularLocus`
  acting on a modified Baker–Akhiezer function $\psi(z, x)$.
* `existsUnique_bakerAkhiezerDiffOp`, `bakerAkhiezerDiffOpFun`, `bakerAkhiezerDiffOp`,
  `bakerAkhiezerDiffOp_apply_bakerAkhiezer`, `bakerAkhiezerDiffOp_eq_of_apply`: canonical ring
  homomorphism $p \mapsto L_p$ from `quasiInvariantPolySubring cfg` into
  `HolomorphicPDO n cfg.regularLocus` characterized by $L_p \psi(z, \cdot) = p(z) \psi(z, \cdot)$.
* `order_bakerAkhiezerDiffOp_sub_constCoeffPDO_lt`, `coeff_bakerAkhiezerDiffOp_eq_of_le`,
  `commute_bakerAkhiezerDiffOp`, `bakerAkhiezerDiffOp_injective`: leading symbol order bound
  $\mathrm{ord}(L_p - p(\partial_x)) < \deg p$, pairwise commutativity $[L_p, L_q] = 0$, and
  injectivity of $p \mapsto L_p$.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  (lines 372–378):
  `eq_zero_of_apply_bakerAkhiezer_eq_zero`, `existsUnique_bakerAkhiezerDiffOp`,
  `bakerAkhiezerDiffOpFun`, `bakerAkhiezerDiffOp`, `bakerAkhiezerDiffOp_apply_bakerAkhiezer`,
  `order_bakerAkhiezerDiffOp_sub_constCoeffPDO_lt`, `coeff_bakerAkhiezerDiffOp_eq_of_le`,
  `commute_bakerAkhiezerDiffOp`, `bakerAkhiezerDiffOp_injective`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Quasi-Invariance Preservation and Faithfulness on Baker–Akhiezer Functions -/

private lemma analyticOnNhd_congr_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} (hU : IsOpen U)
    {f g : E → F} (hf : AnalyticOnNhd ℂ f U) (hfg : EqOn f g U) :
    AnalyticOnNhd ℂ g U := fun x hx ↦
  (hf x hx).congr (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ hfg hy)

private lemma analyticOnNhd_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) {U : Set E}
    {f : ι → E → F} (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U) :
    AnalyticOnNhd ℂ (fun x ↦ ∑ a ∈ s, f a x) U := fun x hx ↦
  Finset.analyticAt_fun_sum s fun a ha ↦ hf a ha x hx

private lemma coeff_sum_pdo {n : ℕ} {U : Set (Fin n → ℂ)} {ι : Type*} (s : Finset ι)
    (L : ι → HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    (∑ a ∈ s, L a).coeff α = ∑ a ∈ s, (L a).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma homogeneousComponent_mul_of_totalDegree_le {n : ℕ}
    {q₁ q₂ : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hq₁ : q₁.totalDegree ≤ d₁) (hq₂ : q₂.totalDegree ≤ d₂) :
    (q₁ * q₂).homogeneousComponent (d₁ + d₂) =
      q₁.homogeneousComponent d₁ * q₂.homogeneousComponent d₂ := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : q₁.coeff ab.1 = 0
    · simp [h1]
    · by_cases h2 : q₂.coeff ab.2 = 0
      · simp [h2]
      · have hle1 : ab.1.degree ≤ d₁ := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)).trans hq₁
        have hle2 : ab.2.degree ≤ d₂ := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h2)).trans hq₂
        have heq1 : ab.1.degree = d₁ := by omega
        have heq2 : ab.2.degree = d₂ := by omega
        simp [heq1, heq2]
  · symm
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · omega
    all_goals simp

/-- Applying any holomorphic differential operator `L : HolomorphicPDO n cfg.regularLocus` in `x`
to a modified Baker–Akhiezer function `ψ(z, x)` preserves the quasi-invariance axioms in `z`. -/
theorem isQuasiInvariant_apply_bakerAkhiezer {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (L : HolomorphicPDO n cfg.regularLocus) (x : Fin n → ℂ) :
    IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ L.apply (fun y ↦ ψ z y) x) := by
  intro α hα s hs z hz
  have heq : EqOn (fun y ↦ ψ (z + (s : ℂ) • α) y) (fun y ↦ ψ (z - (s : ℂ) • α) y)
      cfg.regularLocus := fun y hy ↦
    ((isBakerAkhiezer_iff cfg ψ).mp hψ y hy).2 α hα s hs z hz
  exact congrFun (L.apply_congr_of_isOpen cfg.isOpen_regularLocus heq) x

/-- **Injectivity on Baker–Akhiezer functions**: if `L : HolomorphicPDO n cfg.regularLocus`
annihilates `ψ(z, ·)` on `cfg.regularLocus` for all `z : Fin n → ℂ`, then `L = 0`. -/
theorem eq_zero_of_apply_bakerAkhiezer_eq_zero {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {L : HolomorphicPDO n cfg.regularLocus}
    (hL : ∀ z : Fin n → ℂ, ∀ x ∈ cfg.regularLocus, L.apply (fun y ↦ ψ z y) x = 0) :
    L = 0 := by
  by_contra hne
  have hord_ne_bot : L.order ≠ ⊥ := by
    intro hbot; apply hne
    have h0 := (L.order_lt_coe_iff 0).mp (by rw [hbot]; exact WithBot.bot_lt_coe 0)
    exact HolomorphicPDO.ext_coeff fun α x _ ↦ by
      rw [h0 α (Nat.zero_le _), Pi.zero_apply, HolomorphicPDO.coeff_zero, Pi.zero_apply]
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hord_ne_bot
  have hord_le : L.order ≤ (k : WithBot ℕ) := le_of_eq hk.symm
  have hnot_lt : ¬ L.order < (k : WithBot ℕ) := by rw [← hk]; exact lt_irrefl _
  rw [L.order_lt_coe_iff] at hnot_lt
  push Not at hnot_lt
  obtain ⟨α₀, hα₀_ge, hα₀_ne⟩ := hnot_lt
  have hα₀_le : α₀.degree ≤ k := by
    by_contra hgt; push Not at hgt
    exact hα₀_ne ((L.order_le_coe_iff k).mp hord_le α₀ hgt)
  have hα₀_deg : α₀.degree = k := le_antisymm hα₀_le hα₀_ge
  have hx₀_ex : ∃ x₀ ∈ cfg.regularLocus, L.coeff α₀ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hα₀_ne; ext x
    by_cases hx : x ∈ cfg.regularLocus
    · exact hall x hx
    · exact L.zero_outside cfg.isOpen_regularLocus α₀ hx
  obtain ⟨x₀, hx₀, hcx₀⟩ := hx₀_ex
  let P := bakerAkhiezerPoly cfg ψ
  have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
  have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
    fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
  have hact_zero : pdoActionPoly cfg.degSum L P x₀ = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    have h0 := hL z x₀ hx₀
    have heq : EqOn (fun y ↦ ψ z y)
        (fun y ↦ MvPolynomial.eval z (P y) * Complex.exp (bilinPair z y)) cfg.regularLocus :=
      fun _ hy ↦ eval_bakerAkhiezerPoly_mul_exp hψ hy z
    rw [congrFun (L.apply_congr_of_isOpen cfg.isOpen_regularLocus heq) x₀,
      pdoActionPoly_apply_exp cfg.isOpen_regularLocus L hP_anal hP_deg z hx₀] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
  obtain ⟨_, _, htop_eq⟩ :=
    pdoActionPoly_analytic_and_deg cfg.isOpen_regularLocus hord_le hP_anal hP_deg
  have htop_zero := htop_eq x₀ hx₀
  rw [hact_zero, map_zero, bakerAkhiezerPoly_homogeneousComponent hψ hx₀] at htop_zero
  have hsym_zero : (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k,
      MvPolynomial.C (L.coeff α x₀) * MvPolynomial.monomial α 1) = 0 :=
    (mul_eq_zero.mp htop_zero.symm).resolve_right cfg.topHomogeneous_ne_zero
  have hcoeff0 : (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k,
      MvPolynomial.C (L.coeff α x₀) * MvPolynomial.monomial α 1).coeff α₀ = 0 := by
    rw [hsym_zero]; rfl
  simp only [MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
    mul_one] at hcoeff0
  have hmemA : α₀ ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag k := by
    simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, ← Finsupp.degree_eq_sum]
    exact hα₀_deg
  rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hne])
    (fun hnot ↦ (hnot hmemA).elim)] at hcoeff0
  simp only [↓reduceIte] at hcoeff0
  exact hcx₀ hcoeff0

/-! ### 2. Ring of Commuting Differential Operators for Baker–Akhiezer Functions -/

section BakerAkhiezerDiffOpRing

private def homogIdx (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n)).finsuppAntidiag d

private lemma mem_homogIdx_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ homogIdx n d ↔ α.degree = d := by
  simp [homogIdx, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private noncomputable def homogPolyOfVec {n d : ℕ} (v : ↥(homogIdx n d) → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ α : ↥(homogIdx n d), MvPolynomial.C (v α) * MvPolynomial.monomial α.1 1

private lemma isHomogeneous_homogPolyOfVec {n d : ℕ} (v : ↥(homogIdx n d) → ℂ) :
    (homogPolyOfVec v).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun α _ ↦ ?_
  rw [MvPolynomial.C_mul_monomial, mul_one]
  exact MvPolynomial.isHomogeneous_monomial (v α) (mem_homogIdx_iff.mp α.2)

private lemma coeff_homogPolyOfVec {n d : ℕ} (v : ↥(homogIdx n d) → ℂ) (μ : Fin n →₀ ℕ) :
    (homogPolyOfVec v).coeff μ = if h : μ ∈ homogIdx n d then v ⟨μ, h⟩ else 0 := by
  classical
  simp only [homogPolyOfVec, MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial,
    MvPolynomial.coeff_monomial, mul_one]
  by_cases h : μ ∈ homogIdx n d
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨μ, h⟩ : ↥(homogIdx n d))]
    · simp
    · intro α _ hne
      have hne' : α.1 ≠ μ := fun heq ↦ hne (Subtype.ext heq)
      simp [hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : α.1 ≠ μ := fun heq ↦ h (heq ▸ α.2)
    simp [hne]

private lemma homogPolyOfVec_eq_self {n d : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : q.IsHomogeneous d) :
    homogPolyOfVec (fun α : ↥(homogIdx n d) ↦ q.coeff α.1) = q := by
  ext μ; rw [coeff_homogPolyOfVec]
  split_ifs with hμ
  · rfl
  · exact (hq.coeff_eq_zero (by rw [Finsupp.degree_apply]; exact mt mem_homogIdx_iff.mpr hμ)).symm

private noncomputable def mulTopCLM {n : ℕ} (cfg : RootConfig n) (k : ℕ) :
    (↥(homogIdx n k) → ℂ) →L[ℂ] (↥(homogIdx n (cfg.degSum + k)) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v β ↦ (homogPolyOfVec v * cfg.topHomogeneous).coeff β.1
      map_add' := fun u v ↦ by
        ext β
        have hadd : homogPolyOfVec (u + v) = homogPolyOfVec u + homogPolyOfVec v := by
          ext μ; simp only [coeff_homogPolyOfVec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            Pi.add_apply]; split_ifs <;> simp
        rw [hadd, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
      map_smul' := fun c v ↦ by
        ext β
        have hsmul : homogPolyOfVec (c • v) = MvPolynomial.C c * homogPolyOfVec v := by
          ext μ; simp only [coeff_homogPolyOfVec, MvPolynomial.coeff_C_mul, Pi.smul_apply,
            smul_eq_mul]; split_ifs <;> simp
        rw [hsmul, mul_assoc, MvPolynomial.coeff_C_mul]; rfl }

private lemma injective_mulTopCLM {n : ℕ} (cfg : RootConfig n) (k : ℕ) :
    Function.Injective (mulTopCLM cfg k) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hprod_hom : (homogPolyOfVec v * cfg.topHomogeneous).IsHomogeneous (cfg.degSum + k) := by
    rw [add_comm]
    exact (isHomogeneous_homogPolyOfVec v).mul cfg.isHomogeneous_topHomogeneous
  have hprod_zero : homogPolyOfVec v * cfg.topHomogeneous = 0 := by
    ext μ
    by_cases hμ : μ ∈ homogIdx n (cfg.degSum + k)
    · exact congrFun hv ⟨μ, hμ⟩
    · exact hprod_hom.coeff_eq_zero
        (by rw [Finsupp.degree_apply]; exact mt mem_homogIdx_iff.mpr hμ)
  have hq_zero : homogPolyOfVec v = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_right cfg.topHomogeneous_ne_zero
  ext ⟨α, hα⟩
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff α) hq_zero
  simpa [coeff_homogPolyOfVec, hα] using hc

private noncomputable def divTopCLM {n : ℕ} (cfg : RootConfig n) (k : ℕ) :
    (↥(homogIdx n (cfg.degSum + k)) → ℂ) →L[ℂ] (↥(homogIdx n k) → ℂ) :=
  (Classical.choose ((mulTopCLM cfg k).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective (injective_mulTopCLM cfg k)))).toContinuousLinearMap

private lemma divTopCLM_mulTopCLM {n : ℕ} (cfg : RootConfig n) (k : ℕ)
    (v : ↥(homogIdx n k) → ℂ) :
    divTopCLM cfg k (mulTopCLM cfg k v) = v := by
  have hspec := Classical.choose_spec
    ((mulTopCLM cfg k).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot_of_injective (injective_mulTopCLM cfg k)))
  exact congrArg (fun f : (↥(homogIdx n k) → ℂ) →ₗ[ℂ] (↥(homogIdx n k) → ℂ) ↦ f v) hspec

private lemma exists_diffOp_for_quasiInvariant_poly {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) (d : ℕ) :
    ∀ (H : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
      (∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (H y).coeff ν) cfg.regularLocus) →
      (∀ y ∈ cfg.regularLocus, (H y).totalDegree ≤ cfg.degSum + d) →
      (∀ y ∈ cfg.regularLocus, IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
        (fun z ↦ MvPolynomial.eval z (H y) * Complex.exp (bilinPair z y))) →
      ∃ L : HolomorphicPDO n cfg.regularLocus,
        L.order ≤ (d : WithBot ℕ) ∧
        ∀ y ∈ cfg.regularLocus, ∀ z : Fin n → ℂ,
          L.apply (fun w ↦ ψ z w) y = MvPolynomial.eval z (H y) * Complex.exp (bilinPair z y) := by
  induction d with
  | zero =>
    intro H hanal hdeg hinv
    let hVec : (Fin n → ℂ) → (↥(homogIdx n (cfg.degSum + 0)) → ℂ) :=
      fun y β ↦ (H y).coeff β.1
    have hhVec_anal : AnalyticOnNhd ℂ hVec cfg.regularLocus := fun y hy ↦
      AnalyticAt.pi fun β ↦ hanal β.1 y hy
    let qVec : (Fin n → ℂ) → (↥(homogIdx n 0) → ℂ) := fun y ↦ divTopCLM cfg 0 (hVec y)
    have hqVec_anal : AnalyticOnNhd ℂ qVec cfg.regularLocus := fun y hy ↦
      ((divTopCLM cfg 0).analyticAt (hVec y)).comp_of_eq (hhVec_anal y hy) rfl
    obtain ⟨L₀, hL₀_ord, hL₀_coeff⟩ : ∃ L₀ : HolomorphicPDO n cfg.regularLocus,
        L₀.order ≤ ((0 : ℕ) : WithBot ℕ) ∧
        ∀ (α : ↥(homogIdx n 0)), ∀ y ∈ cfg.regularLocus, L₀.coeff α.1 y = qVec y α := by
      refine ⟨∑ α : ↥(homogIdx n 0),
        monomialPDO cfg.regularLocus (fun y ↦ qVec y α)
          (by rw [cfg.isOpen_regularLocus.interior_eq]; exact fun y hy ↦
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ↥(homogIdx n 0) ↦ ℂ) α).analyticAt
              (qVec y)).comp_of_eq (hqVec_anal y hy) rfl) α.1, ?_, ?_⟩
      · rw [HolomorphicPDO.order_le_coe_iff]; intro α hgt
        ext x; simp only [coeff_sum_pdo, Finset.sum_apply, coeff_monomialPDO, Pi.zero_apply]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        have hne : α ≠ β.1 := fun heq ↦ by
          have h0 := mem_homogIdx_iff.mp β.2; rw [← heq] at h0; omega
        simp [hne]
      · intro α y hy
        simp only [coeff_sum_pdo, Finset.sum_apply, coeff_monomialPDO,
          cfg.isOpen_regularLocus.interior_eq, hy, ↓reduceIte]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne
          have hne' : α.1 ≠ β.1 := fun heq ↦ hne (Subtype.ext heq.symm)
          simp [hne']
        · intro hnot; exact (hnot (Finset.mem_univ α)).elim
    let P := bakerAkhiezerPoly cfg ψ
    have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
    have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
      fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
    let H' : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ :=
      fun y ↦ H y - pdoActionPoly cfg.degSum L₀ P y
    refine ⟨L₀, hL₀_ord, fun y hy z ↦ ?_⟩
    have hH'_zero : H' y = 0 := by
      by_cases h0 : H' y = 0
      · exact h0
      · obtain ⟨_, hact_deg, hact_top⟩ :=
          pdoActionPoly_analytic_and_deg cfg.isOpen_regularLocus hL₀_ord hP_anal hP_deg
        have htop_H : (H y).homogeneousComponent cfg.degSum =
            homogPolyOfVec (qVec y) * cfg.topHomogeneous := by
          by_cases htd : (H y).totalDegree = cfg.degSum
          · obtain ⟨Q, hQ⟩ := topHomogeneous_dvd_homogeneousComponent cfg hy (hinv y hy)
            have hQ' : (H y).homogeneousComponent cfg.degSum = cfg.topHomogeneous * Q := by
              rwa [← htd]
            have hcomp : (H y).homogeneousComponent cfg.degSum =
                Q.homogeneousComponent 0 * cfg.topHomogeneous := by
              have hmul0 := homogeneousComponent_mul_of_isHomogeneous Q cfg.topHomogeneous
                cfg.isHomogeneous_topHomogeneous 0
              rw [Nat.add_zero] at hmul0
              rw [← MvPolynomial.homogeneousComponent_eq_self
                (MvPolynomial.homogeneousComponent_isHomogeneous cfg.degSum (H y)),
                hQ', mul_comm, hmul0, mul_comm]
            have hvec_eq : mulTopCLM cfg 0
                (fun α : ↥(homogIdx n 0) ↦ (Q.homogeneousComponent 0).coeff α.1) = hVec y := by
              ext β
              have hβ_deg : β.1.degree = cfg.degSum := by simpa using mem_homogIdx_iff.mp β.2
              rw [mulTopCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                homogPolyOfVec_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous 0 Q),
                ← hcomp, MvPolynomial.coeff_homogeneousComponent]
              simp only [hβ_deg, ↓reduceIte]
              rfl
            have hq_eq : qVec y =
                fun α : ↥(homogIdx n 0) ↦ (Q.homogeneousComponent 0).coeff α.1 := by
              dsimp only [qVec]; rw [← hvec_eq, divTopCLM_mulTopCLM]
            rw [hcomp, hq_eq,
              homogPolyOfVec_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous 0 Q)]
          · have hlt : (H y).totalDegree < cfg.degSum :=
              lt_of_le_of_ne (by simpa using hdeg y hy) htd
            have hH0 := eq_zero_of_isQuasiInvariant_of_totalDegree_lt cfg hy hlt (hinv y hy)
            have hh0 : hVec y = 0 := by ext β; simp [hVec, hH0]
            have hq0 : qVec y = 0 := by dsimp only [qVec]; rw [hh0, map_zero]
            have hpoly0 : homogPolyOfVec (qVec y) = 0 := by
              ext μ; simp [coeff_homogPolyOfVec, hq0]
            simp [hH0, hpoly0]
        have hact_comp : (pdoActionPoly cfg.degSum L₀ P y).homogeneousComponent cfg.degSum =
            homogPolyOfVec (qVec y) * cfg.topHomogeneous := by
          have ht := hact_top y hy
          simp only [add_zero, bakerAkhiezerPoly_homogeneousComponent hψ hy] at ht
          rw [ht]; congr 1
          dsimp only [homogPolyOfVec, homogIdx]
          rw [← Finset.sum_coe_sort (Finset.univ.finsuppAntidiag 0)]
          exact Fintype.sum_congr _ _ fun α ↦ by rw [hL₀_coeff α y hy]
        have hH'_comp0 : (H' y).homogeneousComponent cfg.degSum = 0 := by
          dsimp only [H']; rw [map_sub, htop_H, hact_comp, sub_self]
        have hH'_deg : (H' y).totalDegree ≤ cfg.degSum :=
          (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simpa using hdeg y hy) (by simpa using hact_deg y hy))
        have hH'_lt : (H' y).totalDegree < cfg.degSum := by
          by_contra hge; push Not at hge
          have heq : (H' y).totalDegree = cfg.degSum := le_antisymm hH'_deg hge
          have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (H' y) h0
          rw [heq, hH'_comp0] at hne; exact hne rfl
        have hH'_inv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
            (fun w ↦ MvPolynomial.eval w (H' y) * Complex.exp (bilinPair w y)) := by
          intro α hα s hs w hw
          dsimp only [H']
          simp only [map_sub, sub_mul]
          have hact1 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg
            (w + (s : ℂ) • α) hy
          have hact2 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg
            (w - (s : ℂ) • α) hy
          have heq_f : EqOn (fun u ↦ MvPolynomial.eval (w + (s : ℂ) • α) (P u) *
              Complex.exp (bilinPair (w + (s : ℂ) • α) u))
              (fun u ↦ ψ (w + (s : ℂ) • α) u) cfg.regularLocus :=
            fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
          have heq_g : EqOn (fun u ↦ MvPolynomial.eval (w - (s : ℂ) • α) (P u) *
              Complex.exp (bilinPair (w - (s : ℂ) • α) u))
              (fun u ↦ ψ (w - (s : ℂ) • α) u) cfg.regularLocus :=
            fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
          rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) y] at hact1
          rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_g) y] at hact2
          have hinv_eq := hinv y hy α hα s hs w hw
          have hqi_eq := isQuasiInvariant_apply_bakerAkhiezer hψ L₀ y α hα s hs w hw
          dsimp only at hinv_eq hqi_eq
          rw [← hact1, ← hact2, hinv_eq, hqi_eq]
        exact eq_zero_of_isQuasiInvariant_of_totalDegree_lt cfg hy hH'_lt hH'_inv
    have hdiff0 : MvPolynomial.eval z (H y) * Complex.exp (bilinPair z y) -
        L₀.apply (fun w ↦ ψ z w) y = 0 := by
      have heq_f : EqOn (fun w ↦ ψ z w)
          (fun w ↦ MvPolynomial.eval z (P w) * Complex.exp (bilinPair z w)) cfg.regularLocus :=
        fun _ hw ↦ eval_bakerAkhiezerPoly_mul_exp hψ hw z
      rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) y,
        pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg z hy, ← sub_mul,
        ← map_sub]
      change MvPolynomial.eval z (H' y) * Complex.exp (bilinPair z y) = 0
      rw [hH'_zero, map_zero, zero_mul]
    exact (sub_eq_zero.mp hdiff0).symm
  | succ m ih =>
    intro H hanal hdeg hinv
    let k := m + 1
    let hVec : (Fin n → ℂ) → (↥(homogIdx n (cfg.degSum + k)) → ℂ) :=
      fun y β ↦ (H y).coeff β.1
    have hhVec_anal : AnalyticOnNhd ℂ hVec cfg.regularLocus := fun y hy ↦
      AnalyticAt.pi fun β ↦ hanal β.1 y hy
    let qVec : (Fin n → ℂ) → (↥(homogIdx n k) → ℂ) := fun y ↦ divTopCLM cfg k (hVec y)
    have hqVec_anal : AnalyticOnNhd ℂ qVec cfg.regularLocus := fun y hy ↦
      ((divTopCLM cfg k).analyticAt (hVec y)).comp_of_eq (hhVec_anal y hy) rfl
    obtain ⟨L_top, hLtop_ord, hLtop_coeff⟩ : ∃ L_top : HolomorphicPDO n cfg.regularLocus,
        L_top.order ≤ (k : WithBot ℕ) ∧
        ∀ (α : ↥(homogIdx n k)), ∀ y ∈ cfg.regularLocus, L_top.coeff α.1 y = qVec y α := by
      refine ⟨∑ α : ↥(homogIdx n k),
        monomialPDO cfg.regularLocus (fun y ↦ qVec y α)
          (by rw [cfg.isOpen_regularLocus.interior_eq]; exact fun y hy ↦
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ↥(homogIdx n k) ↦ ℂ) α).analyticAt
              (qVec y)).comp_of_eq (hqVec_anal y hy) rfl) α.1, ?_, ?_⟩
      · rw [HolomorphicPDO.order_le_coe_iff]; intro α hgt
        ext x; simp only [coeff_sum_pdo, Finset.sum_apply, coeff_monomialPDO, Pi.zero_apply]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        have hne : α ≠ β.1 := fun heq ↦ by
          have hk0 := mem_homogIdx_iff.mp β.2; rw [← heq] at hk0; omega
        simp [hne]
      · intro α y hy
        simp only [coeff_sum_pdo, Finset.sum_apply, coeff_monomialPDO,
          cfg.isOpen_regularLocus.interior_eq, hy, ↓reduceIte]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne
          have hne' : α.1 ≠ β.1 := fun heq ↦ hne (Subtype.ext heq.symm)
          simp [hne']
        · intro hnot; exact (hnot (Finset.mem_univ α)).elim
    let P := bakerAkhiezerPoly cfg ψ
    have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
    have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
      fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
    let H' : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ :=
      fun y ↦ H y - pdoActionPoly cfg.degSum L_top P y
    obtain ⟨hact_anal, hact_deg, hact_top⟩ :=
      pdoActionPoly_analytic_and_deg cfg.isOpen_regularLocus hLtop_ord hP_anal hP_deg
    have hH'_deg : ∀ y ∈ cfg.regularLocus, (H' y).totalDegree ≤ cfg.degSum + m := by
      intro y hy
      have htop_H : (H y).homogeneousComponent (cfg.degSum + k) =
          homogPolyOfVec (qVec y) * cfg.topHomogeneous := by
        by_cases htd : (H y).totalDegree = cfg.degSum + k
        · obtain ⟨Q, hQ⟩ := topHomogeneous_dvd_homogeneousComponent cfg hy (hinv y hy)
          have hQ' : (H y).homogeneousComponent (cfg.degSum + k) = cfg.topHomogeneous * Q := by
            rwa [← htd]
          have hcomp : (H y).homogeneousComponent (cfg.degSum + k) =
              Q.homogeneousComponent k * cfg.topHomogeneous := by
            rw [← MvPolynomial.homogeneousComponent_eq_self
              (MvPolynomial.homogeneousComponent_isHomogeneous (cfg.degSum + k) (H y)),
              hQ', mul_comm,
              homogeneousComponent_mul_of_isHomogeneous Q cfg.topHomogeneous
                cfg.isHomogeneous_topHomogeneous k, mul_comm]
          have hvec_eq : mulTopCLM cfg k
              (fun α : ↥(homogIdx n k) ↦ (Q.homogeneousComponent k).coeff α.1) = hVec y := by
            ext β
            have hβ_deg := mem_homogIdx_iff.mp β.2
            rw [mulTopCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              homogPolyOfVec_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous k Q),
              ← hcomp, MvPolynomial.coeff_homogeneousComponent]
            simp only [hβ_deg, ↓reduceIte]
            rfl
          have hq_eq : qVec y =
              fun α : ↥(homogIdx n k) ↦ (Q.homogeneousComponent k).coeff α.1 := by
            dsimp only [qVec]; rw [← hvec_eq, divTopCLM_mulTopCLM]
          rw [hcomp, hq_eq,
            homogPolyOfVec_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous k Q)]
        · have hlt : (H y).totalDegree < cfg.degSum + k :=
            lt_of_le_of_ne (hdeg y hy) htd
          have hcomp0 : (H y).homogeneousComponent (cfg.degSum + k) = 0 :=
            MvPolynomial.homogeneousComponent_eq_zero (cfg.degSum + k) _ hlt
          have hh0 : hVec y = 0 := by
            ext β; have hβ_deg := mem_homogIdx_iff.mp β.2
            have h0 := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff β.1) hcomp0
            simpa [MvPolynomial.coeff_homogeneousComponent, hβ_deg, hVec] using h0
          have hq0 : qVec y = 0 := by dsimp only [qVec]; rw [hh0, map_zero]
          have hpoly0 : homogPolyOfVec (qVec y) = 0 := by
            ext μ; simp [coeff_homogPolyOfVec, hq0]
          rw [hcomp0, hpoly0, zero_mul]
      have hact_comp : (pdoActionPoly cfg.degSum L_top P y).homogeneousComponent (cfg.degSum + k) =
          homogPolyOfVec (qVec y) * cfg.topHomogeneous := by
        rw [hact_top y hy, bakerAkhiezerPoly_homogeneousComponent hψ hy]
        congr 1
        dsimp only [homogPolyOfVec, homogIdx]
        rw [← Finset.sum_coe_sort (Finset.univ.finsuppAntidiag k)]
        exact Fintype.sum_congr _ _ fun α ↦ by rw [hLtop_coeff α y hy]
      have hH'_comp0 : (H' y).homogeneousComponent (cfg.degSum + k) = 0 := by
        dsimp only [H']; rw [map_sub, htop_H, hact_comp, sub_self]
      have hH'_le : (H' y).totalDegree ≤ cfg.degSum + k :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (hdeg y hy) (hact_deg y hy))
      by_cases h0 : H' y = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · have hne_deg : (H' y).totalDegree ≠ cfg.degSum + k := fun heq ↦ by
          have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (H' y) h0
          rw [heq, hH'_comp0] at hne; exact hne rfl
        dsimp only [k] at hH'_le hne_deg; omega
    have hH'_anal : ∀ ν : Fin n →₀ ℕ,
        AnalyticOnNhd ℂ (fun y ↦ (H' y).coeff ν) cfg.regularLocus := fun ν ↦
      analyticOnNhd_congr_open cfg.isOpen_regularLocus ((hanal ν).sub (hact_anal ν)) fun y _ ↦ by
        simp [H', P, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hH'_inv : ∀ y ∈ cfg.regularLocus, IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
        (fun w ↦ MvPolynomial.eval w (H' y) * Complex.exp (bilinPair w y)) := by
      intro y hy α hα s hs w hw
      dsimp only [H']
      simp only [map_sub, sub_mul]
      have hact1 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L_top hP_anal hP_deg
        (w + (s : ℂ) • α) hy
      have hact2 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L_top hP_anal hP_deg
        (w - (s : ℂ) • α) hy
      have heq_f : EqOn (fun u ↦ MvPolynomial.eval (w + (s : ℂ) • α) (P u) *
          Complex.exp (bilinPair (w + (s : ℂ) • α) u))
          (fun u ↦ ψ (w + (s : ℂ) • α) u) cfg.regularLocus :=
        fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
      have heq_g : EqOn (fun u ↦ MvPolynomial.eval (w - (s : ℂ) • α) (P u) *
          Complex.exp (bilinPair (w - (s : ℂ) • α) u))
          (fun u ↦ ψ (w - (s : ℂ) • α) u) cfg.regularLocus :=
        fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
      rw [congrFun (L_top.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) y] at hact1
      rw [congrFun (L_top.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_g) y] at hact2
      have hinv_eq := hinv y hy α hα s hs w hw
      have hqi_eq := isQuasiInvariant_apply_bakerAkhiezer hψ L_top y α hα s hs w hw
      dsimp only at hinv_eq hqi_eq
      rw [← hact1, ← hact2, hinv_eq, hqi_eq]
    obtain ⟨L_rem, hLrem_ord, hLrem_act⟩ := ih H' hH'_anal hH'_deg hH'_inv
    refine ⟨L_top + L_rem, ?_, fun y hy z ↦ ?_⟩
    · rw [HolomorphicPDO.order_le_coe_iff]; intro α hgt
      have hgt_m : m < α.degree := by omega
      rw [HolomorphicPDO.coeff_add, (L_top.order_le_coe_iff k).mp hLtop_ord α hgt,
        (L_rem.order_le_coe_iff m).mp hLrem_ord α hgt_m, add_zero]
    · rw [HolomorphicPDO.add_apply, hLrem_act y hy z]
      have heq_f : EqOn (fun w ↦ ψ z w)
          (fun w ↦ MvPolynomial.eval z (P w) * Complex.exp (bilinPair z w)) cfg.regularLocus :=
        fun _ hw ↦ eval_bakerAkhiezerPoly_mul_exp hψ hw z
      rw [congrFun (L_top.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) y,
        pdoActionPoly_apply_exp cfg.isOpen_regularLocus L_top hP_anal hP_deg z hy, ← add_mul,
        ← map_add]
      dsimp only [H']; rw [add_sub_cancel]

/-- **Existence and uniqueness of differential operators for quasi-invariant polynomials**: for
every quasi-invariant polynomial `p ∈ quasiInvariantPolySubring cfg`, there exists a unique
holomorphic partial differential operator `L : HolomorphicPDO n cfg.regularLocus` such that
`(L ψ(z, ·))(x) = p(z) ψ(z, x)` on `cfg.regularLocus`. -/
theorem existsUnique_bakerAkhiezerDiffOp {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) :
    ∃! L : HolomorphicPDO n cfg.regularLocus,
      ∀ z : Fin n → ℂ, ∀ x ∈ cfg.regularLocus,
        L.apply (fun y ↦ ψ z y) x = MvPolynomial.eval z p.1 * ψ z x := by
  let P := bakerAkhiezerPoly cfg ψ
  have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
  have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
    fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
  let H : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun y ↦ p.1 * P y
  have hH_anal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (H y).coeff ν) cfg.regularLocus :=
    fun ν ↦ analyticOnNhd_congr_open cfg.isOpen_regularLocus
      (analyticOnNhd_finset_sum (Finset.antidiagonal ν) fun ab _ ↦
        (analyticOnNhd_const (v := p.1.coeff ab.1)).mul (hP_anal ab.2))
      fun y _ ↦ by simp [H, P, MvPolynomial.coeff_mul]
  have hH_deg : ∀ y ∈ cfg.regularLocus, (H y).totalDegree ≤ cfg.degSum + p.1.totalDegree :=
    fun y hy ↦ (MvPolynomial.totalDegree_mul _ _).trans (by have := hP_deg y hy; omega)
  have hH_inv : ∀ y ∈ cfg.regularLocus, IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z (H y) * Complex.exp (bilinPair z y)) := by
    intro y hy α hα s hs z hz
    dsimp only [H, P]
    simp only [map_mul, mul_assoc, ← eval_bakerAkhiezerPoly_mul_exp hψ hy]
    have hp_qi := p.2 α hα s hs z hz
    have hba_qi := ((isBakerAkhiezer_iff cfg ψ).mp hψ y hy).2 α hα s hs z hz
    dsimp only at hp_qi hba_qi
    rw [hp_qi, hba_qi]
  obtain ⟨L, _, hL⟩ :=
    exists_diffOp_for_quasiInvariant_poly cfg hψ p.1.totalDegree H hH_anal hH_deg hH_inv
  refine ⟨L, fun z x hx ↦ ?_, fun L' hL' ↦ ?_⟩
  · rw [hL x hx z, eval_bakerAkhiezerPoly_mul_exp hψ hx z]
    dsimp only [H]; rw [map_mul, mul_assoc]
  · refine sub_eq_zero.mp (eq_zero_of_apply_bakerAkhiezer_eq_zero (L := L' - L) hψ fun z x hx ↦ ?_)
    rw [HolomorphicPDO.sub_apply, hL' z x hx, hL x hx z,
      eval_bakerAkhiezerPoly_mul_exp hψ hx z]
    dsimp only [H]; rw [map_mul]; ring

/-- Canonical differential operator $L_p : \mathrm{HolomorphicPDO}\;n\;\mathrm{regularLocus}$
attached to a quasi-invariant polynomial `p ∈ quasiInvariantPolySubring cfg` satisfying
$L_p \psi(z, \cdot) = p(z) \psi(z, \cdot)$. -/
noncomputable def bakerAkhiezerDiffOpFun {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) : HolomorphicPDO n cfg.regularLocus :=
  Classical.choose (existsUnique_bakerAkhiezerDiffOp cfg hψ p)

/-- Eigenfunction / intertwining identity `(L_p ψ(z, ·))(x) = p(z) ψ(z, x)` on
`cfg.regularLocus`. -/
theorem bakerAkhiezerDiffOpFun_apply {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) (z : Fin n → ℂ) {x : Fin n → ℂ}
    (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerDiffOpFun cfg hψ p).apply (fun y ↦ ψ z y) x = MvPolynomial.eval z p.1 * ψ z x :=
  Classical.choose_spec (existsUnique_bakerAkhiezerDiffOp cfg hψ p) |>.1 z x hx

/-- Uniqueness characterization of `bakerAkhiezerDiffOpFun cfg hψ p`. -/
theorem bakerAkhiezerDiffOpFun_eq_of_apply {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) {L : HolomorphicPDO n cfg.regularLocus}
    (hL : ∀ z : Fin n → ℂ, ∀ x ∈ cfg.regularLocus,
      L.apply (fun y ↦ ψ z y) x = MvPolynomial.eval z p.1 * ψ z x) :
    L = bakerAkhiezerDiffOpFun cfg hψ p :=
  (Classical.choose_spec (existsUnique_bakerAkhiezerDiffOp cfg hψ p)).2 L hL

/-- Ring homomorphism $p \mapsto L_p$ from the quasi-invariant polynomial subring
`quasiInvariantPolySubring cfg` into `HolomorphicPDO n cfg.regularLocus`. -/
noncomputable def bakerAkhiezerDiffOp {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) :
    quasiInvariantPolySubring cfg →+* HolomorphicPDO n cfg.regularLocus where
  toFun := bakerAkhiezerDiffOpFun cfg hψ
  map_one' := (bakerAkhiezerDiffOpFun_eq_of_apply cfg hψ 1 fun z x hx ↦ by
    rw [HolomorphicPDO.one_apply_of_isOpen cfg.isOpen_regularLocus _ hx]
    simp).symm
  map_mul' p q := (bakerAkhiezerDiffOpFun_eq_of_apply cfg hψ (p * q) fun z x hx ↦ by
    rw [HolomorphicPDO.mul_apply_of_isOpen cfg.isOpen_regularLocus _ _
      (analyticOnNhd_bakerAkhiezer_right hψ z) hx]
    have heq : EqOn ((bakerAkhiezerDiffOpFun cfg hψ q).apply (fun y ↦ ψ z y))
        (fun y ↦ MvPolynomial.eval z q.1 * ψ z y) cfg.regularLocus :=
      fun _ hy ↦ bakerAkhiezerDiffOpFun_apply cfg hψ q z hy
    rw [congrFun ((bakerAkhiezerDiffOpFun cfg hψ p).apply_congr_of_isOpen
      cfg.isOpen_regularLocus heq) x,
      (bakerAkhiezerDiffOpFun cfg hψ p).apply_def,
      Finset.sum_congr rfl fun α _ ↦ by
        rw [iterPartialDeriv_const_mul, mul_left_comm],
      ← Finset.mul_sum, ← (bakerAkhiezerDiffOpFun cfg hψ p).apply_def,
      bakerAkhiezerDiffOpFun_apply cfg hψ p z hx, Subring.coe_mul, map_mul]; ring).symm
  map_zero' := (bakerAkhiezerDiffOpFun_eq_of_apply cfg hψ 0 fun z x _ ↦ by simp).symm
  map_add' p q := (bakerAkhiezerDiffOpFun_eq_of_apply cfg hψ (p + q) fun z x hx ↦ by
    rw [HolomorphicPDO.add_apply, bakerAkhiezerDiffOpFun_apply cfg hψ p z hx,
      bakerAkhiezerDiffOpFun_apply cfg hψ q z hx, Subring.coe_add, map_add, add_mul]).symm

/-- Intertwining equation
`(bakerAkhiezerDiffOp cfg hψ p).apply (fun y ↦ ψ z y) x = p(z) ψ(z, x)` on `cfg.regularLocus`. -/
@[simp]
theorem bakerAkhiezerDiffOp_apply_bakerAkhiezer {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) (z : Fin n → ℂ) {x : Fin n → ℂ}
    (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerDiffOp cfg hψ p).apply (fun y ↦ ψ z y) x =
      MvPolynomial.eval z p.1 * ψ z x :=
  bakerAkhiezerDiffOpFun_apply cfg hψ p z hx

/-- Uniqueness characterization of `bakerAkhiezerDiffOp cfg hψ p`. -/
theorem bakerAkhiezerDiffOp_eq_of_apply {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) {L : HolomorphicPDO n cfg.regularLocus}
    (hL : ∀ z : Fin n → ℂ, ∀ x ∈ cfg.regularLocus,
      L.apply (fun y ↦ ψ z y) x = MvPolynomial.eval z p.1 * ψ z x) :
    L = bakerAkhiezerDiffOp cfg hψ p :=
  bakerAkhiezerDiffOpFun_eq_of_apply cfg hψ p hL

/-- Leading symbol property: `L_p - p(∂_x)` has order strictly smaller than `p.1.totalDegree`. -/
theorem order_bakerAkhiezerDiffOp_sub_constCoeffPDO_lt {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) :
    (bakerAkhiezerDiffOp cfg hψ p - constCoeffPDO cfg.regularLocus p.1).order <
      (p.1.totalDegree : WithBot ℕ) := by
  let L₀ := constCoeffPDO cfg.regularLocus p.1
  have hL₀_ord : L₀.order ≤ (p.1.totalDegree : WithBot ℕ) := by
    rw [HolomorphicPDO.order_le_coe_iff]; intro α hgt
    exact coeff_constCoeffPDO_eq_zero_of_lt cfg.regularLocus p.1 hgt
  let P := bakerAkhiezerPoly cfg ψ
  have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
  have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
    fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
  let R : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ :=
    fun y ↦ p.1 * P y - pdoActionPoly cfg.degSum L₀ P y
  have hR_anal : ∀ ν : Fin n →₀ ℕ, AnalyticOnNhd ℂ (fun y ↦ (R y).coeff ν) cfg.regularLocus := by
    obtain ⟨hact_anal, _, _⟩ :=
      pdoActionPoly_analytic_and_deg cfg.isOpen_regularLocus hL₀_ord hP_anal hP_deg
    intro ν
    have hp_anal : AnalyticOnNhd ℂ (fun y ↦ (p.1 * P y).coeff ν) cfg.regularLocus :=
      analyticOnNhd_congr_open cfg.isOpen_regularLocus
        (analyticOnNhd_finset_sum (Finset.antidiagonal ν) fun ab _ ↦
          (analyticOnNhd_const (v := p.1.coeff ab.1)).mul (hP_anal ab.2))
        fun y _ ↦ by simp [P, MvPolynomial.coeff_mul]
    exact analyticOnNhd_congr_open cfg.isOpen_regularLocus (hp_anal.sub (hact_anal ν)) fun y _ ↦ by
      simp [R, P, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hR_inv : ∀ y ∈ cfg.regularLocus, IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
      (fun z ↦ MvPolynomial.eval z (R y) * Complex.exp (bilinPair z y)) := by
    intro y hy α hα s hs z hz
    dsimp only [R]
    simp only [map_sub, map_mul, sub_mul, mul_assoc]
    have hact1 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg
      (z + (s : ℂ) • α) hy
    have hact2 := pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg
      (z - (s : ℂ) • α) hy
    have heq_f : EqOn (fun u ↦ MvPolynomial.eval (z + (s : ℂ) • α) (P u) *
        Complex.exp (bilinPair (z + (s : ℂ) • α) u))
        (fun u ↦ ψ (z + (s : ℂ) • α) u) cfg.regularLocus :=
      fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
    have heq_g : EqOn (fun u ↦ MvPolynomial.eval (z - (s : ℂ) • α) (P u) *
        Complex.exp (bilinPair (z - (s : ℂ) • α) u))
        (fun u ↦ ψ (z - (s : ℂ) • α) u) cfg.regularLocus :=
      fun _ hu ↦ (eval_bakerAkhiezerPoly_mul_exp hψ hu _).symm
    rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) y] at hact1
    rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_g) y] at hact2
    have hp_qi := p.2 α hα s hs z hz
    have hba_qi := ((isBakerAkhiezer_iff cfg ψ).mp hψ y hy).2 α hα s hs z hz
    have hL0_qi := isQuasiInvariant_apply_bakerAkhiezer hψ L₀ y α hα s hs z hz
    dsimp only at hp_qi hba_qi hL0_qi
    simp only [← eval_bakerAkhiezerPoly_mul_exp hψ hy, P]
    rw [hp_qi, hba_qi, ← hact1, ← hact2, hL0_qi]
  by_cases hd0 : p.1.totalDegree = 0
  · let c : ℂ := p.1.coeff 0
    have hc : p.1 = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hL₀_eq : L₀ = c • (1 : HolomorphicPDO n cfg.regularLocus) := by
      refine HolomorphicPDO.ext_coeff fun α x hx ↦ ?_
      have hx_reg : x ∈ cfg.regularLocus := by rwa [← cfg.isOpen_regularLocus.interior_eq]
      dsimp only [L₀]
      rw [hc, coeff_constCoeffPDO_of_isOpen cfg.isOpen_regularLocus _ α hx_reg,
        MvPolynomial.coeff_C, HolomorphicPDO.coeff_smul, Pi.smul_apply, smul_eq_mul,
        HolomorphicPDO.one_def, coeff_monomialPDO]
      by_cases hα0 : α = 0 <;> simp [hα0, hx, eq_comm]
    have hLp_eq : bakerAkhiezerDiffOp cfg hψ p = L₀ := by
      symm
      refine bakerAkhiezerDiffOp_eq_of_apply cfg hψ p fun z x hx ↦ ?_
      rw [hL₀_eq, HolomorphicPDO.smul_apply,
        HolomorphicPDO.one_apply_of_isOpen cfg.isOpen_regularLocus _ hx, hc, MvPolynomial.eval_C]
    rw [hd0]; change (bakerAkhiezerDiffOp cfg hψ p - L₀).order < ((0 : ℕ) : WithBot ℕ)
    rw [hLp_eq, sub_self, HolomorphicPDO.order_zero]; exact WithBot.bot_lt_coe 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hR_deg : ∀ y ∈ cfg.regularLocus, (R y).totalDegree ≤ cfg.degSum + m := by
      intro y hy
      obtain ⟨_, hact_deg, hact_top⟩ :=
        pdoActionPoly_analytic_and_deg cfg.isOpen_regularLocus hL₀_ord hP_anal hP_deg
      have htop_prod : (p.1 * P y).homogeneousComponent (cfg.degSum + p.1.totalDegree) =
          p.1.homogeneousComponent p.1.totalDegree * cfg.topHomogeneous := by
        rw [add_comm, homogeneousComponent_mul_of_totalDegree_le le_rfl (hP_deg y hy),
          bakerAkhiezerPoly_homogeneousComponent hψ hy]
      have htop_act : (pdoActionPoly cfg.degSum L₀ P y).homogeneousComponent
          (cfg.degSum + p.1.totalDegree) =
          p.1.homogeneousComponent p.1.totalDegree * cfg.topHomogeneous := by
        rw [hact_top y hy, bakerAkhiezerPoly_homogeneousComponent hψ hy]
        congr 1
        ext μ
        rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_homogeneousComponent]
        by_cases hμ : μ.degree = p.1.totalDegree
        · have hmem : μ ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag p.1.totalDegree := by
            simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
              ← Finsupp.degree_eq_sum]; exact hμ
          simp only [hμ, ↓reduceIte]
          rw [Finset.sum_eq_single μ
            (fun α _ hne ↦ by simp [MvPolynomial.C_mul_monomial, hne])
            (fun hnot ↦ (hnot hmem).elim)]
          simp [L₀, coeff_constCoeffPDO_of_isOpen cfg.isOpen_regularLocus p.1 μ hy]
        · simp only [hμ, ↓reduceIte]
          refine Finset.sum_eq_zero fun α hα ↦ ?_
          have hα_deg : α.degree = p.1.totalDegree := by
            simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
              ← Finsupp.degree_eq_sum] at hα; exact hα
          have hne : α ≠ μ := fun heq ↦ hμ (heq ▸ hα_deg)
          simp [MvPolynomial.C_mul_monomial, hne]
      have hR_comp0 : (R y).homogeneousComponent (cfg.degSum + p.1.totalDegree) = 0 := by
        dsimp only [R]; rw [map_sub, htop_prod, htop_act, sub_self]
      have hR_le : (R y).totalDegree ≤ cfg.degSum + p.1.totalDegree :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by have := hP_deg y hy; omega))
            (hact_deg y hy))
      by_cases h0 : R y = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · have hne_deg : (R y).totalDegree ≠ cfg.degSum + p.1.totalDegree := fun heq ↦ by
          have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (R y) h0
          rw [heq, hR_comp0] at hne; exact hne rfl
        omega
    obtain ⟨L_rem, hLrem_ord, hLrem_act⟩ :=
      exists_diffOp_for_quasiInvariant_poly cfg hψ m R hR_anal hR_deg hR_inv
    have hLp_eq : bakerAkhiezerDiffOp cfg hψ p = L₀ + L_rem := by
      symm
      refine bakerAkhiezerDiffOp_eq_of_apply cfg hψ p fun z x hx ↦ ?_
      rw [HolomorphicPDO.add_apply, hLrem_act x hx z]
      have heq_f : EqOn (fun w ↦ ψ z w)
          (fun w ↦ MvPolynomial.eval z (P w) * Complex.exp (bilinPair z w)) cfg.regularLocus :=
        fun _ hw ↦ eval_bakerAkhiezerPoly_mul_exp hψ hw z
      rw [congrFun (L₀.apply_congr_of_isOpen cfg.isOpen_regularLocus heq_f) x,
        pdoActionPoly_apply_exp cfg.isOpen_regularLocus L₀ hP_anal hP_deg z hx, ← add_mul,
        ← map_add]
      dsimp only [R]; rw [add_sub_cancel, map_mul, mul_assoc,
        ← eval_bakerAkhiezerPoly_mul_exp hψ hx z]
    change (bakerAkhiezerDiffOp cfg hψ p - L₀).order < (p.1.totalDegree : WithBot ℕ)
    rw [hLp_eq, add_sub_cancel_left, hm]
    exact lt_of_le_of_lt hLrem_ord (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))

/-- All coefficients of `bakerAkhiezerDiffOp cfg hψ p` of order `≥ p.1.totalDegree` match the
constant-coefficient operator `constCoeffPDO cfg.regularLocus p.1`. -/
theorem coeff_bakerAkhiezerDiffOp_eq_of_le {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) {α : Fin n →₀ ℕ} (hdeg : p.1.totalDegree ≤ α.degree) :
    (bakerAkhiezerDiffOp cfg hψ p).coeff α = (constCoeffPDO cfg.regularLocus p.1).coeff α := by
  have h0 := ((HolomorphicPDO.order_lt_coe_iff _ p.1.totalDegree).mp
    (order_bakerAkhiezerDiffOp_sub_constCoeffPDO_lt cfg hψ p)) α hdeg
  rw [HolomorphicPDO.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Commutativity of the ring of differential operators**: for any two quasi-invariant
polynomials `p, q ∈ quasiInvariantPolySubring cfg`, `L_p` and `L_q` commute in
`HolomorphicPDO n cfg.regularLocus`. -/
theorem commute_bakerAkhiezerDiffOp {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p q : quasiInvariantPolySubring cfg) :
    Commute (bakerAkhiezerDiffOp cfg hψ p) (bakerAkhiezerDiffOp cfg hψ q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Injectivity of `bakerAkhiezerDiffOp cfg hψ` on `quasiInvariantPolySubring cfg`. -/
theorem bakerAkhiezerDiffOp_injective {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) :
    Function.Injective (bakerAkhiezerDiffOp cfg hψ) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  obtain ⟨x₀, hx₀⟩ := cfg.regularLocus_nonempty
  have hP0_ne : bakerAkhiezerPoly cfg ψ x₀ ≠ 0 := by
    intro hP0
    have hcomp := bakerAkhiezerPoly_homogeneousComponent hψ hx₀
    rw [hP0, map_zero] at hcomp
    exact cfg.topHomogeneous_ne_zero hcomp.symm
  have hmul0 : p.1 * bakerAkhiezerPoly cfg ψ x₀ = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_mul, map_zero]
    have h0 := congrFun (congrFun (congrArg HolomorphicPDO.apply hp) (fun y ↦ ψ z y)) x₀
    rw [bakerAkhiezerDiffOp_apply_bakerAkhiezer cfg hψ p z hx₀, HolomorphicPDO.zero_apply,
      eval_bakerAkhiezerPoly_mul_exp hψ hx₀ z, ← mul_assoc] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
  exact Subtype.ext ((mul_eq_zero.mp hmul0).resolve_right hP0_ne)

end BakerAkhiezerDiffOpRing

end Papers.arxiv_2204_03677
