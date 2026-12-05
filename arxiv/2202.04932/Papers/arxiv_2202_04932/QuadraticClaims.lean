module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_04932.QuadraticRank
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Structural Claims for Quadratic Rank and Minimal Spaces

This module formalizes the remaining claims of Section 2.2 of Peleg–Shpilka (arXiv:2202.04932):
restriction rank lower bound (Claim 2.7), independent product rank additivity (Claim 2.8),
repaired Corollary 2.9 and Claim 2.10 with compiling counterexamples, linear-combination low-rank
bounds (Claims 2.12 and 2.13), and the rank-1 radical lemma (Claim 2.14).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial Matrix

/-! ### Remaining structural claims of Section 2.2 -/

private lemma exists_C_mul_of_dvd_same_deg {n d : ℕ} {x y : MvPolynomial (Fin n) ℂ}
    (hx : x.IsHomogeneous d) (hy : y.IsHomogeneous d) (hx0 : x ≠ 0) (hdvd : x ∣ y) :
    ∃ α : ℂ, y = C α * x := by
  rcases hdvd with ⟨q, hq⟩
  have hq_deg : q.totalDegree = 0 := by
    by_contra hne0
    set k := q.totalDegree
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hne0
    have hsupp_ne : q.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hq0 : q = 0 := MvPolynomial.support_eq_empty.mp hempty
      exact hne0 (by dsimp [k]; rw [hq0, MvPolynomial.totalDegree_zero])
    obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ :=
      Finset.exists_mem_eq_sup q.support hsupp_ne (fun s => s.sum fun _ e => e)
    let qk : MvPolynomial (Fin n) ℂ := MvPolynomial.homogeneousComponent k q
    have hqk_ne : qk ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff m₀) h0
      rw [MvPolynomial.coeff_homogeneousComponent] at hc
      have hwt : Finsupp.degree m₀ = k := by
        simpa [Finsupp.degree_apply, Finsupp.sum, k, MvPolynomial.totalDegree] using hm₀_deg.symm
      exact (MvPolynomial.mem_support_iff.mp hm₀_supp) (by simpa [hwt] using hc)
    have hmul_ne : x * qk ≠ 0 := mul_ne_zero hx0 hqk_ne
    have hex_m : ∃ m : Fin n →₀ ℕ, (x * qk).coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hmul_ne (MvPolynomial.ext _ _ fun m => by simpa using hall m)
    obtain ⟨m, hm_ne⟩ := hex_m
    have hmul_hom : (x * qk).IsHomogeneous (d + k) :=
      hx.mul (MvPolynomial.homogeneousComponent_isHomogeneous k q)
    have hm_deg : (Finsupp.weight (1 : Fin n → ℕ)) m = d + k := hmul_hom hm_ne
    have hcoeff_eq : (x * q).coeff m = (x * qk).coeff m := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      by_cases hxa : x.coeff ab.1 = 0
      · simp [hxa]
      · have ha_deg : (Finsupp.weight (1 : Fin n → ℕ)) ab.1 = d := hx hxa
        have hab_sum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
        have hb_deg : Finsupp.degree ab.2 = k := by
          have hsum := congrArg (Finsupp.weight (1 : Fin n → ℕ)) hab_sum
          rw [map_add, ha_deg, hm_deg] at hsum
          have hw : (Finsupp.weight (1 : Fin n → ℕ)) ab.2 = k := by omega
          simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using hw
        simp only [qk, MvPolynomial.coeff_homogeneousComponent, hb_deg, ↓reduceIte]
    have hy_zero : y.coeff m = 0 := by
      by_contra hyne
      have hmd : (Finsupp.weight (1 : Fin n → ℕ)) m = d := hy hyne
      omega
    rw [← hq, hy_zero] at hcoeff_eq
    exact hm_ne hcoeff_eq.symm
  have hqC : q = C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg
  exact ⟨q.coeff 0, by conv_lhs => rw [hq, hqC, mul_comm]⟩

/-- Any homogeneous quadratic polynomial in `⟨V⟩` can be written as `∑ k, b k * c k` for a basis
`b` of `V` and linear forms `c k ∈ LinearForms n`. -/
theorem exists_quad_eq_sum_basis_mul {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) (hQV : Q ∈ idealOf V) :
    ∃ c : Fin (Module.finrank ℂ V) → MvPolynomial (Fin n) ℂ,
      (∀ k, c k ∈ LinearForms n) ∧ Q = ∑ k, (b k).1 * c k := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  let vPart : Fin n → MvPolynomial (Fin n) ℂ := fun i =>
    X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1
  let uPart : Fin n → MvPolynomial (Fin n) ℂ := fun i =>
    (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1
  have hv_mem : ∀ i, vPart i ∈ V := fun i => sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩
  have hu_mem : ∀ i, uPart i ∈ perpSpace V := fun i =>
    projPerp_mem_perpSpace hV ⟨X i, isHomogeneous_X ℂ i⟩
  have hX_split : ∀ i : Fin n, X i = vPart i + uPart i := fun i => by simp [vPart, uPart]
  have hQ_sub : Q = Q - restrictPerp V hV Q := by
    rw [(restrictPerp_eq_zero_iff hV Q).mpr hQV, sub_zero]
  have hdiff : Q - restrictPerp V hV Q =
      ∑ i : Fin n, ∑ j : Fin n,
        C (quadMatrix Q i j) * (vPart i * X j + uPart i * vPart j) := by
    conv_lhs => arg 1; rw [quad_eq_sum_quadMatrix hQ]
    have hrQ : restrictPerp V hV Q =
        ∑ i : Fin n, ∑ j : Fin n, C (quadMatrix Q i j) * uPart i * uPart j := by
      conv_lhs => rw [quad_eq_sum_quadMatrix hQ]
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [restrictPerp_apply_linear hV (isHomogeneous_X ℂ i),
        restrictPerp_apply_linear hV (isHomogeneous_X ℂ j),
        show restrictPerp V hV (C (quadMatrix Q i j)) = C (quadMatrix Q i j) from
          (restrictPerp V hV).commutes _]
    rw [hrQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs =>
      rw [hX_split i, show C (quadMatrix Q i j) * (vPart i + uPart i) * X j -
          C (quadMatrix Q i j) * uPart i * uPart j =
        C (quadMatrix Q i j) * (vPart i * X j + uPart i * (X j - uPart j)) by ring]
  let coeffV : Fin n → Fin Δ → ℂ := fun i k => b.repr ⟨vPart i, hv_mem i⟩ k
  have hv_expand : ∀ i : Fin n, vPart i = ∑ k : Fin Δ, C (coeffV i k) * (b k).1 := by
    intro i
    have h1 := congrArg Subtype.val (b.sum_repr ⟨vPart i, hv_mem i⟩).symm
    dsimp only at h1
    rw [h1, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, ← C_mul']
  let c : Fin Δ → MvPolynomial (Fin n) ℂ := fun k =>
    ∑ i : Fin n, ∑ j : Fin n,
      C (quadMatrix Q i j) * (C (coeffV i k) * X j + C (coeffV j k) * uPart i)
  refine ⟨c, fun k => ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact ((isHomogeneous_C_mul_X _ j).add
      ((perpSpace_le_linearForms V (hu_mem i)).C_mul _)).C_mul _
  · rw [hQ_sub, hdiff]
    simp only [c, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hv_expand i, hv_expand j]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Claim 2.7 (`cla:rank-mod-space`): setting a `Δ`-dimensional space `V` of linear forms to zero
decreases `rank_s(Q)` by at most `Δ`. -/
theorem sRank_restrictPerp_ge {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2)
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n) :
    sRank Q ≤ sRank (restrictPerp V hV Q) + Module.finrank ℂ V := by
  have := finiteDimensional_of_le_linearForms hV
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasisOfFinrankEq ℂ V rfl
  have hdiff2 : (Q - restrictPerp V hV Q).IsHomogeneous 2 :=
    hQ.sub (restrictPerp_isHomogeneous hV hQ)
  have hdiffV : Q - restrictPerp V hV Q ∈ idealOf V := sub_restrictPerp_mem_idealOf hV Q
  obtain ⟨c, hc, hrep⟩ := exists_quad_eq_sum_basis_mul hV b hdiff2 hdiffV
  have hs_diff : sRank (Q - restrictPerp V hV Q) ≤ Module.finrank ℂ V :=
    sRank_le_of_hasQuadRep ⟨fun k => (b k).1, c, fun k => hV (b k).2, hc, hrep⟩
  have hsum : Q = restrictPerp V hV Q + (Q - restrictPerp V hV Q) := by ring
  calc sRank Q
      = sRank (restrictPerp V hV Q + (Q - restrictPerp V hV Q)) := by rw [← hsum]
    _ ≤ sRank (restrictPerp V hV Q) + sRank (Q - restrictPerp V hV Q) :=
        sRank_add_le (restrictPerp_isHomogeneous hV hQ) hdiff2
    _ ≤ sRank (restrictPerp V hV Q) + Module.finrank ℂ V := Nat.add_le_add_left hs_diff _

/-- Directional derivative identity: for any `Q ∈ QuadForms n` and `v : Fin n → ℂ`, if `v` kills
every linear form in `minSpace Q`, then `∑ i, v i • pderiv i Q = 0`. -/
lemma sum_smul_pderiv_eq_zero_of_eval_minSpace {n : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) {v : Fin n → ℂ} (hv : ∀ a ∈ minSpace Q, eval v a = 0) :
    ∑ i : Fin n, v i • pderiv i Q = 0 := by
  have hlin : (∑ i : Fin n, v i • pderiv i Q) ∈ LinearForms n :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ hQ.pderiv
  rw [← mkLinearForm_linearVec hlin]
  suffices h : linearVec (∑ i : Fin n, v i • pderiv i Q) = 0 by rw [h, map_zero]
  ext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hpdj : eval v (pderiv j Q) = 0 := hv (pderiv j Q) (Submodule.subset_span ⟨j, rfl⟩)
  rw [pderiv_eq_two_mul_quadMatrix hQ j, map_sum] at hpdj
  rw [← hpdj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_eq_two_mul_quadMatrix hQ i, ← mkLinearForm_apply, linearVec_mkLinearForm, map_mul,
    eval_C, eval_X, (quadMatrix_isSymm Q).apply i j]
  ring

/-- Helper: given `U ≤ LinearForms n` and `a ∈ LinearForms n` with `a ∉ U`, there exists an
evaluation point `v : Fin n → ℂ` vanishing on `U` with `eval v a = 1`. -/
theorem exists_eval_eq_one_and_zero_on {n : ℕ} {U : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hU : U ≤ LinearForms n) {a : MvPolynomial (Fin n) ℂ} (ha : a ∈ LinearForms n) (haU : a ∉ U) :
    ∃ v : Fin n → ℂ, (∀ u ∈ U, eval v u = 0) ∧ eval v a = 1 := by
  have := finiteDimensional_linearForms n
  let M : Submodule ℂ (LinearForms n) := U.comap (LinearForms n).subtype
  obtain ⟨ψ, hψa, hψM⟩ :=
    Submodule.exists_le_ker_of_notMem (p := M) (v := (⟨a, ha⟩ : LinearForms n)) haU
  let φ : LinearForms n →ₗ[ℂ] ℂ := (ψ ⟨a, ha⟩)⁻¹ • ψ
  let v : Fin n → ℂ := fun i => φ ⟨X i, isHomogeneous_X ℂ i⟩
  have hv_apply : ∀ (u : MvPolynomial (Fin n) ℂ) (hu : u ∈ LinearForms n),
      eval v u = φ ⟨u, hu⟩ := by
    intro u hu
    have hu_eq : (⟨u, hu⟩ : LinearForms n) =
        ∑ i : Fin n, linearVec u i • (⟨X i, isHomogeneous_X ℂ i⟩ : LinearForms n) := by
      apply Subtype.ext
      simpa [mkLinearForm_apply, C_mul'] using (mkLinearForm_linearVec hu).symm
    rw [eval_linearForm hu v]
    conv_rhs => rw [hu_eq, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, v]
  refine ⟨v, fun u hu => ?_, ?_⟩
  · rw [hv_apply u (hU hu)]
    have : ψ ⟨u, hU hu⟩ = 0 := LinearMap.mem_ker.mp (hψM hu)
    simp [φ, this]
  · rw [hv_apply a ha]
    simp [φ, inv_mul_cancel₀ hψa]

/-- Claim 2.8 (`cla:ind-rank`): adding a product `y₁ y₂` of linearly independent linear forms
disjoint from `Lin(P₁)` increases `rank_s` by `1` and puts `y₁, y₂ ∈ Lin(P₁ + y₁ y₂)`. -/
theorem sRank_add_mul_disjoint {n : ℕ} {P₁ y₁ y₂ : MvPolynomial (Fin n) ℂ}
    (hP₁ : P₁.IsHomogeneous 2) (hy₁ : y₁ ∈ LinearForms n) (hy₂ : y₂ ∈ LinearForms n)
    (hli : LinearIndependent ℂ ![y₁, y₂])
    (hdisj : Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) ⊓ minSpace P₁ = ⊥) :
    sRank (P₁ + y₁ * y₂) = sRank P₁ + 1 ∧
      y₁ ∈ minSpace (P₁ + y₁ * y₂) ∧ y₂ ∈ minSpace (P₁ + y₁ * y₂) := by
  have hQ2 : (P₁ + y₁ * y₂).IsHomogeneous 2 := hP₁.add (hy₁.mul hy₂)
  have hspan_le : Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hdir : ∀ v : Fin n → ℂ,
      (∀ u ∈ minSpace P₁, eval v u = 0) →
      eval v y₁ • y₂ + eval v y₂ • y₁ ∈ minSpace (P₁ + y₁ * y₂) := by
    intro v hv
    have hmem : ∑ i : Fin n, v i • pderiv i (P₁ + y₁ * y₂) ∈ minSpace (P₁ + y₁ * y₂) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have heq : ∑ i : Fin n, v i • pderiv i (P₁ + y₁ * y₂) = eval v y₁ • y₂ + eval v y₂ • y₁ := by
      simp only [map_add, pderiv_mul, pderiv_linearForm hy₁, pderiv_linearForm hy₂, smul_add,
        Finset.sum_add_distrib, sum_smul_pderiv_eq_zero_of_eval_minSpace hP₁ hv, zero_add]
      congr 1
      · rw [eval_linearForm hy₁ v, dotProduct, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [C_mul', smul_smul, mul_comm]
      · rw [eval_linearForm hy₂ v, dotProduct, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm y₁, C_mul', smul_smul, mul_comm]
    rwa [← heq]
  have hy₁_not : y₁ ∉ minSpace P₁ ⊔ Submodule.span ℂ {y₂} := by
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hsub : y₁ - c • y₂ ∈
        Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) ⊓ minSpace P₁ := by
      refine ⟨sub_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))), ?_⟩
      have : y₁ - c • y₂ = u := (eq_sub_of_add_eq huw).symm
      rw [this]; exact hu
    rw [hdisj, Submodule.mem_bot] at hsub
    have hlin := Fintype.linearIndependent_iff.mp hli ![1, -c] (by
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using hsub) 0
    simp at hlin
  have hy₂_not : y₂ ∉ minSpace P₁ ⊔ Submodule.span ℂ {y₁} := by
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hsub : y₂ - c • y₁ ∈
        Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) ⊓ minSpace P₁ := by
      refine ⟨sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
        (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))), ?_⟩
      have : y₂ - c • y₁ = u := (eq_sub_of_add_eq huw).symm
      rw [this]; exact hu
    rw [hdisj, Submodule.mem_bot] at hsub
    have hlin := Fintype.linearIndependent_iff.mp hli ![-c, 1] (by
      simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using hsub) 1
    simp at hlin
  obtain ⟨v₁, hv₁0, hv₁1⟩ := exists_eval_eq_one_and_zero_on
    (sup_le (minSpace_le_linearForms hP₁) ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₂))
    hy₁ hy₁_not
  have hy₂_mem : y₂ ∈ minSpace (P₁ + y₁ * y₂) := by
    have h := hdir v₁ (fun u hu => hv₁0 u (Submodule.mem_sup_left hu))
    have h0 : eval v₁ y₂ = 0 :=
      hv₁0 y₂ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y₂))
    simpa [hv₁1, h0] using h
  obtain ⟨v₂, hv₂0, hv₂1⟩ := exists_eval_eq_one_and_zero_on
    (sup_le (minSpace_le_linearForms hP₁) ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₁))
    hy₂ hy₂_not
  have hy₁_mem : y₁ ∈ minSpace (P₁ + y₁ * y₂) := by
    have h := hdir v₂ (fun u hu => hv₂0 u (Submodule.mem_sup_left hu))
    have h0 : eval v₂ y₁ = 0 :=
      hv₂0 y₁ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y₁))
    simpa [hv₂1, h0] using h
  have hmin_eq : minSpace (P₁ + y₁ * y₂) =
      Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) ⊔ minSpace P₁ := by
    refine le_antisymm ?_ ?_
    · exact (minSpace_add_le P₁ (y₁ * y₂)).trans
        (sup_le le_sup_right ((minSpace_mul_le hy₁ hy₂).trans le_sup_left))
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      · have hP₁_eq : P₁ = (P₁ + y₁ * y₂) - y₁ * y₂ := by ring
        conv_lhs => rw [hP₁_eq]
        refine (minSpace_sub_le _ _).trans (sup_le le_rfl ?_)
        refine (minSpace_mul_le hy₁ hy₂).trans ?_
        rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have := finiteDimensional_of_le_linearForms hspan_le
  have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hP₁)
  have hdim_pair : Module.finrank ℂ (Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ))) =
    2 := by
    have hr : Set.range ![y₁, y₂] = ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ)) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℂ ({y₁, y₂} : Set (MvPolynomial (Fin n) ℂ))) (minSpace P₁)
  rw [hdisj, finrank_bot, add_zero, ← hmin_eq, hdim_pair] at hdim_add
  refine ⟨?_, hy₁_mem, hy₂_mem⟩
  rw [sRank_eq_rank_quadMatrix hQ2, sRank_eq_rank_quadMatrix hP₁,
    ← finrank_minSpace_eq_rank hQ2, ← finrank_minSpace_eq_rank hP₁, hdim_add]
  omega

/-- Corollary 2.9 (`cla:intersection`, repaired with the necessary nondegeneracy hypothesis
`c ≠ 0 ∧ d ≠ 0`): if `a, b` are linearly independent linear forms, `c, d ≠ 0`, and `ab + cd = ef`,
then `dim(span {a, b} ∩ span {c, d}) ≥ 1`. -/
theorem span_inter_pos_of_mul_add_mul_eq_mul {n : ℕ} {a b c d e f : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n)
    (hc : c ∈ LinearForms n) (hd : d ∈ LinearForms n)
    (he : e ∈ LinearForms n) (hf : f ∈ LinearForms n)
    (hli : LinearIndependent ℂ ![a, b]) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (heq : a * b + c * d = e * f) :
    1 ≤ Module.finrank ℂ
      (Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓
        Submodule.span ℂ ({c, d} : Set (MvPolynomial (Fin n) ℂ)) :
        Submodule ℂ (MvPolynomial (Fin n) ℂ)) := by
  have hle_ab : Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have := finiteDimensional_of_le_linearForms
    (V := Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓
      Submodule.span ℂ ({c, d} : Set (MvPolynomial (Fin n) ℂ)))
    (inf_le_left.trans hle_ab)
  by_contra hlt
  have hbot : Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓
      Submodule.span ℂ ({c, d} : Set (MvPolynomial (Fin n) ℂ)) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hdisj : Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓ minSpace (c * d) = ⊥ := by
    rw [eq_bot_iff]
    exact (inf_le_inf_left _ (minSpace_mul_le hc hd)).trans hbot.le
  have hs := (sRank_add_mul_disjoint (hc.mul hd) ha hb hli hdisj).1
  have hcd_ne : c * d ≠ 0 := mul_ne_zero hc0 hd0
  have hcd_pos : 1 ≤ sRank (c * d) :=
    Nat.pos_of_ne_zero (fun h0 => hcd_ne ((sRank_eq_zero_iff (hc.mul hd)).mp h0))
  have hef_le : sRank (e * f) ≤ 1 := sRank_mul_le_one he hf
  rw [add_comm, heq] at hs
  omega

/-- Compiling counterexample showing Corollary 2.9 (`cla:intersection`) fails without
`c ≠ 0 ∧ d ≠ 0`: for `a = X 0`, `b = X 1`, `c = 0`, `d = X 2`, `e = X 0`, `f = X 1`, we have
`ab + cd = ef` while `span {a, b} ∩ span {c, d} = ⊥`. -/
theorem intersection_counterexample_zero :
    ∃ a b c d e f : MvPolynomial (Fin 3) ℂ,
      a ∈ LinearForms 3 ∧ b ∈ LinearForms 3 ∧ c ∈ LinearForms 3 ∧ d ∈ LinearForms 3 ∧
      e ∈ LinearForms 3 ∧ f ∈ LinearForms 3 ∧
      LinearIndependent ℂ ![a, b] ∧ a * b + c * d = e * f ∧
      Module.finrank ℂ
        (Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin 3) ℂ)) ⊓
          Submodule.span ℂ ({c, d} : Set (MvPolynomial (Fin 3) ℂ)) :
          Submodule ℂ (MvPolynomial (Fin 3) ℂ)) = 0 := by
  refine ⟨X 0, X 1, 0, X 2, X 0, X 1, isHomogeneous_X ℂ 0, isHomogeneous_X ℂ 1, zero_mem _,
    isHomogeneous_X ℂ 2, isHomogeneous_X ℂ 0, isHomogeneous_X ℂ 1, ?_, by ring, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (eval (Pi.single (0 : Fin 3) 1)) hg
    have h1 := congrArg (eval (Pi.single (1 : Fin 3) 1)) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
      map_add, map_mul, MvPolynomial.algebraMap_eq, eval_C, eval_X, map_zero, Pi.single_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  · suffices hbot : Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 3) ℂ)) ⊓
        Submodule.span ℂ ({0, X 2} : Set (MvPolynomial (Fin 3) ℂ)) = ⊥ by
      rw [hbot, finrank_bot]
    rw [eq_bot_iff]
    intro p ⟨hp1, hp2⟩
    rw [Submodule.mem_bot]
    have h1 : p ∈ Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 3) ℂ)) := hp1
    have h2 : p ∈ Submodule.span ℂ ({0, X 2} : Set (MvPolynomial (Fin 3) ℂ)) := hp2
    rw [Submodule.mem_span_pair] at h1 h2
    rcases h1 with ⟨α, β, rfl⟩
    rcases h2 with ⟨γ, δ, hEq⟩
    have hev := congrArg (eval (Pi.single (2 : Fin 3) 1)) hEq
    simp only [Algebra.smul_def, map_add, map_mul, MvPolynomial.algebraMap_eq, eval_C, eval_X,
      mul_zero, zero_add, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one] at hev
    simp [← hEq, hev]

/-- Claim 2.10 (`cla:rank-2-in-V`, repaired with the necessary hypothesis
`LinearIndependent ℂ ![a, b]`): if `{0} ≠ Lin(ab - cd) ⊆ V`, then `span {a, b} ∩ V ≠ {0}`. -/
theorem span_inter_ne_bot_of_minSpace_mul_sub_mul_le {n : ℕ}
    {a b c d : MvPolynomial (Fin n) ℂ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n)
    (hc : c ∈ LinearForms n) (hd : d ∈ LinearForms n) (hV : V ≤ LinearForms n)
    (hli : LinearIndependent ℂ ![a, b])
    (hne : minSpace (a * b - c * d) ≠ ⊥) (hle : minSpace (a * b - c * d) ≤ V) :
    Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓ V ≠ ⊥ := by
  intro hbot
  have hQ2 : (a * b - c * d).IsHomogeneous 2 := (ha.mul hb).sub (hc.mul hd)
  have hQV : a * b - c * d ∈ quadInSubspace V :=
    (mem_quadInSubspace_iff_minSpace_le hV hQ2).mpr hle
  have hQ_ideal : a * b - c * d ∈ idealOf V := by
    obtain ⟨f, g, hf, hg, hrep⟩ := hasQuadRep_sRank hQ2
    have hsp := minimal_rep_span_eq_minSpace hQ2 hf hg hrep
    rw [hrep]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _
      (Ideal.subset_span (hle (hsp ▸ Submodule.subset_span (Or.inl ⟨k, rfl⟩))))
  let a' := restrictPerp V hV a
  let b' := restrictPerp V hV b
  let c' := restrictPerp V hV c
  let d' := restrictPerp V hV d
  have ha' : a' ∈ LinearForms n := restrictPerp_isHomogeneous hV ha
  have hb' : b' ∈ LinearForms n := restrictPerp_isHomogeneous hV hb
  have hc' : c' ∈ LinearForms n := restrictPerp_isHomogeneous hV hc
  have hd' : d' ∈ LinearForms n := restrictPerp_isHomogeneous hV hd
  have hprod_eq : a' * b' = c' * d' := by
    have h0 := (restrictPerp_eq_zero_iff hV _).mpr hQ_ideal
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    exact h0
  have hli' : LinearIndependent ℂ ![a', b'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : g 0 • a + g 1 • b ∈
        Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓ V := by
      refine ⟨add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))), ?_⟩
      have hlin : g 0 • a + g 1 • b ∈ LinearForms n :=
        add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
      change g 0 • a + g 1 • b ∈ V
      rw [← projPerp_eq_zero_iff hV ⟨g 0 • a + g 1 • b, hlin⟩]
      apply Subtype.ext
      rw [← restrictPerp_apply_linear hV hlin, map_add, map_smul, map_smul]
      simpa [Fin.sum_univ_two, a', b'] using hg
    rw [hbot, Submodule.mem_bot] at hcomb
    exact Fintype.linearIndependent_iff.mp hli g (by simpa [Fin.sum_univ_two] using hcomb)
  have ha'0 : a' ≠ 0 := by
    intro h0; exact (Fintype.linearIndependent_iff.mp hli' ![1, 0] (by simp [h0]) 0) |> one_ne_zero
  have hb'0 : b' ≠ 0 := by
    intro h0; exact (Fintype.linearIndependent_iff.mp hli' ![0, 1] (by simp [h0]) 1) |> one_ne_zero
  have ha'_prime : Prime a' :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_mem_linearForms ha' ha'0)
  have ha'_dvd : a' ∣ c' ∨ a' ∣ d' := ha'_prime.dvd_or_dvd ⟨b', hprod_eq.symm⟩
  have hfactor : ∀ {c₀ d₀ : MvPolynomial (Fin n) ℂ},
      c₀ ∈ LinearForms n → d₀ ∈ LinearForms n →
      c₀ * d₀ = c * d → a' ∣ restrictPerp V hV c₀ → False := by
    intro c₀ d₀ hc₀ hd₀ hcd_eq hdvd
    obtain ⟨α, hα⟩ :=
      exists_C_mul_of_dvd_same_deg ha' (restrictPerp_isHomogeneous hV hc₀) ha'0 hdvd
    have hα0 : α ≠ 0 := by
      intro h0
      have hc0 : restrictPerp V hV c₀ = 0 := by simp [hα, h0]
      have hmul0 : a' * b' = 0 := by
        rw [hprod_eq, ← map_mul, ← hcd_eq, map_mul, hc0, zero_mul]
      exact mul_ne_zero ha'0 hb'0 hmul0
    have hd'_eq : restrictPerp V hV d₀ = C α⁻¹ * b' := by
      have h1 : a' * b' = (C α * a') * restrictPerp V hV d₀ := by
        conv_rhs => rw [← hα, ← map_mul, hcd_eq, map_mul]
        exact hprod_eq
      have h2 : a' * (b' - C α * restrictPerp V hV d₀) = 0 := by linear_combination h1
      have h3 : b' = C α * restrictPerp V hV d₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha'0)
      calc restrictPerp V hV d₀ = C α⁻¹ * (C α * restrictPerp V hV d₀) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα0, map_one, one_mul]
        _ = C α⁻¹ * b' := by rw [← h3]
    let v₁ := c₀ - C α * a
    let v₂ := d₀ - C α⁻¹ * b
    have hv₁_mem : v₁ ∈ V := by
      have hlin : v₁ ∈ LinearForms n := sub_mem hc₀ (ha.C_mul α)
      rw [← projPerp_eq_zero_iff hV ⟨v₁, hlin⟩]
      apply Subtype.ext
      rw [← restrictPerp_apply_linear hV hlin, map_sub, map_mul,
        show restrictPerp V hV (C α) = C α from (restrictPerp V hV).commutes α]
      simp [hα, a']
    have hv₂_mem : v₂ ∈ V := by
      have hlin : v₂ ∈ LinearForms n := sub_mem hd₀ (hb.C_mul α⁻¹)
      rw [← projPerp_eq_zero_iff hV ⟨v₂, hlin⟩]
      apply Subtype.ext
      rw [← restrictPerp_apply_linear hV hlin, map_sub, map_mul,
        show restrictPerp V hV (C α⁻¹) = C α⁻¹ from (restrictPerp V hV).commutes α⁻¹]
      simp [hd'_eq, b']
    have hR : C α * a * v₂ + C α⁻¹ * b * v₁ = -(a * b - c * d) - v₁ * v₂ := by
      have hcd1 : c₀ * d₀ = (C α * a + v₁) * (C α⁻¹ * b + v₂) := by
        simp [v₁, v₂]
      have hinv : (C α : MvPolynomial (Fin n) ℂ) * C α⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hα0, map_one]
      rw [← hcd_eq, hcd1]
      calc C α * a * v₂ + C α⁻¹ * b * v₁
          = -(a * b - ((C α * C α⁻¹) * (a * b) + C α * a * v₂ + C α⁻¹ * b * v₁ + v₁ * v₂)) -
              v₁ * v₂ := by rw [hinv]; ring
        _ = -(a * b - (C α * a + v₁) * (C α⁻¹ * b + v₂)) - v₁ * v₂ := by ring
    let R := C α * a * v₂ + C α⁻¹ * b * v₁
    have hR2 : R.IsHomogeneous 2 :=
      ((ha.C_mul α).mul (hV hv₂_mem)).add ((hb.C_mul α⁻¹).mul (hV hv₁_mem))
    have hR_min : minSpace R ≤ V := by
      rw [show R = -(a * b - c * d) - v₁ * v₂ from hR]
      refine (minSpace_sub_le _ _).trans (sup_le (by rw [minSpace_neg]; exact hle) ?_)
      refine (minSpace_mul_le (hV hv₁_mem) (hV hv₂_mem)).trans ?_
      rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    have hdirR : ∀ x : Fin n → ℂ, eval x a = 0 → eval x b = 0 →
        (α * eval x v₂) • a + (α⁻¹ * eval x v₁) • b ∈ minSpace R := by
      intro x hxa hxb
      have hmem : ∑ i : Fin n, x i • pderiv i R ∈ minSpace R :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have heq : ∑ i : Fin n, x i • pderiv i R =
          (α * eval x v₂) • a + (α⁻¹ * eval x v₁) • b := by
        simp only [R, map_add, mul_assoc, pderiv_mul, pderiv_C, zero_mul, zero_add,
          pderiv_linearForm ha, pderiv_linearForm hb, pderiv_linearForm (hV hv₁_mem),
          pderiv_linearForm (hV hv₂_mem), mul_add, smul_add, Finset.sum_add_distrib]
        have hsum_lin : ∀ (u w : MvPolynomial (Fin n) ℂ), u ∈ LinearForms n →
            ∑ i : Fin n, x i • (C (linearVec u i) * w) = eval x u • w := fun u w hu => by
          rw [eval_linearForm hu x, dotProduct, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [C_mul', smul_smul, mul_comm]
        have h1 : ∑ i : Fin n, x i • (C α * (C (linearVec a i) * v₂)) = 0 := by
          have : ∀ i, x i • (C α * (C (linearVec a i) * v₂)) =
              C α * (x i • (C (linearVec a i) * v₂)) := fun i => by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          simp_rw [this, ← Finset.mul_sum, hsum_lin a v₂ ha, hxa, zero_smul, mul_zero]
        have h2 : ∑ i : Fin n, x i • (C α * (a * C (linearVec v₂ i))) = (α * eval x v₂) • a := by
          have : ∀ i, x i • (C α * (a * C (linearVec v₂ i))) =
              C α * (x i • (C (linearVec v₂ i) * a)) := fun i => by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          simp_rw [this, ← Finset.mul_sum, hsum_lin v₂ a (hV hv₂_mem), C_mul', smul_smul]
        have h3 : ∑ i : Fin n, x i • (C α⁻¹ * (C (linearVec b i) * v₁)) = 0 := by
          have : ∀ i, x i • (C α⁻¹ * (C (linearVec b i) * v₁)) =
              C α⁻¹ * (x i • (C (linearVec b i) * v₁)) := fun i => by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          simp_rw [this, ← Finset.mul_sum, hsum_lin b v₁ hb, hxb, zero_smul, mul_zero]
        have h4 : ∑ i : Fin n, x i • (C α⁻¹ * (b * C (linearVec v₁ i))) =
            (α⁻¹ * eval x v₁) • b := by
          have : ∀ i, x i • (C α⁻¹ * (b * C (linearVec v₁ i))) =
              C α⁻¹ * (x i • (C (linearVec v₁ i) * b)) := fun i => by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          simp_rw [this, ← Finset.mul_sum, hsum_lin v₁ b (hV hv₁_mem), C_mul', smul_smul]
        rw [h1, h2, h3, h4, zero_add, zero_add]
      rwa [← heq]
    have hv₂0 : v₂ = 0 := by
      by_contra hv₂ne
      have hv₂not : v₂ ∉ Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) := fun hmem =>
        hv₂ne ((Submodule.mem_bot ℂ).mp (hbot ▸ ⟨hmem, hv₂_mem⟩))
      have hspan_le : Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ≤ LinearForms n := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      obtain ⟨x, hx0, hx1⟩ := exists_eval_eq_one_and_zero_on hspan_le (hV hv₂_mem) hv₂not
      have hmemV : (α * eval x v₂) • a + (α⁻¹ * eval x v₁) • b ∈
          Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓ V :=
        ⟨add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))),
          hR_min (hdirR x (hx0 a (Submodule.subset_span (Set.mem_insert _ _)))
            (hx0 b (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))⟩
      rw [hbot, Submodule.mem_bot, hx1, mul_one] at hmemV
      have hc0 := Fintype.linearIndependent_iff.mp hli ![α, α⁻¹ * eval x v₁]
        (by simpa [Fin.sum_univ_two] using hmemV) 0
      exact hα0 (by simpa using hc0)
    have hv₁0 : v₁ = 0 := by
      by_contra hv₁ne
      have hv₁not : v₁ ∉ Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) := fun hmem =>
        hv₁ne ((Submodule.mem_bot ℂ).mp (hbot ▸ ⟨hmem, hv₁_mem⟩))
      have hspan_le : Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ≤ LinearForms n := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      obtain ⟨x, hx0, hx1⟩ := exists_eval_eq_one_and_zero_on hspan_le (hV hv₁_mem) hv₁not
      have hmemV : (α * eval x v₂) • a + (α⁻¹ * eval x v₁) • b ∈
          Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) ⊓ V :=
        ⟨add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))),
          hR_min (hdirR x (hx0 a (Submodule.subset_span (Set.mem_insert _ _)))
            (hx0 b (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))⟩
      rw [hbot, Submodule.mem_bot, hx1, mul_one] at hmemV
      have hc1 := Fintype.linearIndependent_iff.mp hli ![α * eval x v₂, α⁻¹]
        (by simpa [Fin.sum_univ_two] using hmemV) 1
      exact inv_ne_zero hα0 (by simpa using hc1)
    have hzero : a * b - c * d = 0 := by
      rw [hv₁0, hv₂0, mul_zero, mul_zero, add_zero, zero_mul, sub_zero] at hR
      exact neg_eq_zero.mp hR.symm
    exact hne (by rw [hzero, minSpace_zero])
  rcases ha'_dvd with h | h
  · exact hfactor hc hd rfl h
  · exact hfactor hd hc (mul_comm d c) h

/-- Compiling counterexample showing Claim 2.10 (`cla:rank-2-in-V`) fails when `a, b` are linearly
dependent: for `a = b = X 1`, `c = X 1 + X 0`, `d = X 1 - X 0`, `V = span {X 0}`, we have
`ab - cd = X 0 ^ 2`, so `{0} ≠ Lin(ab - cd) ⊆ V`, yet `span {a, b} ∩ V = ⊥`. -/
theorem rank_two_in_V_counterexample_dep :
    ∃ (a b c d : MvPolynomial (Fin 2) ℂ) (V : Submodule ℂ (MvPolynomial (Fin 2) ℂ)),
      a ∈ LinearForms 2 ∧ b ∈ LinearForms 2 ∧ c ∈ LinearForms 2 ∧ d ∈ LinearForms 2 ∧
      V ≤ LinearForms 2 ∧ minSpace (a * b - c * d) ≠ ⊥ ∧ minSpace (a * b - c * d) ≤ V ∧
      Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin 2) ℂ)) ⊓ V = ⊥ := by
  let a : MvPolynomial (Fin 2) ℂ := X 1
  let b : MvPolynomial (Fin 2) ℂ := X 1
  let c : MvPolynomial (Fin 2) ℂ := X 1 + X 0
  let d : MvPolynomial (Fin 2) ℂ := X 1 - X 0
  let V : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := Submodule.span ℂ {X 0}
  have heq : a * b - c * d = X 0 ^ 2 := by simp only [a, b, c, d]; ring
  refine ⟨a, b, c, d, V, isHomogeneous_X ℂ 1, isHomogeneous_X ℂ 1,
    add_mem (isHomogeneous_X ℂ 1) (isHomogeneous_X ℂ 0),
    sub_mem (isHomogeneous_X ℂ 1) (isHomogeneous_X ℂ 0),
    (Submodule.span_singleton_le_iff_mem _ _).mpr (isHomogeneous_X ℂ 0), ?_, ?_, ?_⟩
  · have hX02 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
      simpa [pow_two] using (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (0 : Fin 2))
    rw [heq, ne_eq, minSpace_eq_bot_iff hX02]
    exact pow_ne_zero 2 (X_ne_zero 0)
  · rw [heq, pow_two]
    refine (minSpace_mul_le (isHomogeneous_X ℂ 0) (isHomogeneous_X ℂ 0)).trans ?_
    simp [V]
  · rw [eq_bot_iff]
    intro p ⟨hp1, hp2⟩
    rw [Submodule.mem_bot]
    have hp1' : p ∈ Submodule.span ℂ ({X 1} : Set (MvPolynomial (Fin 2) ℂ)) := by
      simpa [a, b] using hp1
    have hp2' : p ∈ V := hp2
    rw [Submodule.mem_span_singleton] at hp1' hp2'
    rcases hp1' with ⟨α, rfl⟩
    rcases hp2' with ⟨β, hβ⟩
    have h1 := congrArg (eval (Pi.single (1 : Fin 2) 1)) hβ
    simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C, eval_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one] at h1
    simp [← h1]

/-- Claim 2.12 (`cla:lin-rank-r-U`): for any two quadratic polynomials `Q, Q'`, subspace
`U ≤ LinearForms n`, and `r : ℕ`, there exists `V ≤ LinearForms n` with `dim(V) ≤ 8r` such that
every `α Q + β Q' + P` (`P ∈ ℂ[U]_2`) of `rank_s ≤ r` has `Lin(α Q + β Q' + P) ⊆ V + U`. -/
theorem exists_subspace_minSpace_le_of_sRank_le_add_quad {n : ℕ}
    {Q Q' : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) (hQ' : Q'.IsHomogeneous 2)
    {U : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hU : U ≤ LinearForms n) (r : ℕ) :
    ∃ V : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      V ≤ LinearForms n ∧ Module.finrank ℂ V ≤ 8 * r ∧
      ∀ (α β : ℂ) (P : MvPolynomial (Fin n) ℂ), P ∈ quadInSubspace U →
        sRank (α • Q + β • Q' + P) ≤ r → minSpace (α • Q + β • Q' + P) ≤ V ⊔ U := by
  by_cases hboth : (∃ T ∈ quadInSubspace U, sRank (Q - T) ≤ 2 * r) ∧
      (∃ T' ∈ quadInSubspace U, sRank (Q' - T') ≤ 2 * r)
  · rcases hboth with ⟨⟨T, hTU, hQT⟩, ⟨T', hT'U, hQ'T'⟩⟩
    let V := minSpace (Q - T) ⊔ minSpace (Q' - T')
    have hQT2 : (Q - T).IsHomogeneous 2 := hQ.sub hTU.2
    have hQ'T'2 : (Q' - T').IsHomogeneous 2 := hQ'.sub hT'U.2
    have hV_le : V ≤ LinearForms n :=
      sup_le (minSpace_le_linearForms hQT2) (minSpace_le_linearForms hQ'T'2)
    have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hQT2)
    have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hQ'T'2)
    refine ⟨V, hV_le, ?_, fun α β P hPU _ => ?_⟩
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (minSpace (Q - T)) (minSpace (Q' - T'))
      change Module.finrank ℂ V + _ = _ at h1
      have h2 := finrank_minSpace_le_two_mul_sRank hQT2
      have h3 := finrank_minSpace_le_two_mul_sRank hQ'T'2
      omega
    · have hdecomp : α • Q + β • Q' + P =
          α • (Q - T) + β • (Q' - T') + (α • T + β • T' + P) := by
        simp only [smul_sub]; ring
      rw [hdecomp]
      have hU2 : (α • T + β • T' + P) ∈ quadInSubspace U :=
        add_mem (add_mem (Submodule.smul_mem _ _ hTU) (Submodule.smul_mem _ _ hT'U)) hPU
      have hminU : minSpace (α • T + β • T' + P) ≤ U :=
        (mem_quadInSubspace_iff_minSpace_le hU hU2.2).mp hU2
      have hα : minSpace (α • (Q - T)) ≤ minSpace (Q - T) := by
        by_cases h : α = 0
        · simp [h, minSpace_zero]
        · rw [minSpace_smul h]
      have hβ : minSpace (β • (Q' - T')) ≤ minSpace (Q' - T') := by
        by_cases h : β = 0
        · simp [h, minSpace_zero]
        · rw [minSpace_smul h]
      exact (minSpace_add_le _ _).trans (sup_le ((minSpace_add_le _ _).trans
        (sup_le (hα.trans (le_sup_left.trans le_sup_left))
          (hβ.trans (le_sup_right.trans le_sup_left)))) (hminU.trans le_sup_right))
  · have hcase : ∀ (Q₁ Q₂ : MvPolynomial (Fin n) ℂ),
        Q₁.IsHomogeneous 2 → Q₂.IsHomogeneous 2 →
        (∀ T ∈ quadInSubspace U, 2 * r < sRank (Q₁ - T)) →
        ∃ V : Submodule ℂ (MvPolynomial (Fin n) ℂ),
          V ≤ LinearForms n ∧ Module.finrank ℂ V ≤ 8 * r ∧
          ∀ (α β : ℂ) (P : MvPolynomial (Fin n) ℂ), P ∈ quadInSubspace U →
            sRank (α • Q₁ + β • Q₂ + P) ≤ r → minSpace (α • Q₁ + β • Q₂ + P) ≤ V ⊔ U := by
      intro Q₁ Q₂ hQ₁ hQ₂ hfar
      by_cases hex : ∃ (α₁ β₁ : ℂ) (P₁ : MvPolynomial (Fin n) ℂ),
          P₁ ∈ quadInSubspace U ∧ sRank (α₁ • Q₁ + β₁ • Q₂ + P₁) ≤ r ∧ (α₁ ≠ 0 ∨ β₁ ≠ 0)
      · rcases hex with ⟨α₁, β₁, P₁, hP₁U, hA₁r, hne₁⟩
        let A₁ := α₁ • Q₁ + β₁ • Q₂ + P₁
        have hA₁2 : A₁.IsHomogeneous 2 :=
          ((Submodule.smul_mem (QuadForms n) _ hQ₁).add
            (Submodule.smul_mem (QuadForms n) _ hQ₂)).add hP₁U.2
        refine ⟨minSpace A₁, minSpace_le_linearForms hA₁2, ?_, fun α₂ β₂ P₂ hP₂U hA₂r => ?_⟩
        · change sRank A₁ ≤ r at hA₁r
          have := finrank_minSpace_le_two_mul_sRank hA₁2; omega
        · by_cases hdet : α₁ * β₂ - β₁ * α₂ = 0
          · rcases hne₁ with hα₁ | hβ₁
            · let c := α₂ / α₁
              have hβ₂ : β₂ = c * β₁ := by
                dsimp [c]; field_simp [hα₁]; linear_combination hdet
              have hα₂ : α₂ = c * α₁ := by dsimp [c]; field_simp [hα₁]
              have heq : α₂ • Q₁ + β₂ • Q₂ + P₂ = c • A₁ + (P₂ - c • P₁) := by
                simp only [A₁, hα₂, hβ₂, smul_add, smul_smul]; ring
              rw [heq]
              have hU2 : P₂ - c • P₁ ∈ quadInSubspace U :=
                sub_mem hP₂U (Submodule.smul_mem _ _ hP₁U)
              have hcA : minSpace (c • A₁) ≤ minSpace A₁ := by
                by_cases hc0 : c = 0
                · simp [hc0, minSpace_zero]
                · rw [minSpace_smul hc0]
              exact (minSpace_add_le _ _).trans (sup_le (hcA.trans le_sup_left)
                (((mem_quadInSubspace_iff_minSpace_le hU hU2.2).mp hU2).trans le_sup_right))
            · let c := β₂ / β₁
              have hα₂ : α₂ = c * α₁ := by
                dsimp [c]; field_simp [hβ₁]; linear_combination -hdet
              have hβ₂ : β₂ = c * β₁ := by dsimp [c]; field_simp [hβ₁]
              have heq : α₂ • Q₁ + β₂ • Q₂ + P₂ = c • A₁ + (P₂ - c • P₁) := by
                simp only [A₁, hα₂, hβ₂, smul_add, smul_smul]; ring
              rw [heq]
              have hU2 : P₂ - c • P₁ ∈ quadInSubspace U :=
                sub_mem hP₂U (Submodule.smul_mem _ _ hP₁U)
              have hcA : minSpace (c • A₁) ≤ minSpace A₁ := by
                by_cases hc0 : c = 0
                · simp [hc0, minSpace_zero]
                · rw [minSpace_smul hc0]
              exact (minSpace_add_le _ _).trans (sup_le (hcA.trans le_sup_left)
                (((mem_quadInSubspace_iff_minSpace_le hU hU2.2).mp hU2).trans le_sup_right))
          · exfalso
            let det := α₁ * β₂ - β₁ * α₂
            let A₂ := α₂ • Q₁ + β₂ • Q₂ + P₂
            have hA₂2 : A₂.IsHomogeneous 2 :=
              ((Submodule.smul_mem (QuadForms n) _ hQ₁).add
                (Submodule.smul_mem (QuadForms n) _ hQ₂)).add hP₂U.2
            let T := -((β₂ / det) • P₁ - (β₁ / det) • P₂)
            have hTU : T ∈ quadInSubspace U :=
              neg_mem (sub_mem (Submodule.smul_mem _ _ hP₁U) (Submodule.smul_mem _ _ hP₂U))
            have hQT : Q₁ - T = (β₂ / det) • A₁ + (-(β₁ / det)) • A₂ := by
              have hdet0 : det ≠ 0 := hdet
              have h1 : (β₂ / det) * α₁ + (-(β₁ / det)) * α₂ = 1 := by
                calc (β₂ / det) * α₁ + (-(β₁ / det)) * α₂
                    = (α₁ * β₂ - β₁ * α₂) / det := by ring
                  _ = det / det := rfl
                  _ = 1 := div_self hdet0
              have h2 : (β₂ / det) * β₁ + (-(β₁ / det)) * β₂ = 0 := by ring
              calc Q₁ - T
                  = ((β₂ / det) * α₁ + (-(β₁ / det)) * α₂) • Q₁ +
                      ((β₂ / det) * β₁ + (-(β₁ / det)) * β₂) • Q₂ - T := by
                    rw [h1, h2, one_smul, zero_smul, add_zero]
                _ = (β₂ / det) • A₁ + (-(β₁ / det)) • A₂ := by
                    simp only [T, A₁, A₂]; module
            have hs1 : sRank ((β₂ / det) • A₁) ≤ r := by
              by_cases h0 : β₂ / det = 0
              · rw [h0, zero_smul, (sRank_eq_zero_iff (zero_mem (QuadForms n))).mpr rfl]
                omega
              · rw [sRank_smul h0 hA₁2]; exact hA₁r
            have hs2 : sRank ((-(β₁ / det)) • A₂) ≤ r := by
              by_cases h0 : -(β₁ / det) = 0
              · rw [h0, zero_smul, (sRank_eq_zero_iff (zero_mem (QuadForms n))).mpr rfl]
                omega
              · rw [sRank_smul h0 hA₂2]; exact hA₂r
            have hle2r : sRank (Q₁ - T) ≤ 2 * r := by
              rw [hQT]
              calc sRank ((β₂ / det) • A₁ + (-(β₁ / det)) • A₂)
                  ≤ sRank ((β₂ / det) • A₁) + sRank ((-(β₁ / det)) • A₂) :=
                    sRank_add_le (Submodule.smul_mem (QuadForms n) _ hA₁2)
                      (Submodule.smul_mem (QuadForms n) _ hA₂2)
                _ ≤ r + r := Nat.add_le_add hs1 hs2
                _ = 2 * r := by omega
            have := hfar T hTU
            omega
      · refine ⟨⊥, bot_le, by simp, fun α β P hPU hr => ?_⟩
        push Not at hex
        by_cases h0 : α = 0 ∧ β = 0
        · rcases h0 with ⟨rfl, rfl⟩
          simp only [zero_smul, add_zero, zero_add]
          exact ((mem_quadInSubspace_iff_minSpace_le hU hPU.2).mp hPU).trans le_sup_right
        · exfalso
          exact h0 (hex α β P hPU hr)
    rw [not_and_or] at hboth
    rcases hboth with h1 | h2
    · push Not at h1
      exact hcase Q Q' hQ hQ' h1
    · push Not at h2
      obtain ⟨V, hVle, hVdim, hVprop⟩ := hcase Q' Q hQ' hQ h2
      refine ⟨V, hVle, hVdim, fun α β P hPU hr => ?_⟩
      simpa [add_comm (α • Q)] using hVprop β α P hPU (by simpa [add_comm (β • Q')] using hr)

/-- Claim 2.13 (`cla:lin-rank-r`): specialization of Claim 2.12 to `U = ⊥`. -/
theorem exists_subspace_minSpace_le_of_sRank_le {n : ℕ}
    {Q Q' : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) (hQ' : Q'.IsHomogeneous 2) (r : ℕ) :
    ∃ V : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      V ≤ LinearForms n ∧ Module.finrank ℂ V ≤ 8 * r ∧
      ∀ (α β : ℂ), sRank (α • Q + β • Q') ≤ r → minSpace (α • Q + β • Q') ≤ V := by
  obtain ⟨V, hVle, hVdim, hVprop⟩ :=
    exists_subspace_minSpace_le_of_sRank_le_add_quad hQ hQ' (U := ⊥) bot_le r
  refine ⟨V, hVle, hVdim, fun α β hr => ?_⟩
  have h := hVprop α β 0 (zero_mem _) (by simpa using hr)
  simpa using h

/-- Claim 2.14 (`cla:case-rk1-gen`, generalized to arbitrary `b`): if `P` is a homogeneous
irreducible quadratic, `a` is a linear form, and `∏_{i ∈ s} T_i ∈ √⟨P, ab⟩` (for homogeneous
quadratic `T_i`), then either `rank_s(P) = 2` and `a ∈ Lin(P)`, or some `i ∈ s` satisfies
`T_i = α P + a c` for `α ∈ ℂ` and a linear form `c`. -/
theorem case_rk1_gen {n : ℕ} {ι : Type*} (s : Finset ι)
    {P a b : MvPolynomial (Fin n) ℂ} {T : ι → MvPolynomial (Fin n) ℂ}
    (hP2 : P.IsHomogeneous 2) (hPirr : Irreducible P)
    (ha : a ∈ LinearForms n)
    (hT2 : ∀ i ∈ s, (T i).IsHomogeneous 2)
    (hrad : ∏ i ∈ s, T i ∈ (Ideal.span ({P, a * b} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    (sRank P = 2 ∧ a ∈ minSpace P) ∨
      ∃ i ∈ s, ∃ (α : ℂ) (c : MvPolynomial (Fin n) ℂ),
        c ∈ LinearForms n ∧ T i = α • P + a * c := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    have hPprime : (Ideal.span ({P} : Set (MvPolynomial (Fin n) ℂ))).IsPrime :=
      isPrime_ideal_span_irreducible hPirr
    have hrad' : ∏ i ∈ s, T i ∈ Ideal.span ({P} : Set (MvPolynomial (Fin n) ℂ)) := by
      have hle : Ideal.span ({P, (0 : MvPolynomial (Fin n) ℂ) * b} : Set _) ≤ Ideal.span {P} := by
        rw [Ideal.span_le]; rintro _ (rfl | rfl)
        · exact Ideal.subset_span rfl
        · simp
      rw [← hPprime.radical]
      exact Ideal.radical_mono hle hrad
    obtain ⟨i, his, hiP⟩ : ∃ i ∈ s, T i ∈ Ideal.span ({P} : Set (MvPolynomial (Fin n) ℂ)) := by
      have hprod_prime : ∀ t : Finset ι,
          ∏ i ∈ t, T i ∈ Ideal.span ({P} : Set (MvPolynomial (Fin n) ℂ)) →
          ∃ i ∈ t, T i ∈ Ideal.span ({P} : Set (MvPolynomial (Fin n) ℂ)) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro h; simp only [Finset.prod_empty] at h; exact absurd h hPprime.one_notMem
        | insert j t hj ih =>
          intro h
          rw [Finset.prod_insert hj] at h
          rcases hPprime.mem_or_mem h with hjP | htP
          · exact ⟨j, mem_insert_self j t, hjP⟩
          · obtain ⟨i, hi, hiP⟩ := ih htP
            exact ⟨i, mem_insert_of_mem hi, hiP⟩
      exact hprod_prime s hrad'
    rw [Ideal.mem_span_singleton] at hiP
    obtain ⟨α, hα⟩ := exists_C_mul_of_dvd_same_deg hP2 (hT2 i his) hPirr.ne_zero hiP
    exact Or.inr ⟨i, his, α, 0, zero_mem _, by rw [hα, C_mul', mul_zero, add_zero]⟩
  · let Va : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ {a}
    have hVa : Va ≤ LinearForms n := (Submodule.span_singleton_le_iff_mem _ _).mpr ha
    have hdimVa : Module.finrank ℂ Va = 1 := finrank_span_singleton ha0
    let Pa := restrictPerp Va hVa P
    have hPa2 : Pa.IsHomogeneous 2 := restrictPerp_isHomogeneous hVa hP2
    have hP_ge2 : 2 ≤ sRank P := (irreducible_iff_two_le_sRank hP2).mp hPirr
    by_cases hPa_irr : Irreducible Pa
    · right
      have hPa_prime : (Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ))).IsPrime :=
        isPrime_ideal_span_irreducible hPa_irr
      have hmap_rad : ∏ i ∈ s, restrictPerp Va hVa (T i) ∈
          (Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ))) := by
        rcases hrad with ⟨k, hk⟩
        have hmem_k : (∏ i ∈ s, restrictPerp Va hVa (T i)) ^ k ∈
            Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ)) := by
          have hsub : Ideal.map (restrictPerp Va hVa).toRingHom
              (Ideal.span ({P, a * b} : Set (MvPolynomial (Fin n) ℂ))) ≤
              Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ)) := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨q, hq, rfl⟩
            rcases hq with rfl | rfl
            · exact Ideal.subset_span rfl
            · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
                (restrictPerp_eq_zero_iff hVa a).mpr
                  (Ideal.subset_span (Submodule.mem_span_singleton_self a)),
                zero_mul]
              exact zero_mem _
          have h1 : restrictPerp Va hVa ((∏ i ∈ s, T i) ^ k) ∈
              Ideal.map (restrictPerp Va hVa).toRingHom
                (Ideal.span ({P, a * b} : Set (MvPolynomial (Fin n) ℂ))) :=
            Ideal.mem_map_of_mem _ hk
          simpa [map_pow, map_prod] using hsub h1
        exact hPa_prime.mem_of_pow_mem k hmem_k
      obtain ⟨i, his, hiPa⟩ : ∃ i ∈ s, restrictPerp Va hVa (T i) ∈
          Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ)) := by
        have hprod_prime : ∀ t : Finset ι,
            ∏ i ∈ t, restrictPerp Va hVa (T i) ∈
              Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ)) →
            ∃ i ∈ t, restrictPerp Va hVa (T i) ∈
              Ideal.span ({Pa} : Set (MvPolynomial (Fin n) ℂ)) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro h; simp only [Finset.prod_empty] at h; exact absurd h hPa_prime.one_notMem
          | insert j t hj ih =>
            intro h
            rw [Finset.prod_insert hj] at h
            rcases hPa_prime.mem_or_mem h with hjP | htP
            · exact ⟨j, mem_insert_self j t, hjP⟩
            · obtain ⟨i, hi, hiP⟩ := ih htP
              exact ⟨i, mem_insert_of_mem hi, hiP⟩
        exact hprod_prime s hmap_rad
      rw [Ideal.mem_span_singleton] at hiPa
      obtain ⟨α, hα_C⟩ := exists_C_mul_of_dvd_same_deg hPa2
        (restrictPerp_isHomogeneous hVa (hT2 i his)) hPa_irr.ne_zero hiPa
      have hα : restrictPerp Va hVa (T i) = α • Pa := by rw [hα_C, C_mul']
      have hdiff_mem : T i - α • P ∈ idealOf Va := by
        rw [← restrictPerp_eq_zero_iff hVa, map_sub, map_smul, hα, sub_self]
      have hdiff2 : (T i - α • P).IsHomogeneous 2 :=
        (hT2 i his).sub (Submodule.smul_mem (QuadForms n) _ hP2)
      let bVa : Module.Basis (Fin (Module.finrank ℂ Va)) ℂ Va :=
        Module.finBasisOfFinrankEq ℂ Va rfl
      obtain ⟨c, hc, hrep⟩ := exists_quad_eq_sum_basis_mul hVa bVa hdiff2 hdiff_mem
      have hmem0 : (bVa ⟨0, by omega⟩).1 ∈ Va := (bVa ⟨0, by omega⟩).2
      rcases Submodule.mem_span_singleton.mp hmem0 with ⟨μ, hμ⟩
      refine ⟨i, his, α, μ • c ⟨0, by omega⟩, Submodule.smul_mem _ _ (hc _), ?_⟩
      have hsum1 : ∑ k : Fin (Module.finrank ℂ Va), (bVa k).1 * c k =
          (bVa ⟨0, by omega⟩).1 * c ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro k _ hk; exfalso; apply hk; apply Fin.ext; dsimp; omega
        · intro h; exact absurd (mem_univ _) h
      rw [hsum1, ← hμ, smul_mul_assoc, ← mul_smul_comm] at hrep
      linear_combination hrep
    · left
      have hPa_le1 : sRank Pa ≤ 1 := by
        have := (irreducible_iff_two_le_sRank hPa2).not.mp hPa_irr
        omega
      have hge := sRank_restrictPerp_ge hP2 hVa
      rw [hdimVa] at hge
      change sRank P ≤ sRank Pa + 1 at hge
      have hsP2 : sRank P = 2 := by omega
      refine ⟨hsP2, ?_⟩
      by_contra ha_not
      have hdimP3 : 3 ≤ Module.finrank ℂ (minSpace P) := by
        rw [finrank_minSpace_eq_rank hP2]
        have := sRank_eq_rank_quadMatrix hP2
        omega
      have hPa_dim : Module.finrank ℂ (minSpace Pa) ≤ 2 := by
        have := finrank_minSpace_le_two_mul_sRank hPa2; omega
      obtain ⟨r, y, hr, hy_lin, hy_li, hP_eq⟩ := exists_sum_squares_of_quad hP2
      have hr3 : 3 ≤ r := by
        rw [hr, ← finrank_minSpace_eq_rank hP2]; exact hdimP3
      have hsp_y : minSpace P = Submodule.span ℂ (Set.range y) := by
        have hsy_le : Submodule.span ℂ (Set.range y) ≤ LinearForms n := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hy_lin k
        have := finiteDimensional_of_le_linearForms hsy_le
        have hle := minSpace_le_span_of_rep (a := y) (b := y) hy_lin hy_lin
          (by simpa [pow_two] using hP_eq)
        rw [Set.union_self] at hle
        refine Submodule.eq_of_le_of_finrank_eq hle ?_
        rw [finrank_span_eq_card hy_li, Fintype.card_fin, hr, ← finrank_minSpace_eq_rank hP2]
      have hy'_li : LinearIndependent ℂ (fun k : Fin r => restrictPerp Va hVa (y k)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hlin : (∑ k : Fin r, g k • y k) ∈ LinearForms n :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hy_lin k)
        have hker : (∑ k : Fin r, g k • y k) ∈ Va := by
          rw [← projPerp_eq_zero_iff hVa ⟨_, hlin⟩]
          apply Subtype.ext
          rw [← restrictPerp_apply_linear hVa hlin, map_sum]
          simpa [map_smul] using hg
        rcases Submodule.mem_span_singleton.mp hker with ⟨μ, hμ⟩
        have hμ0 : μ = 0 := by
          by_contra hne
          apply ha_not
          rw [hsp_y]
          have ha_eq : a = μ⁻¹ • ∑ k : Fin r, g k • y k := by
            rw [← hμ, inv_smul_smul₀ hne]
          rw [ha_eq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        rw [hμ0, zero_smul] at hμ
        exact Fintype.linearIndependent_iff.mp hy_li g hμ.symm
      have hPa_sum : Pa = ∑ k : Fin r, (restrictPerp Va hVa (y k)) ^ 2 := by
        simp only [Pa, hP_eq, map_sum, map_pow]
      have hy'_mem : ∀ k : Fin r, restrictPerp Va hVa (y k) ∈ minSpace Pa := by
        intro k
        let y' : Fin r → MvPolynomial (Fin n) ℂ := fun j => restrictPerp Va hVa (y j)
        have hy'_lin : ∀ j, y' j ∈ LinearForms n := fun j =>
          restrictPerp_isHomogeneous hVa (hy_lin j)
        let U' : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
          Submodule.span ℂ (y' '' ({k}ᶜ : Set (Fin r)))
        have hU'_le : U' ≤ LinearForms n := by
          rw [Submodule.span_le]; rintro _ ⟨j, _, rfl⟩; exact hy'_lin j
        have hy'k_not : y' k ∉ U' := by
          intro hmem
          exact hy'_li.notMem_span_image (s := ({k}ᶜ : Set (Fin r))) (x := k) (by simp) hmem
        obtain ⟨v, hv0, hv1⟩ := exists_eval_eq_one_and_zero_on hU'_le (hy'_lin k) hy'k_not
        have hcomb : ∑ i : Fin n, v i • pderiv i Pa = (2 : ℂ) • y' k := by
          change Pa = ∑ j : Fin r, y' j ^ 2 at hPa_sum
          rw [hPa_sum]
          simp only [map_sum, pderiv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, Finset.smul_sum]
          rw [Finset.sum_comm, Finset.sum_eq_single k]
          · have h1 : ∀ i, v i • (2 * y' k * pderiv i (y' k)) =
                (2 * (linearVec (y' k) i * v i)) • y' k := fun i => by
              rw [pderiv_linearForm (hy'_lin k) i, ← C_mul', ← C_mul']
              simp only [map_mul, map_ofNat]; ring
            simp_rw [h1, ← Finset.sum_smul, ← Finset.mul_sum]
            rw [← dotProduct, ← eval_linearForm (hy'_lin k) v, hv1, mul_one]
          · intro j _ hjk
            have h1 : ∀ i, v i • (2 * y' j * pderiv i (y' j)) =
                (2 * (linearVec (y' j) i * v i)) • y' j := fun i => by
              rw [pderiv_linearForm (hy'_lin j) i, ← C_mul', ← C_mul']
              simp only [map_mul, map_ofNat]; ring
            simp_rw [h1, ← Finset.sum_smul, ← Finset.mul_sum]
            rw [← dotProduct, ← eval_linearForm (hy'_lin j) v,
              hv0 (y' j) (Submodule.subset_span ⟨j, hjk, rfl⟩), mul_zero, zero_smul]
          · intro h; exact absurd (mem_univ k) h
        have h2mem : (2 : ℂ) • y' k ∈ minSpace Pa := by
          rw [← hcomb]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        change y' k ∈ minSpace Pa
        have : y' k = (2 : ℂ)⁻¹ • ((2 : ℂ) • y' k) := (inv_smul_smul₀ two_ne_zero _).symm
        rw [this]
        exact Submodule.smul_mem _ _ h2mem
      have hle_sp : Submodule.span ℂ (Set.range fun k : Fin r => restrictPerp Va hVa (y k)) ≤
          minSpace Pa := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hy'_mem k
      have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hPa2)
      have hdim_ge : r ≤ Module.finrank ℂ (minSpace Pa) := by
        calc r = Module.finrank ℂ
              (Submodule.span ℂ (Set.range fun k : Fin r => restrictPerp Va hVa (y k))) := by
              rw [finrank_span_eq_card hy'_li, Fintype.card_fin]
          _ ≤ Module.finrank ℂ (minSpace Pa) := Submodule.finrank_mono hle_sp
      omega


end Papers.arxiv_2202_04932

end
