module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.RadicalStructure

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Corollaries of Theorem 3.8 and Coordinate-Change Infrastructure (`alg-geom.tex`, §3.2)

Corollaries of Theorem 3.8 (`radical_structure_quadForms`) and coordinate-change / binary-factoring
infrastructure for Proposition 3.10 of `arXiv:2203.05532`, entirely on standard Lean axioms (`0`
megatheorems):

* **Corollary 3.9** (, `[S19, Thm. 29]`,
  `quadratic_structure_shpilka`): structural trichotomy for `Q₃ ∈ √(Q₁, Q₂)`.
* **Corollary (`[PS20a, Thm. 3.1]`, `alg-geom.tex:180-191`)**: public standard-Lean-axiom
  counterexample `not_ps20a_thm31_linIndep_literal` and sharp theorem
  `prod_quadForms_mem_radical_structure`.
* Coordinate-change equivalence `exists_homog_algEquiv_X_zero_one`, binary quadratic reducibility
  `binary_quadForm_not_irreducible`, `quadRank_and_linSpaceOld_map_algEquiv`,
  `primaryMultiplicity_comap_ringEquiv`, `quadForm_decomp_X0_X1`, and
  `mem_span_x_y_sq_of_mul_mem`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section CorollariesOfTheorem38

/-- **Corollary 3.9 (Theorem 29 of [S19])**
(, `alg-geom.tex:166-178`):
if `Q₁, Q₂, Q₃ ∈ S_2` satisfy `Q₃ ∈ √(Q₁, Q₂)` over an algebraically closed field of characteristic
zero, then one of the following holds:
1. `Q₃ ∈ span{Q₁, Q₂}`;
2. there exists a nonzero linear form `ℓ ∈ S_1` with `ℓ ^ 2 ∈ span{Q₁, Q₂}`;
3. there exist linearly independent `x, y ∈ S_1` with `Q₁, Q₂, Q₃ ∈ (x, y)`. -/
theorem quadratic_structure_shpilka {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Finite σ] {Q₁ Q₂ Q₃ : MvPolynomial σ K}
    (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K) (hQ₃ : Q₃ ∈ quadForms σ K)
    (hmem : Q₃ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical) :
    Q₃ ∈ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial σ K)) ∨
    (∃ ℓ : MvPolynomial σ K, ℓ ∈ linearForms σ K ∧ ℓ ≠ 0 ∧
      ℓ ^ 2 ∈ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial σ K))) ∨
    (∃ x y : MvPolynomial σ K, x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      LinearIndependent K ![x, y] ∧
      Q₁ ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∧
      Q₂ ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∧
      Q₃ ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K))) := by
  have : Fintype σ := Fintype.ofFinite σ
  rcases radical_structure_quadForms hQ₁ hQ₂ with hprime | ⟨hrad, -, -⟩ | ⟨-, h3⟩
  · left
    rw [hprime.isRadical.radical] at hmem
    exact (mem_ideal_span_pair_quadForms_iff_mem_span hQ₁ hQ₂ hQ₃).mp hmem
  · left
    rw [hrad.radical] at hmem
    exact (mem_ideal_span_pair_quadForms_iff_mem_span hQ₁ hQ₂ hQ₃).mp hmem
  · rcases h3 with ⟨-, x, -, hx, -, hx0, hx2, -⟩ | ⟨-, -, -, x, -, hx, hx0, -, -, -, hx2⟩ |
      ⟨-, p, hp, x, y, hx, hy, hind, hp_eq, -, -⟩
    · exact Or.inr (Or.inl ⟨x, hx, hx0, hx2⟩)
    · exact Or.inr (Or.inl ⟨x, hx, hx0, hx2⟩)
    · right; right
      have hle : Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) ≤ Ideal.span {x, y} :=
        hp_eq ▸ hp.1.2
      have hrad_le : (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical ≤
          Ideal.span {x, y} := by
        rw [← (isPrime_span_pair_linearForms hx hy).isRadical.radical]
        exact Ideal.radical_mono hle
      exact ⟨x, y, hx, hy, hind,
        hle (Ideal.subset_span (Set.mem_insert Q₁ {Q₂})),
        hle (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))),
        hrad_le hmem⟩

/-- Direct irreducibility helper: `X 1 ^ 2 + X 2 * X 3` in `MvPolynomial (Fin 4) K` does not factor
as a product of two linear forms. -/
private lemma not_exists_mul_X1sq_add_X2X3 {K : Type*} [Field K]
    {u v : MvPolynomial (Fin 4) K} (hu : u ∈ linearForms (Fin 4) K)
    (hv : v ∈ linearForms (Fin 4) K)
    (heq : (X 1 : MvPolynomial (Fin 4) K) ^ 2 + X 2 * X 3 = u * v) : False := by
  have hu_eq : u = ∑ i : Fin 4, u.coeff (Finsupp.single i 1) • X i := by
    rw [← MvPolynomial.homogeneousComponent_one_eq_sum u, homogeneousComponent_eq_self hu]
  have hv_eq : v = ∑ i : Fin 4, v.coeff (Finsupp.single i 1) • X i := by
    rw [← MvPolynomial.homogeneousComponent_one_eq_sum v, homogeneousComponent_eq_self hv]
  let au := fun i : Fin 4 ↦ u.coeff (Finsupp.single i 1)
  let av := fun i : Fin 4 ↦ v.coeff (Finsupp.single i 1)
  have heval : ∀ t : Fin 4 → K, t 1 ^ 2 + t 2 * t 3 =
      (∑ i : Fin 4, au i * t i) * (∑ i : Fin 4, av i * t i) := by
    intro t
    have h := congrArg (MvPolynomial.eval t) heq
    rw [hu_eq, hv_eq] at h
    simpa [au, av, map_sum, map_smul, map_mul, smul_eq_mul] using h
  have h1 : (1 : K) = au 1 * av 1 := by
    simpa [Fin.sum_univ_four] using heval ![0, 1, 0, 0]
  have h2 : au 2 = 0 ∨ av 2 = 0 := by
    simpa [Fin.sum_univ_four] using heval ![0, 0, 1, 0]
  have h3 : au 3 = 0 ∨ av 3 = 0 := by
    simpa [Fin.sum_univ_four] using heval ![0, 0, 0, 1]
  have h23 : (1 : K) = (au 2 + au 3) * (av 2 + av 3) := by
    simpa [Fin.sum_univ_four] using heval ![0, 0, 1, 1]
  have h12 : (1 : K) = (au 1 + au 2) * (av 1 + av 2) := by
    simpa [Fin.sum_univ_four] using heval ![0, 1, 1, 0]
  rcases h2 with hau2 | hav2 <;> rcases h3 with hau3 | hav3
  · rw [hau2, hau3] at h23; simp at h23
  · rw [hau2] at h12 h23; rw [hav3] at h23
    have ha1_ne : au 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact one_ne_zero h1
    have hav2_0 : av 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - h12)).resolve_left ha1_ne
    rw [hav2_0] at h23; simp at h23
  · rw [hav2] at h12 h23; rw [hau3] at h23
    have hv1_ne : av 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact one_ne_zero h1
    have hau2_0 : au 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - h12)).resolve_right hv1_ne
    rw [hau2_0] at h23; simp at h23
  · rw [hav2, hav3] at h23; simp at h23

/-- **Case-1 counterexample to the literal linearly-independent Case 2 of [PS20a, Thm. 3.1]**
(`alg-geom.tex:180-191`):
over any field `K` of characteristic zero in `Fin 4` variables, `Q₁ = X 0 ^ 2`,
`Q₂ = X 1 ^ 2 + X 2 * X 3`, and `P₁ = X 0 * X 1` satisfy `P₁ ∈ √(Q₁, Q₂)`, yet `P₁ ∉ span{Q₁, Q₂}`,
`Q₁, Q₂` do not lie in any ideal `(x, y)` of two linear forms, and no nontrivial `α Q₁ + β Q₂`
factors as a product `x * y` of *linearly independent* linear forms (only as `α • X 0 ^ 2`). -/
theorem not_ps20a_thm31_linIndep_literal (K : Type*) [Field K] [CharZero K] :
    ∃ Q₁ Q₂ P₁ : MvPolynomial (Fin 4) K,
      Q₁ ∈ quadForms (Fin 4) K ∧ Q₂ ∈ quadForms (Fin 4) K ∧ P₁ ∈ quadForms (Fin 4) K ∧
      P₁ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).radical ∧
      P₁ ∉ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K)) ∧
      (¬ ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ x y : MvPolynomial (Fin 4) K,
        x ∈ linearForms (Fin 4) K ∧ y ∈ linearForms (Fin 4) K ∧
        LinearIndependent K ![x, y] ∧ α • Q₁ + β • Q₂ = x * y) ∧
      (¬ ∃ x y : MvPolynomial (Fin 4) K, x ∈ linearForms (Fin 4) K ∧ y ∈ linearForms (Fin 4) K ∧
        Q₁ ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 4) K)) ∧
        Q₂ ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 4) K))) := by
  let Q₁ : MvPolynomial (Fin 4) K := X 0 ^ 2
  let Q₂ : MvPolynomial (Fin 4) K := X 1 ^ 2 + X 2 * X 3
  let P₁ : MvPolynomial (Fin 4) K := X 0 * X 1
  have hQ₁ : Q₁ ∈ quadForms (Fin 4) K := (isHomogeneous_X K 0).pow 2
  have hQ₂ : Q₂ ∈ quadForms (Fin 4) K :=
    ((isHomogeneous_X K 1).pow 2).add ((isHomogeneous_X K 2).mul (isHomogeneous_X K 3))
  have hP₁ : P₁ ∈ quadForms (Fin 4) K := (isHomogeneous_X K 0).mul (isHomogeneous_X K 1)
  have hmem : P₁ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).radical := by
    refine ⟨2, ?_⟩
    have hsq : P₁ ^ 2 = X 1 ^ 2 * Q₁ := by simp [P₁, Q₁]; ring
    rw [hsq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁ {Q₂}))
  have hnot_span : P₁ ∉ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K)) := by
    intro hs
    rw [Submodule.mem_span_pair] at hs
    obtain ⟨a, b, hab⟩ := hs
    have h1 : a = 0 := by simpa [Q₁, Q₂, P₁] using congrArg (MvPolynomial.eval ![1, 0, 0, 0]) hab
    have h2 : b = 0 := by simpa [Q₁, Q₂, P₁] using congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hab
    have h3 : a + b = 1 := by
      simpa [Q₁, Q₂, P₁] using congrArg (MvPolynomial.eval ![1, 1, 0, 0]) hab
    rw [h1, h2, zero_add] at h3
    exact zero_ne_one h3
  let ev0 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval ![0, X 1, X 2, X 3]
  have hev0_lin : ∀ z ∈ linearForms (Fin 4) K, ev0 z ∈ linearForms (Fin 4) K := by
    intro z hz
    refine isHomogeneous_aeval_of_linear (fun i ↦ ?_) hz
    fin_cases i
    · exact isHomogeneous_zero _ _ 1
    · exact isHomogeneous_X K 1
    · exact isHomogeneous_X K 2
    · exact isHomogeneous_X K 3
  have hnot_xy : ¬ ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ x y : MvPolynomial (Fin 4) K,
      x ∈ linearForms (Fin 4) K ∧ y ∈ linearForms (Fin 4) K ∧
      LinearIndependent K ![x, y] ∧ α • Q₁ + β • Q₂ = x * y := by
    rintro ⟨α, β, hαβ, x, y, hx, hy, hind, heq⟩
    by_cases hβ0 : β = 0
    · have hα0 : α ≠ 0 := hαβ.resolve_right (not_not.mpr hβ0)
      rw [hβ0, zero_smul, add_zero] at heq
      have hx0 : x ≠ 0 := fun h0 ↦ by
        have h := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) heq
        simp [Q₁, h0, hα0] at h
      have hy0 : y ≠ 0 := fun h0 ↦ by
        have h := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) heq
        simp [Q₁, h0, hα0] at h
      have hX0_p : Prime (X (0 : Fin 4) : MvPolynomial (Fin 4) K) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (isHomogeneous_X K 0) (MvPolynomial.X_ne_zero 0))
      have hdvd : (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ∣ x ∨
          (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ∣ y :=
        hX0_p.dvd_or_dvd ⟨C α * X 0, by
          rw [← heq, MvPolynomial.smul_eq_C_mul]; dsimp only [Q₁]; ring⟩
      have hprop_of_dvd : ∀ z ∈ linearForms (Fin 4) K, z ≠ 0 →
          (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ∣ z → ∃ c : K, c ≠ 0 ∧ z = c • X 0 := by
        intro z hz hz0 ⟨q, hq⟩
        have hq0 : q ≠ 0 := fun h0 ↦ hz0 (by rw [hq, h0, mul_zero])
        have hz_hom : z.IsHomogeneous 1 := hz
        have hdq : q.IsHomogeneous q.totalDegree :=
          (hq ▸ hz_hom).of_mul_right (MvPolynomial.X_ne_zero 0)
        set dq := q.totalDegree
        have hsum : 1 + dq = 1 :=
          MvPolynomial.IsHomogeneous.inj_right (hq ▸ (isHomogeneous_X K 0).mul hdq) hz_hom hz0
        have hqC : q = C (constantCoeff q) :=
          (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
            q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
        have hc0 : constantCoeff q ≠ 0 := fun h0 ↦ hq0 (by rw [hqC, h0, map_zero])
        exact ⟨constantCoeff q, hc0, by
          rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
      have hboth : (∃ c : K, c ≠ 0 ∧ x = c • X 0) ∧ (∃ d : K, d ≠ 0 ∧ y = d • X 0) := by
        rcases hdvd with hdx | hdy
        · obtain ⟨c, hc0, rfl⟩ := hprop_of_dvd x hx hx0 hdx
          refine ⟨⟨c, hc0, rfl⟩, α * c⁻¹, mul_ne_zero hα0 (inv_ne_zero hc0), ?_⟩
          apply mul_left_cancel₀ (show c • (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ≠ 0 from hx0)
          rw [← heq]; dsimp only [Q₁]; rw [sq]
          simp only [MvPolynomial.smul_eq_C_mul, map_mul]
          have hinv : (C c : MvPolynomial (Fin 4) K) * C c⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
          linear_combination -(C α * X 0 * X 0) * hinv
        · obtain ⟨d, hd0, rfl⟩ := hprop_of_dvd y hy hy0 hdy
          refine ⟨⟨α * d⁻¹, mul_ne_zero hα0 (inv_ne_zero hd0), ?_⟩, ⟨d, hd0, rfl⟩⟩
          apply mul_right_cancel₀ (show d • (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ≠ 0 from hy0)
          rw [← heq]; dsimp only [Q₁]; rw [sq]
          simp only [MvPolynomial.smul_eq_C_mul, map_mul]
          have hinv : (C d⁻¹ : MvPolynomial (Fin 4) K) * C d = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
          linear_combination -(C α * X 0 * X 0) * hinv
      obtain ⟨⟨c, hc0, rfl⟩, ⟨d, _, rfl⟩⟩ := hboth
      exact (linearIndependent_pair_iff_not_proportional hx0).mp hind (d * c⁻¹) (by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one])
    · have hev := congrArg ev0 heq
      have hQ₂_ev : ev0 (α • Q₁ + β • Q₂) = β • Q₂ := by
        simp [ev0, Q₁, Q₂, map_add, map_smul, map_pow, map_mul]
      rw [hQ₂_ev, map_mul] at hev
      have hQ₂_fac : (X 1 : MvPolynomial (Fin 4) K) ^ 2 + X 2 * X 3 =
          (β⁻¹ • ev0 x) * ev0 y := by
        change Q₂ = _
        rw [smul_mul_assoc, ← hev, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
      exact not_exists_mul_X1sq_add_X2X3
        (Submodule.smul_mem _ _ (hev0_lin x hx)) (hev0_lin y hy) hQ₂_fac
  have hnot_ideal : ¬ ∃ x y : MvPolynomial (Fin 4) K,
      x ∈ linearForms (Fin 4) K ∧ y ∈ linearForms (Fin 4) K ∧
      Q₁ ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 4) K)) ∧
      Q₂ ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 4) K)) := by
    rintro ⟨x, y, hx, hy, hQ₁_xy, hQ₂_xy⟩
    have hX0_xy : (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ∈
        Submodule.span K ({x, y} : Set (MvPolynomial (Fin 4) K)) := by
      have hp := isPrime_span_pair_linearForms hx hy
      exact (mem_ideal_span_pair_iff_mem_span hx hy (isHomogeneous_X K 0)).mp
        (hp.mem_of_pow_mem 2 hQ₁_xy)
    obtain ⟨u, hu, hspan_le⟩ : ∃ u ∈ linearForms (Fin 4) K,
        Ideal.span ({x, y} : Set (MvPolynomial (Fin 4) K)) ≤
          Ideal.span ({X 0, u} : Set (MvPolynomial (Fin 4) K)) := by
      rw [Submodule.mem_span_pair] at hX0_xy
      obtain ⟨c₁, c₂, hc⟩ := hX0_xy
      by_cases hc₁ : c₁ = 0
      · have hc₂ : c₂ ≠ 0 := fun h0 ↦
          (MvPolynomial.X_ne_zero (0 : Fin 4) (R := K)) (by rw [← hc, hc₁, h0]; simp)
        have hy_eq : y = c₂⁻¹ • X 0 := by
          rw [← hc, hc₁, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
        refine ⟨x, hx, ?_⟩
        rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · rw [hy_eq, MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have hx_eq : x = c₁⁻¹ • X 0 - (c₁⁻¹ * c₂) • y := by
          have h1 : c₁ • x = X 0 - c₂ • y := by rw [← hc]; abel
          calc
            x = c₁⁻¹ • (c₁ • x) := by rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul]
            _ = c₁⁻¹ • (X 0 - c₂ • y) := by rw [h1]
            _ = c₁⁻¹ • X 0 - (c₁⁻¹ * c₂) • y := by rw [smul_sub, smul_smul]
        refine ⟨y, hy, ?_⟩
        rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · rw [hx_eq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          exact Ideal.sub_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
            (Ideal.mul_mem_left _ _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hQ₂_in : Q₂ ∈ Ideal.span ({X 0, u} : Set (MvPolynomial (Fin 4) K)) := hspan_le hQ₂_xy
    rw [Ideal.mem_span_pair] at hQ₂_in
    obtain ⟨r₁, r₂, hr⟩ := hQ₂_in
    have hev := congrArg ev0 hr
    have hQ₂_ev : ev0 Q₂ = Q₂ := by simp [ev0, Q₂]
    have hX0_ev : ev0 (X 0) = 0 := by simp [ev0]
    rw [map_add, map_mul, map_mul, hQ₂_ev, hX0_ev, mul_zero, zero_add] at hev
    have hu'_lin : ev0 u ∈ linearForms (Fin 4) K := hev0_lin u hu
    have hcomp := congrArg (homogeneousComponent 2) hev
    rw [hu'_lin.homogeneousComponent_mul_right (ev0 r₂) 2,
      homogeneousComponent_eq_self hQ₂] at hcomp
    simp only [show 1 ≤ 2 by omega, ↓reduceIte] at hcomp
    exact not_exists_mul_X1sq_add_X2X3 (homogeneousComponent_isHomogeneous 1 _) hu'_lin hcomp.symm
  exact ⟨Q₁, Q₂, P₁, hQ₁, hQ₂, hP₁, hmem, hnot_span, hnot_xy, hnot_ideal⟩

/-- **Corollary (Theorem 3.1 of [PS20a], sharp statement)** (`alg-geom.tex:180-191`):
if `Q₁, Q₂` and `P : Fin k → S_2` are quadratic forms over an algebraically closed field `K` of
characteristic zero such that `∏ i, P i ∈ √(Q₁, Q₂)`, then one of the following holds:
1. `∃ i : Fin k, P i ∈ span{Q₁, Q₂}`;
2. there exists a nontrivial linear combination `x * y ∈ span{Q₁, Q₂}` of nonzero linear forms
   `x, y ∈ S_1` (including rank-1 squares `x ^ 2` when `(Q₁, Q₂)` satisfies Case 3(a) or 3(b));
3. there exist linearly independent `x, y ∈ S_1` with `Q₁, Q₂, ∏ i, P i ∈ Ideal.span {x, y}`. -/
theorem prod_quadForms_mem_radical_structure {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Finite σ] {Q₁ Q₂ : MvPolynomial σ K} {k : ℕ} {P : Fin k → MvPolynomial σ K}
    (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hP : ∀ i, P i ∈ quadForms σ K)
    (hmem : (∏ i, P i) ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical) :
    (∃ i : Fin k, P i ∈ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial σ K))) ∨
    (∃ x y : MvPolynomial σ K, x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      x ≠ 0 ∧ y ≠ 0 ∧ x * y ∈ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial σ K))) ∨
    (∃ x y : MvPolynomial σ K, x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      LinearIndependent K ![x, y] ∧
      Q₁ ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∧
      Q₂ ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∧
      (∏ i, P i) ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K))) := by
  have : Fintype σ := Fintype.ofFinite σ
  rcases radical_structure_quadForms hQ₁ hQ₂ with hprime | ⟨-, -, h2⟩ | ⟨-, h3⟩
  · left
    rw [hprime.isRadical.radical] at hmem
    obtain ⟨i, -, hi⟩ := hprime.prod_mem_iff.mp hmem
    exact ⟨i, (mem_ideal_span_pair_quadForms_iff_mem_span hQ₁ hQ₂ (hP i)).mp hi⟩
  · rcases h2 with ⟨x, y, hx, hy, hind, hxy⟩ | ⟨p, hp, x, y, hx, hy, hind, hp_eq⟩
    · have hx0 : x ≠ 0 := by simpa using hind.ne_zero 0
      have hy0 : y ≠ 0 := by simpa using hind.ne_zero 1
      exact Or.inr (Or.inl ⟨x, y, hx, hy, hx0, hy0, hxy⟩)
    · right; right
      have hle : Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) ≤ Ideal.span {x, y} :=
        hp_eq ▸ hp.1.2
      have hrad_le : (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical ≤
          Ideal.span {x, y} := by
        rw [← (isPrime_span_pair_linearForms hx hy).isRadical.radical]
        exact Ideal.radical_mono hle
      exact ⟨x, y, hx, hy, hind,
        hle (Ideal.subset_span (Set.mem_insert Q₁ {Q₂})),
        hle (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))),
        hrad_le hmem⟩
  · rcases h3 with ⟨-, x, -, hx, -, hx0, hx2, -⟩ | ⟨-, -, -, x, -, hx, hx0, -, -, -, hx2⟩ |
      ⟨-, p, hp, x, y, hx, hy, hind, hp_eq, -, -⟩
    · exact Or.inr (Or.inl ⟨x, x, hx, hx, hx0, hx0, by rwa [← sq]⟩)
    · exact Or.inr (Or.inl ⟨x, x, hx, hx, hx0, hx0, by rwa [← sq]⟩)
    · right; right
      have hle : Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) ≤ Ideal.span {x, y} :=
        hp_eq ▸ hp.1.2
      have hrad_le : (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical ≤
          Ideal.span {x, y} := by
        rw [← (isPrime_span_pair_linearForms hx hy).isRadical.radical]
        exact Ideal.radical_mono hle
      exact ⟨x, y, hx, hy, hind,
        hle (Ideal.subset_span (Set.mem_insert Q₁ {Q₂})),
        hle (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))),
        hrad_le hmem⟩

end CorollariesOfTheorem38

section CoordinateChangeAndBinaryFactoring

/-- For linearly independent `x₀, y₀ ∈ linearForms σ K` with `Fintype.card σ = m + 2`, there
exists a degree-preserving `K`-algebra equivalence
`Φ : MvPolynomial (Fin (m + 2)) K ≃ₐ[K] MvPolynomial σ K` sending `X 0 ↦ x₀` and `X 1 ↦ y₀`. -/
theorem exists_homog_algEquiv_X_zero_one {σ K : Type*} [Field K] [Fintype σ] {m : ℕ}
    (hcard : Fintype.card σ = m + 2) {x₀ y₀ : MvPolynomial σ K}
    (hx₀ : x₀ ∈ linearForms σ K) (hy₀ : y₀ ∈ linearForms σ K)
    (hind : LinearIndependent K ![x₀, y₀]) :
    ∃ Φ : MvPolynomial (Fin (m + 2)) K ≃ₐ[K] MvPolynomial σ K,
      Φ (X 0) = x₀ ∧ Φ (X 1) = y₀ ∧
      (∀ (k : ℕ) (p : MvPolynomial (Fin (m + 2)) K),
        p.IsHomogeneous k → (Φ p).IsHomogeneous k) ∧
      (∀ (k : ℕ) (p : MvPolynomial σ K),
        p.IsHomogeneous k → (Φ.symm p).IsHomogeneous k) := by
  classical
  let L := linearForms σ K
  let xL : L := ⟨x₀, hx₀⟩
  let yL : L := ⟨y₀, hy₀⟩
  have hindL : LinearIndependent K ![xL, yL] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg Subtype.val hc
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero] at hval
    exact Fintype.linearIndependent_iff.mp hind c (by simpa [Fin.sum_univ_two] using hval)
  let U : Submodule K L := Submodule.span K (Set.range ![xL, yL])
  have hdimU : Module.finrank K U = 2 := by
    rw [finrank_span_eq_card hindL, Fintype.card_fin]
  have hdimL : Module.finrank K L = m + 2 := by
    change Module.finrank K (homogeneousSubmodule σ K 1) = m + 2
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq]
    simp [hcard]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hdimW : Module.finrank K W = m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimU, hdimL] at h
    omega
  let bW : Module.Basis (Fin m) K W := Module.finBasisOfFinrankEq K W hdimW
  let vL : Fin (m + 2) → L := Fin.cases xL (Fin.cases yL fun j ↦ (bW j : L))
  have hvL_ind : LinearIndependent K vL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc
    simp only [vL, Fin.cases_zero, Fin.cases_succ] at hc
    have hu_mem : c 0 • xL + c 1 • yL ∈ U := Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hw_mem : (∑ j : Fin m, c j.succ.succ • (bW j : L)) ∈ W :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bW j).2
    have hsum0 : (c 0 • xL + c 1 • yL) + ∑ j : Fin m, c j.succ.succ • (bW j : L) = 0 := by
      simpa [add_assoc] using hc
    have hu0 : c 0 • xL + c 1 • yL = 0 := by
      have hneg : c 0 • xL + c 1 • yL ∈ W := by
        have heq : c 0 • xL + c 1 • yL = -(∑ j : Fin m, c j.succ.succ • (bW j : L)) :=
          eq_neg_of_add_eq_zero_left hsum0
        rw [heq]
        exact Submodule.neg_mem _ hw_mem
      exact (Submodule.mem_bot K).mp (hUW.disjoint.le_bot ⟨hu_mem, hneg⟩)
    have hw0 : ∑ j : Fin m, c j.succ.succ • (bW j : L) = 0 := by
      rw [hu0, zero_add] at hsum0
      exact hsum0
    have hc01 := Fintype.linearIndependent_iff.mp hindL ![c 0, c 1] (by
      simpa [Fin.sum_univ_two] using hu0)
    have hcw := Fintype.linearIndependent_iff.mp bW.linearIndependent (fun j ↦ c j.succ.succ)
      (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hw0))
    intro i
    refine Fin.cases (hc01 0) (Fin.cases (hc01 1) (fun j ↦ hcw j)) i
  let bL : Module.Basis (Fin (m + 2)) K L :=
    basisOfLinearIndependentOfCardEqFinrank hvL_ind (by rw [Fintype.card_fin, hdimL])
  let L' := linearForms (Fin (m + 2)) K
  let v' : Fin (m + 2) → L' := fun i ↦ ⟨X i, isHomogeneous_X K i⟩
  have hv'_ind : LinearIndependent K v' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun z : L' ↦ (z : MvPolynomial (Fin (m + 2)) K).coeff (Finsupp.single i 1))
      hc
    simp only [ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    have hval : ((∑ j, c j • v' j : L') : MvPolynomial (Fin (m + 2)) K) = ∑ j, c j • X j := by
      simp [v']
    rw [hval, coeff_sum] at h1
    simp only [coeff_smul, smul_eq_mul, X, coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero)] at h1
    simpa [Finset.sum_ite_eq'] using h1
  have hdimL' : Module.finrank K L' = m + 2 := by
    change Module.finrank K (homogeneousSubmodule (Fin (m + 2)) K 1) = m + 2
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    simp
  let b' : Module.Basis (Fin (m + 2)) K L' :=
    basisOfLinearIndependentOfCardEqFinrank hv'_ind (by rw [Fintype.card_fin, hdimL'])
  let eL : L' ≃ₗ[K] L := b'.equiv bL (Equiv.refl _)
  have heL_X : ∀ i : Fin (m + 2), eL (v' i) = vL i := fun i ↦ by
    have h1 : b' i = v' i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv'_ind _) i
    have h2 : bL i = vL i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hvL_ind _) i
    rw [← h1, ← h2]
    simp only [eL, Basis.equiv_apply, Equiv.refl_apply]
  let fwd : MvPolynomial (Fin (m + 2)) K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i ↦ (eL (v' i)).1
  let inv : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin (m + 2)) K :=
    MvPolynomial.aeval fun s ↦ (eL.symm ⟨X s, isHomogeneous_X K s⟩).1
  have hfwd_on_L' : ∀ u : L', fwd u.1 = (eL u).1 := by
    intro u
    have hu_eq : u.1 = ∑ i : Fin (m + 2), u.1.coeff (Finsupp.single i 1) • X i := by
      rw [← MvPolynomial.homogeneousComponent_one_eq_sum u.1, homogeneousComponent_eq_self u.2]
    have hu_sub : u = ∑ i : Fin (m + 2), u.1.coeff (Finsupp.single i 1) • v' i :=
      Subtype.ext (by simpa [v'] using hu_eq)
    conv_lhs => rw [hu_eq]
    conv_rhs => rw [hu_sub]
    simp only [map_sum, map_smul, fwd, MvPolynomial.aeval_X, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  have hinv_on_L : ∀ w : L, inv w.1 = (eL.symm w).1 := by
    intro w
    have hw_eq : w.1 = ∑ s : σ, w.1.coeff (Finsupp.single s 1) • X s := by
      rw [← MvPolynomial.homogeneousComponent_one_eq_sum w.1, homogeneousComponent_eq_self w.2]
    have hw_sub : w = ∑ s : σ, w.1.coeff (Finsupp.single s 1) • (⟨X s, isHomogeneous_X K s⟩ : L) :=
      Subtype.ext (by simpa using hw_eq)
    conv_lhs => rw [hw_eq]
    conv_rhs => rw [hw_sub]
    simp only [map_sum, map_smul, inv, MvPolynomial.aeval_X, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  let Φ : MvPolynomial (Fin (m + 2)) K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom fwd inv
      (MvPolynomial.algHom_ext fun s ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change fwd (inv (X s)) = X s
        have h1 : inv (X s) = (eL.symm ⟨X s, isHomogeneous_X K s⟩).1 :=
          hinv_on_L ⟨X s, isHomogeneous_X K s⟩
        rw [h1, hfwd_on_L', LinearEquiv.apply_symm_apply])
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change inv (fwd (X i)) = X i
        have h1 : fwd (X i) = (eL (v' i)).1 := hfwd_on_L' (v' i)
        rw [h1, hinv_on_L, LinearEquiv.symm_apply_apply])
  refine ⟨Φ, ?_, ?_, fun k p hp ↦ isHomogeneous_aeval_of_linear (fun i ↦ (eL _).2) hp,
    fun k p hp ↦ isHomogeneous_aeval_of_linear (fun s ↦ (eL.symm _).2) hp⟩
  · change fwd (X 0) = x₀
    rw [hfwd_on_L' (v' 0), heL_X 0]
    rfl
  · change fwd (X 1) = y₀
    rw [hfwd_on_L' (v' 1), heL_X 1]
    rfl

/-- Over an algebraically closed field `K` of characteristic zero, every binary quadratic form
`a • x ^ 2 + b • (x * y) + c • y ^ 2` (`x, y ∈ S_1`) is reducible. -/
theorem binary_quadForm_not_irreducible {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {x y : MvPolynomial σ K} (hx : x ∈ linearForms σ K) (hy : y ∈ linearForms σ K)
    (a b c : K) :
    ¬ Irreducible (a • x ^ 2 + b • (x * y) + c • y ^ 2) := by
  set Q := a • x ^ 2 + b • (x * y) + c • y ^ 2
  by_cases hQ0 : Q = 0
  · rw [hQ0]; exact not_irreducible_zero
  have hQ_quad : Q ∈ quadForms σ K :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hx.pow 2))
        (Submodule.smul_mem _ _ (hx.mul hy)))
      (Submodule.smul_mem _ _ (hy.pow 2))
  rw [not_irreducible_quadForm_iff_exists_mul hQ_quad hQ0]
  by_cases ha0 : a = 0
  · refine ⟨y, b • x + c • y, hy,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy), ?_⟩
    dsimp only [Q]
    rw [ha0, zero_smul, zero_add]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) two_pos
    let r₁ : K := (b + δ) / (2 * a)
    let r₂ : K := (b - δ) / (2 * a)
    refine ⟨a • (x + r₁ • y), x + r₂ • y,
      Submodule.smul_mem _ _ (Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy)),
      Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy), ?_⟩
    have hsum : a * (r₁ + r₂) = b := by
      dsimp only [r₁, r₂]; field_simp [ha0]; ring
    have hprod : a * (r₁ * r₂) = c := by
      have h2a : (2 * a : K) ≠ 0 := mul_ne_zero two_ne_zero ha0
      dsimp only [r₁, r₂]
      field_simp [h2a]
      linear_combination -hδ
    dsimp only [Q]
    simp only [MvPolynomial.smul_eq_C_mul]
    calc
      C a * x ^ 2 + C b * (x * y) + C c * y ^ 2
          = C a * x ^ 2 + C (a * (r₁ + r₂)) * (x * y) + C (a * (r₁ * r₂)) * y ^ 2 := by
            rw [hsum, hprod]
      _ = C a * (x + C r₁ * y) * (x + C r₂ * y) := by
            simp only [map_mul, map_add]; ring

/-- A degree-preserving `K`-algebra equivalence `Φ` maps `linSpaceOld Q` onto `linSpaceOld (Φ Q)`
and preserves `quadRank`. -/
theorem quadRank_and_linSpaceOld_map_algEquiv {σ τ K : Type*} [Field K]
    (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (hΦ_lin : ∀ ℓ ∈ linearForms σ K, Φ ℓ ∈ linearForms τ K)
    (hΦ_symm_lin : ∀ ℓ ∈ linearForms τ K, Φ.symm ℓ ∈ linearForms σ K)
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) :
    quadRank (Φ Q) = quadRank Q ∧
      linSpaceOld (Φ Q) = (linSpaceOld Q).map Φ.toLinearMap := by
  have hle_fwd : ∀ (A : MvPolynomial σ K), A ∈ quadForms σ K → quadRank (Φ A) ≤ quadRank A := by
    intro A hA
    obtain ⟨a, b, ha, hb, hsum⟩ := exists_quadRank_repr hA
    refine quadRank_le_of_repr (a := fun i ↦ Φ (a i)) (b := fun i ↦ Φ (b i))
      ⟨fun i ↦ hΦ_lin _ (ha i), fun i ↦ hΦ_lin _ (hb i), ?_⟩
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul Φ (a i) (b i)
  have hle_bwd : ∀ (B : MvPolynomial τ K), B ∈ quadForms τ K →
    quadRank (Φ.symm B) ≤ quadRank B := by
    intro B hB
    obtain ⟨a, b, ha, hb, hsum⟩ := exists_quadRank_repr hB
    refine quadRank_le_of_repr (a := fun i ↦ Φ.symm (a i)) (b := fun i ↦ Φ.symm (b i))
      ⟨fun i ↦ hΦ_symm_lin _ (ha i), fun i ↦ hΦ_symm_lin _ (hb i), ?_⟩
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul Φ.symm (a i) (b i)
  have hΦQ_quad : Φ Q ∈ quadForms τ K := by
    obtain ⟨a, b, ha, hb, hsum⟩ := exists_quadRank_repr hQ
    rw [hsum, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_mul]; exact mul_mem_quadForms (hΦ_lin _ (ha i)) (hΦ_lin _ (hb i))
  have hrk : quadRank (Φ Q) = quadRank Q :=
    le_antisymm (hle_fwd Q hQ) (by simpa using hle_bwd (Φ Q) hΦQ_quad)
  refine ⟨hrk, ?_⟩
  obtain ⟨a, b, hmin⟩ := exists_quadRank_repr hQ
  have hdec_Φ : IsQuadDecomp (Φ Q) (quadRank Q) (fun i ↦ Φ (a i)) (fun i ↦ Φ (b i)) :=
    ⟨fun i ↦ hΦ_lin _ (hmin.1 i), fun i ↦ hΦ_lin _ (hmin.2.1 i), by
      conv_lhs => rw [hmin.2.2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_mul Φ _ _⟩
  rw [← minimal_repr_span_eq_linSpaceOld hmin,
    ← minimal_repr_span_eq_linSpaceOld_of_eq hdec_Φ hrk, Submodule.map_span, Set.image_union,
    ← Set.range_comp, ← Set.range_comp]
  rfl

/-- A ring equivalence `e : R ≃+* S` preserves `primaryMultiplicity` of an ideal `I` at `p`. -/
theorem primaryMultiplicity_comap_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I p : Ideal S) [p.IsPrime] :
    have : (p.comap e.toRingHom).IsPrime := Ideal.comap_isPrime e.toRingHom p
    primaryMultiplicity (I.comap e.toRingHom) (p.comap e.toRingHom) =
      primaryMultiplicity I p := by
  have : (p.comap e.toRingHom).IsPrime := Ideal.comap_isPrime e.toRingHom p
  change primaryMultiplicity (I.comap e.toRingHom) (p.comap e.toRingHom) =
    primaryMultiplicity I p
  let I₁ := I.comap e.toRingHom
  let p₁ := p.comap e.toRingHom
  let Rp₁ := Localization.AtPrime p₁
  let Rp := Localization.AtPrime p
  rw [primaryMultiplicity_eq_length_quotient_map, primaryMultiplicity_eq_length_quotient_map]
  have hmaps : p₁.primeCompl ≤ p.primeCompl.comap e.toMonoidHom := fun _ hs ↦ hs
  have hmaps_symm : p.primeCompl ≤ p₁.primeCompl.comap e.symm.toMonoidHom := fun s hs ↦ by
    change e (e.symm s) ∉ p
    simpa using hs
  let f1 : Rp₁ →+* Rp := IsLocalization.map Rp e.toRingHom hmaps
  let f2 : Rp →+* Rp₁ := IsLocalization.map Rp₁ e.symm.toRingHom hmaps_symm
  have h12 : f2.comp f1 = RingHom.id Rp₁ := IsLocalization.ringHom_ext p₁.primeCompl (by
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, IsLocalization.map_eq,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply])
  have h21 : f1.comp f2 = RingHom.id Rp := IsLocalization.ringHom_ext p.primeCompl (by
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, IsLocalization.map_eq,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply])
  let eLoc : Rp₁ ≃+* Rp :=
    { toFun := f1
      invFun := f2
      left_inv := fun z ↦ RingHom.congr_fun h12 z
      right_inv := fun z ↦ RingHom.congr_fun h21 z
      map_mul' := map_mul f1
      map_add' := map_add f1 }
  have hI_map : (I₁.map (algebraMap R Rp₁)).map eLoc.toRingHom = I.map (algebraMap S Rp) := by
    have hcomp : eLoc.toRingHom.comp (algebraMap R Rp₁) =
        (algebraMap S Rp).comp e.toRingHom :=
      RingHom.ext fun r ↦ by
        change f1 (algebraMap R Rp₁ r) = algebraMap S Rp (e.toRingHom r)
        exact IsLocalization.map_eq hmaps r
    rw [Ideal.map_map, hcomp, ← Ideal.map_map]
    congr 1
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr le_rfl
    · intro y hy
      have h1 : e.symm y ∈ I₁ := by change e (e.symm y) ∈ I; simpa using hy
      have h2 := Ideal.mem_map_of_mem (f := e.toRingHom) h1
      simpa using h2
  let eQ : (Rp₁ ⧸ I₁.map (algebraMap R Rp₁)) ≃+* (Rp ⧸ I.map (algebraMap S Rp)) :=
    Ideal.quotientEquiv (I₁.map (algebraMap R Rp₁)) (I.map (algebraMap S Rp)) eLoc hI_map.symm
  let fS : (Rp₁ ⧸ I₁.map (algebraMap R Rp₁)) →ₛₗ[eLoc.toRingHom] (Rp ⧸ I.map (algebraMap S Rp)) :=
    { toFun := eQ
      map_add' := map_add eQ
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk _ (eLoc (r * a)) = eLoc r • Ideal.Quotient.mk _ (eLoc a)
        rw [map_mul]
        rfl }
  have : RingHomSurjective eLoc.toRingHom := ⟨eLoc.surjective⟩
  exact LinearMap.length_eq_of_bijective fS eQ.bijective

/-- Decomposition of any quadratic form `Q ∈ Ideal.span {X 0, X 1}` in `Fin (m + 2)` variables as
`Q = L * X 0 + M * X 1 + a * X 0^2 + b * X 0 * X 1 + c * X 1^2` where `L, M` are linear forms
supported only on `{X j.succ.succ | j : Fin m}`. -/
theorem quadForm_decomp_X0_X1 {K : Type*} [Field K] {m : ℕ}
    {Q : MvPolynomial (Fin (m + 2)) K} (hQ : Q ∈ quadForms (Fin (m + 2)) K)
    (hQ_in : Q ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))) :
    ∃ (L M : MvPolynomial (Fin (m + 2)) K) (a b c : K),
      L ∈ Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m +
        2)) K)) ∧
      M ∈ Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m +
        2)) K)) ∧
      Q = L * X 0 + M * X 1 + (a • X 0 ^ 2 + b • (X 0 * X 1) + c • X 1 ^ 2) := by
  classical
  let L : MvPolynomial (Fin (m + 2)) K :=
    ∑ j : Fin m, Q.coeff (Finsupp.single 0 1 + Finsupp.single j.succ.succ 1) • X j.succ.succ
  let M : MvPolynomial (Fin (m + 2)) K :=
    ∑ j : Fin m, Q.coeff (Finsupp.single 1 1 + Finsupp.single j.succ.succ 1) • X j.succ.succ
  let a : K := Q.coeff (Finsupp.single 0 2)
  let b : K := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c : K := Q.coeff (Finsupp.single 1 2)
  have hL_mem : L ∈ Submodule.span K
      (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hM_mem : M ∈ Submodule.span K
      (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨L, M, a, b, c, hL_mem, hM_mem, ?_⟩
  let R := L * X 0 + M * X 1 + (a • X 0 ^ 2 + b • (X 0 * X 1) + c • X 1 ^ 2)
  have hR_hom : R.IsHomogeneous 2 := by
    have hL_hom : L.IsHomogeneous 1 :=
      Submodule.sum_mem (homogeneousSubmodule (Fin (m + 2)) K 1) fun j _ ↦
        Submodule.smul_mem _ _ (isHomogeneous_X K j.succ.succ)
    have hM_hom : M.IsHomogeneous 1 :=
      Submodule.sum_mem (homogeneousSubmodule (Fin (m + 2)) K 1) fun j _ ↦
        Submodule.smul_mem _ _ (isHomogeneous_X K j.succ.succ)
    exact ((hL_hom.mul (isHomogeneous_X K 0)).add (hM_hom.mul (isHomogeneous_X K 1))).add
      (((Submodule.smul_mem (homogeneousSubmodule _ K 2) a ((isHomogeneous_X K 0).pow 2)).add
        (Submodule.smul_mem (homogeneousSubmodule _ K 2) b
          ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)))).add
        (Submodule.smul_mem (homogeneousSubmodule _ K 2) c ((isHomogeneous_X K 1).pow 2)))
  let fZ : Fin (m + 2) → MvPolynomial (Fin (m + 2)) K :=
    Fin.cases 0 (Fin.cases 0 fun j ↦ X j.succ.succ)
  let πZ : MvPolynomial (Fin (m + 2)) K →ₐ[K] MvPolynomial (Fin (m + 2)) K :=
    MvPolynomial.aeval fZ
  have h1_ne_ss : ∀ j : Fin m, (1 : Fin (m + 2)) ≠ j.succ.succ := fun j h ↦ by
    have := congrArg Fin.val h; simp at this
  have hss_ne_1 : ∀ j : Fin m, j.succ.succ ≠ (1 : Fin (m + 2)) := fun j h ↦ h1_ne_ss j h.symm
  have hfZ_0 : fZ 0 = 0 := rfl
  have hfZ_1 : fZ 1 = 0 := by
    dsimp only [fZ]
    rw [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cases_succ, Fin.cases_zero]
  have hπZ_Q : πZ Q = 0 := by
    rw [Ideal.mem_span_pair] at hQ_in
    obtain ⟨u, v, huv⟩ := hQ_in
    rw [← huv, map_add, map_mul, map_mul]
    simp [πZ, hfZ_0, hfZ_1]
  have hR_coeff : ∀ s : Fin (m + 2) →₀ ℕ, R.coeff s =
      (∑ j : Fin m, if Finsupp.single j.succ.succ 1 + Finsupp.single 0 1 = s then
          Q.coeff (Finsupp.single 0 1 + Finsupp.single j.succ.succ 1) else 0) +
      (∑ j : Fin m, if Finsupp.single j.succ.succ 1 + Finsupp.single 1 1 = s then
          Q.coeff (Finsupp.single 1 1 + Finsupp.single j.succ.succ 1) else 0) +
      ((if Finsupp.single 0 2 = s then a else 0) +
       (if Finsupp.single 0 1 + Finsupp.single 1 1 = s then b else 0) +
       (if Finsupp.single 1 2 = s then c else 0)) := by
    intro s
    have hX_mul : ∀ (i k : Fin (m + 2)),
        ((X i : MvPolynomial (Fin (m + 2)) K) * X k).coeff s =
          if Finsupp.single i 1 + Finsupp.single k 1 = s then 1 else 0 := fun i k ↦ by
      rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial]
    have hX_sq : ∀ (i : Fin (m + 2)),
        ((X i : MvPolynomial (Fin (m + 2)) K) ^ 2).coeff s =
          if Finsupp.single i 2 = s then 1 else 0 := fun i ↦ by
      rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, coeff_monomial]
    dsimp only [R, L, M]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, coeff_smul, hX_mul, smul_eq_mul]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, coeff_smul, hX_mul, smul_eq_mul]
        split_ifs <;> simp
    · rw [coeff_smul, coeff_smul, coeff_smul, hX_sq, hX_mul, hX_sq]
      simp only [smul_eq_mul]
      split_ifs <;> simp
  ext s
  by_cases hdeg : s.degree = 2
  · have hsum_s : s 0 + s 1 + ∑ j : Fin m, s j.succ.succ = 2 := by
      have h1 : s.degree = ∑ i : Fin (m + 2), s i := by
        change s.sum (fun _ e ↦ e) = _
        exact Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)
      rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc] at hdeg
      exact hdeg
    have hzero_ge2 : s 0 = 0 → s 1 = 0 → Q.coeff s = 0 := by
      intro hs0 hs1
      have hev : (πZ Q).coeff s = Q.coeff s := by
        conv_lhs => rw [Q.as_sum]
        rw [map_sum, coeff_sum]
        have hmon : ∀ t : Fin (m + 2) →₀ ℕ,
            πZ (monomial t (Q.coeff t)) =
              if t 0 = 0 ∧ t 1 = 0 then monomial t (Q.coeff t) else 0 := by
          intro t
          rw [aeval_monomial]
          by_cases ht : t 0 = 0 ∧ t 1 = 0
          · simp only [ht]
            rw [monomial_eq]
            congr 1
            rw [Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            revert hi
            refine Fin.cases (fun hi ↦ (Finsupp.mem_support_iff.mp hi ht.1).elim)
              (Fin.cases (fun hi ↦ (Finsupp.mem_support_iff.mp hi ht.2).elim)
                (fun j _ ↦ by simp [fZ])) i
          · simp only [ht, ↓reduceIte]
            push Not at ht
            by_cases ht0 : t 0 = 0
            · have ht1 : t 1 ≠ 0 := ht ht0
              have h1mem : (1 : Fin (m + 2)) ∈ t.support := Finsupp.mem_support_iff.mpr ht1
              rw [Finsupp.prod, Finset.prod_eq_zero h1mem (by rw [hfZ_1, zero_pow ht1]), mul_zero]
            · have h0mem : (0 : Fin (m + 2)) ∈ t.support := Finsupp.mem_support_iff.mpr ht0
              rw [Finsupp.prod, Finset.prod_eq_zero h0mem (by rw [hfZ_0, zero_pow ht0]), mul_zero]
        have hsum_eq : ∑ t ∈ Q.support, (πZ (monomial t (Q.coeff t))).coeff s =
            ∑ t ∈ Q.support, if t = s then Q.coeff t else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hmon t]
          by_cases hts : t = s
          · subst hts; simp [hs0, hs1, coeff_monomial]
          · split_ifs <;> simp [coeff_monomial, hts]
        rw [hsum_eq, Finset.sum_ite_eq']
        split_ifs with hsm
        · rfl
        · exact (Finsupp.notMem_support_iff.mp hsm).symm
      rw [← hev, hπZ_Q]
      rfl
    rw [hR_coeff]
    have hcases : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨
        (s 0 = 0 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
    rcases hcases with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ |
        ⟨hs0, hs1⟩
    · rw [hzero_ge2 hs0 hs1]
      have hne0 : ∀ j : Fin m, Finsupp.single j.succ.succ 1 + Finsupp.single 0 1 ≠ s :=
        fun j h ↦ by have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp [hs0] at this
      have hne1 : ∀ j : Fin m, Finsupp.single j.succ.succ 1 + Finsupp.single 1 1 ≠ s :=
        fun j h ↦ by have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hs1] at this
      have hne2 : Finsupp.single (0 : Fin (m + 2)) 2 ≠ s := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp [hs0] at this
      have hne3 : Finsupp.single (0 : Fin (m + 2)) 1 + Finsupp.single 1 1 ≠ s := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp [hs0] at this
      have hne4 : Finsupp.single (1 : Fin (m + 2)) 2 ≠ s := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hs1] at this
      simp [hne0, hne1, hne2, hne3, hne4]
    · have hs_eq : s = Finsupp.single 0 2 := by
        ext i
        refine Fin.cases (by simp [hs0]) (Fin.cases (by simp [hs1]) (fun j ↦ ?_)) i
        have hj0 : s j.succ.succ = 0 := by
          have hle : s j.succ.succ ≤ ∑ k : Fin m, s k.succ.succ :=
            Finset.single_le_sum (f := fun k : Fin m ↦ s k.succ.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        simp [hj0]
      subst hs_eq
      have hne0 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (0 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 2 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne1 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (1 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 2 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne3 : Finsupp.single (0 : Fin (m + 2)) 1 + Finsupp.single 1 1 ≠
          Finsupp.single 0 2 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp at this
      have hne4 : Finsupp.single (1 : Fin (m + 2)) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp at this
      simp [hne0, hne1, hne3, hne4, a]
    · have hs_eq : s = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext i
        refine Fin.cases (by simp [hs0]) (Fin.cases (by simp [hs1]) (fun j ↦ ?_)) i
        have hj0 : s j.succ.succ = 0 := by
          have hle : s j.succ.succ ≤ ∑ k : Fin m, s k.succ.succ :=
            Finset.single_le_sum (f := fun k : Fin m ↦ s k.succ.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        simp [hj0, h1_ne_ss]
      subst hs_eq
      have hne0 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (0 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      have hne1 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (1 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne2 : Finsupp.single (0 : Fin (m + 2)) 2 ≠
          Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp at this
      have hne4 : Finsupp.single (1 : Fin (m + 2)) 2 ≠
          Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      simp [hne0, hne1, hne2, hne4, b]
    · have hs_eq : s = Finsupp.single 1 2 := by
        ext i
        refine Fin.cases (by simp [hs0]) (Fin.cases (by simp [hs1]) (fun j ↦ ?_)) i
        have hj0 : s j.succ.succ = 0 := by
          have hle : s j.succ.succ ≤ ∑ k : Fin m, s k.succ.succ :=
            Finset.single_le_sum (f := fun k : Fin m ↦ s k.succ.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        simp [hj0, h1_ne_ss]
      subst hs_eq
      have hne0 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (0 : Fin (m + 2)) 1 ≠
            Finsupp.single 1 2 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne1 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (1 : Fin (m + 2)) 1 ≠
            Finsupp.single 1 2 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      have hne2 : Finsupp.single (0 : Fin (m + 2)) 2 ≠ Finsupp.single 1 2 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne3 : Finsupp.single (0 : Fin (m + 2)) 1 + Finsupp.single 1 1 ≠
          Finsupp.single 1 2 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      simp [hne0, hne1, hne2, hne3, c]
    · have hex : ∃ j₀ : Fin m, s j₀.succ.succ = 1 ∧ ∀ j ≠ j₀, s j.succ.succ = 0 := by
        have hsum1 : ∑ j : Fin m, s j.succ.succ = 1 := by omega
        obtain ⟨j₀, -, hj₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ j ∈ (Finset.univ : Finset (Fin m)), s j.succ.succ ≠ 0)
        have hj₀_le : s j₀.succ.succ ≤ 1 := by
          have := Finset.single_le_sum (f := fun k : Fin m ↦ s k.succ.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
          omega
        have hj₀_eq : s j₀.succ.succ = 1 := by omega
        refine ⟨j₀, hj₀_eq, fun j hj ↦ ?_⟩
        have hpair : s j₀.succ.succ + s j.succ.succ ≤ ∑ k : Fin m, s k.succ.succ := by
          have hsub : ({j₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin m ↦ s k.succ.succ) hsub
          rwa [Finset.sum_pair hj.symm] at hle
        omega
      obtain ⟨j₀, hj₀1, hj₀_other⟩ := hex
      have hs_eq : s = Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := by
        ext i
        refine Fin.cases (by simp [hs0]) (Fin.cases (by simp [hs1, hss_ne_1]) (fun j ↦ ?_)) i
        by_cases hj : j = j₀
        · subst hj; simp [hj₀1]
        · simp [hj₀_other j hj, hj]
      subst hs_eq
      have hne1 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (1 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      have hne2 : Finsupp.single (0 : Fin (m + 2)) 2 ≠
          Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne3 : Finsupp.single (0 : Fin (m + 2)) 1 + Finsupp.single 1 1 ≠
          Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      have hne4 : Finsupp.single (1 : Fin (m + 2)) 2 ≠
          Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      simp only [hne1, hne2, hne3, hne4, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j₀]
      · simp [add_comm]
      · intro j _ hjj
        have hne : Finsupp.single j.succ.succ 1 + Finsupp.single (0 : Fin (m + 2)) 1 ≠
            Finsupp.single 0 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
          have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f j.succ.succ) h
          simp [hjj] at this
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    · have hex : ∃ j₀ : Fin m, s j₀.succ.succ = 1 ∧ ∀ j ≠ j₀, s j.succ.succ = 0 := by
        have hsum1 : ∑ j : Fin m, s j.succ.succ = 1 := by omega
        obtain ⟨j₀, -, hj₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ j ∈ (Finset.univ : Finset (Fin m)), s j.succ.succ ≠ 0)
        have hj₀_le : s j₀.succ.succ ≤ 1 := by
          have := Finset.single_le_sum (f := fun k : Fin m ↦ s k.succ.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
          omega
        have hj₀_eq : s j₀.succ.succ = 1 := by omega
        refine ⟨j₀, hj₀_eq, fun j hj ↦ ?_⟩
        have hpair : s j₀.succ.succ + s j.succ.succ ≤ ∑ k : Fin m, s k.succ.succ := by
          have hsub : ({j₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin m ↦ s k.succ.succ) hsub
          rwa [Finset.sum_pair hj.symm] at hle
        omega
      obtain ⟨j₀, hj₀1, hj₀_other⟩ := hex
      have hs_eq : s = Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := by
        ext i
        refine Fin.cases (by simp [hs0]) (Fin.cases (by simp [hs1, hss_ne_1]) (fun j ↦ ?_)) i
        by_cases hj : j = j₀
        · subst hj; simp [hj₀1, h1_ne_ss]
        · simp [hj₀_other j hj, hj, h1_ne_ss]
      subst hs_eq
      have hne0 : ∀ j : Fin m,
          Finsupp.single j.succ.succ 1 + Finsupp.single (0 : Fin (m + 2)) 1 ≠
            Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := fun j h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne2 : Finsupp.single (0 : Fin (m + 2)) 2 ≠
          Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne3 : Finsupp.single (0 : Fin (m + 2)) 1 + Finsupp.single 1 1 ≠
          Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 0) h; simp at this
      have hne4 : Finsupp.single (1 : Fin (m + 2)) 2 ≠
          Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
        have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f 1) h; simp [hss_ne_1] at this
      simp only [hne0, hne2, hne3, hne4, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single j₀]
      · simp [add_comm]
      · intro j _ hjj
        have hne : Finsupp.single j.succ.succ 1 + Finsupp.single (1 : Fin (m + 2)) 1 ≠
            Finsupp.single 1 1 + Finsupp.single j₀.succ.succ 1 := fun h ↦ by
          have := congrArg (fun f : Fin (m + 2) →₀ ℕ ↦ f j.succ.succ) h
          simp [hjj, h1_ne_ss] at this
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
  · rw [hQ.coeff_eq_zero hdeg, hR_hom.coeff_eq_zero hdeg]

/-- For linearly independent `x, y ∈ linearForms σ K`, the ideal `Ideal.span {x, y ^ 2}` is
`(x, y)`-primary: if `s * f ∈ Ideal.span {x, y ^ 2}` with `s ∉ Ideal.span {x, y}`, then
`f ∈ Ideal.span {x, y ^ 2}`. -/
theorem mem_span_x_y_sq_of_mul_mem {σ K : Type*} [Field K]
    {x y s f : MvPolynomial σ K}
    (hx : x ∈ linearForms σ K) (hy : y ∈ linearForms σ K)
    (hind : LinearIndependent K ![x, y])
    (hs : s ∉ Ideal.span ({x, y} : Set (MvPolynomial σ K)))
    (hmem : s * f ∈ Ideal.span ({x, y ^ 2} : Set (MvPolynomial σ K))) :
    f ∈ Ideal.span ({x, y ^ 2} : Set (MvPolynomial σ K)) := by
  have hx0 : x ≠ 0 := by simpa using hind.ne_zero 0
  have hy0 : y ≠ 0 := by simpa using hind.ne_zero 1
  have hxy_prime : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).IsPrime :=
    isPrime_span_pair_linearForms hx hy
  have hsf_xy : s * f ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) := by
    have hle : Ideal.span ({x, y ^ 2} : Set (MvPolynomial σ K)) ≤ Ideal.span {x, y} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [sq]
        exact Ideal.mul_mem_left _ y
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hle hmem
  have hf_xy : f ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) :=
    (hxy_prime.mem_or_mem hsf_xy).resolve_left hs
  rw [Ideal.mem_span_pair] at hf_xy hmem
  obtain ⟨u, v, huv⟩ := hf_xy
  obtain ⟨a, b, hab⟩ := hmem
  have hprod : y * (s * v - b * y) ∈ Ideal.span ({x} : Set (MvPolynomial σ K)) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨a - s * u, ?_⟩
    linear_combination -hab + s * huv
  have hx_prime : (Ideal.span ({x} : Set (MvPolynomial σ K))).IsPrime :=
    (Ideal.span_singleton_prime hx0).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_mem_linearForms hx hx0))
  have hy_not_x : y ∉ Ideal.span ({x} : Set (MvPolynomial σ K)) := by
    intro hmemx
    rw [Ideal.mem_span_singleton] at hmemx
    obtain ⟨q, hq⟩ := hmemx
    have hq0 : q ≠ 0 := fun h0 ↦ hy0 (by rw [hq, h0, mul_zero])
    have hy_hom : y.IsHomogeneous 1 := hy
    have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hy_hom).of_mul_right hx0
    set dq := q.totalDegree
    have hsum : 1 + dq = 1 := MvPolynomial.IsHomogeneous.inj_right (hq ▸ hx.mul hdq) hy_hom hy0
    have hqC : q = C (constantCoeff q) :=
      (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
        q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
    exact (linearIndependent_pair_iff_not_proportional hx0).mp hind (constantCoeff q) (by
      rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul])
  have hsv_sub : s * v - b * y ∈ Ideal.span ({x} : Set (MvPolynomial σ K)) :=
    (hx_prime.mem_or_mem hprod).resolve_left hy_not_x
  have hsv_xy : s * v ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) := by
    have heq : s * v = (s * v - b * y) + b * y := by ring
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert x {y})) hsv_sub)
      (Ideal.mul_mem_left _ b
        (Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))))
  have hv_xy : v ∈ Ideal.span ({x, y} : Set (MvPolynomial σ K)) :=
    (hxy_prime.mem_or_mem hsv_xy).resolve_left hs
  rw [Ideal.mem_span_pair] at hv_xy
  obtain ⟨u', v', hv'⟩ := hv_xy
  rw [Ideal.mem_span_pair]
  refine ⟨u + u' * y, v', ?_⟩
  linear_combination huv + y * hv'

end CoordinateChangeAndBinaryFactoring

end Papers.arxiv_2203_05532

end
