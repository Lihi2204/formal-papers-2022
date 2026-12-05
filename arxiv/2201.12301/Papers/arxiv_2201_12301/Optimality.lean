module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2201_12301.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Kolmogorov and Remez Optimality Criteria

Formalizes Section 3.4 of `arXiv:2201.12301` (`main.tex`,
lines 541–730):
- `kolmogorov_criterion`, `kolmogorov_criterion_inf'`: Kolmogorov's criterion (lines 547–601).
- `complex_farkas_alternative`, `real_farkas_alternative`: Farkas–Gordan alternative and Note 1
  (lines 605–677), proved via `TauCeti.exists_forall_dual_pos_iff`.
- `remez_criterion`: Remez's optimality criterion (lines 681–711).
- `remez_caratheodory_support`, `remez_caratheodory_support_real`,
  `remez_caratheodory_support_complex`: Carathéodory support reduction (Note 2, line 713).
- `remez_criterion_real_sign`, `isBestCoeff_of_remez_on_subset`,
  `subsetChebError_eq_of_remez_on_subset`: sign form and subset sufficiency (Note 3,
  lines 715–729).

## Formalization Notes

* `main.tex:564` writes `\lambda = \max\{c / M^2, h / (2M)\}`, whereas lines 578 and 583
  require `\min\{c / M^2, h / (2M)\}` (and `\lambda = c / M^2` when `E = Finset.univ`).
* `main.tex:632,647,661` omit the exponent `2` in `v` and sum `v_*` up to `m` instead of `n`.
* `main.tex:693,697,703,707` write `\sum_{j \in E}` instead of `\sum_{j=1}^r`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2201_12301

section Kolmogorov

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma norm_sub_sq_rclike (z w : 𝕜) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * RCLike.re (w * star z) := by
  rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
    RCLike.normSq_sub]
  have hre : RCLike.re (z * (starRingEnd 𝕜) w) = RCLike.re (w * star z) := by
    rw [← RCLike.conj_re (z * (starRingEnd 𝕜) w)]
    change RCLike.re (star (z * star w)) = RCLike.re (w * star z)
    rw [star_mul, star_star, mul_comm]
  rw [hre]

/-- **Kolmogorov's criterion** for best uniform (`\ell^\infty`) vector approximation by columns of
a matrix `V : Matrix m n 𝕜` (`arXiv:2201.12301`, Sec. 3.4). -/
theorem kolmogorov_criterion [Fintype m] [Nonempty m] [Fintype n]
    (V : Matrix m n 𝕜) (a : m → 𝕜) (uhat : n → 𝕜) :
    IsBestCoeff V a uhat ↔
      ∀ u : n → 𝕜, ∃ j ∈ extremalResidualSet V a uhat,
        RCLike.re ((V *ᵥ u) j * star (a j - (V *ᵥ uhat) j)) ≤ 0 := by
  classical
  let E : Finset m := extremalResidualSet V a uhat
  have hE : E.Nonempty := extremalResidualSet_nonempty V a uhat
  constructor
  · intro hbest
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    let f : m → ℝ := fun j ↦ RCLike.re ((V *ᵥ u) j * star (a j - (V *ᵥ uhat) j))
    obtain ⟨j₀, hj₀E, hj₀min⟩ := E.exists_min_image f hE
    let c : ℝ := f j₀
    have hc_pos : 0 < c := hu j₀ hj₀E
    let G : ℝ := ‖a - V *ᵥ uhat‖
    let M : ℝ := ‖V *ᵥ u‖
    have hG_pos : 0 < G := by
      have hj₀_eq : ‖a j₀ - (V *ᵥ uhat) j₀‖ = G := mem_extremalResidualSet_iff.mp hj₀E
      refine hj₀_eq ▸ norm_pos_iff.mpr fun hzero ↦ hc_pos.ne' ?_
      simp only [c, f, hzero, star_zero, mul_zero, map_zero]
    have hM_pos : 0 < M := by
      refine norm_pos_iff.mpr fun hzero ↦ hc_pos.ne' ?_
      have hv0 : (V *ᵥ u) j₀ = 0 := congrFun hzero j₀
      simp only [c, f, hv0, zero_mul, map_zero]
    have hlam_exists : ∃ lam : ℝ, 0 < lam ∧ lam ≤ c / M ^ 2 ∧
        ∀ j ∉ E, ‖a j - (V *ᵥ uhat) j‖ + lam * M < G := by
      by_cases hEc : (Eᶜ : Finset m).Nonempty
      · obtain ⟨j₁, hj₁, hj₁max⟩ := (Eᶜ).exists_max_image (fun j ↦ ‖a j - (V *ᵥ uhat) j‖) hEc
        let G' : ℝ := ‖a j₁ - (V *ᵥ uhat) j₁‖
        have hG'_lt : G' < G := lt_of_le_of_ne (norm_le_pi_norm (a - V *ᵥ uhat) j₁)
          fun heq ↦ (Finset.mem_compl.mp hj₁) (mem_extremalResidualSet_iff.mpr heq)
        let h : ℝ := G - G'
        have hh_pos : 0 < h := sub_pos.mpr hG'_lt
        refine ⟨min (c / M ^ 2) (h / (2 * M)),
          lt_min (div_pos hc_pos (sq_pos_of_pos hM_pos)) (div_pos hh_pos (by positivity)),
          min_le_left _ _, fun j hj ↦ ?_⟩
        have hj_le : ‖a j - (V *ᵥ uhat) j‖ ≤ G' := hj₁max j (Finset.mem_compl.mpr hj)
        have hlamM : min (c / M ^ 2) (h / (2 * M)) * M ≤ h / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
            (by field_simp [hM_pos.ne'])
        linarith
      · refine ⟨c / M ^ 2, div_pos hc_pos (sq_pos_of_pos hM_pos), le_rfl, fun j hj ↦ ?_⟩
        exact absurd ⟨j, Finset.mem_compl.mpr hj⟩ hEc
    obtain ⟨lam, hlam_pos, hlam_le, hlam_notE⟩ := hlam_exists
    let w : n → 𝕜 := uhat + (lam : 𝕜) • u
    have hlam_norm (j : m) : ‖(lam : 𝕜) * (V *ᵥ u) j‖ ≤ lam * M := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V *ᵥ u) j) hlam_pos.le
    have hlt_all : ∀ j : m, ‖a j - (V *ᵥ w) j‖ < G := by
      intro j
      have hwj : a j - (V *ᵥ w) j = (a j - (V *ᵥ uhat) j) - (lam : 𝕜) * (V *ᵥ u) j := by
        simp [w, Matrix.mulVec_add, Matrix.mulVec_smul, RCLike.real_smul_eq_coe_mul,
          sub_add_eq_sub_sub]
      by_cases hjE : j ∈ E
      · have hj_norm : ‖a j - (V *ᵥ uhat) j‖ = G := mem_extremalResidualSet_iff.mp hjE
        have hre_ge :
            lam * c ≤ RCLike.re (((lam : 𝕜) * (V *ᵥ u) j) * star (a j - (V *ᵥ uhat) j)) := by
          rw [mul_assoc, RCLike.re_ofReal_mul]
          exact mul_le_mul_of_nonneg_left (hj₀min j hjE) hlam_pos.le
        have hlam_sq : (lam * M) ^ 2 ≤ lam * c := by
          have hM2 : lam * M ^ 2 ≤ c := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mp hlam_le
          calc
            (lam * M) ^ 2 = lam * (lam * M ^ 2) := by ring
            _ ≤ lam * c := mul_le_mul_of_nonneg_left hM2 hlam_pos.le
        have hnorm_sq : ‖(lam : 𝕜) * (V *ᵥ u) j‖ ^ 2 ≤ (lam * M) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hlam_norm j) 2
        have hsq_lt : ‖a j - (V *ᵥ w) j‖ ^ 2 < G ^ 2 := by
          rw [hwj, norm_sub_sq_rclike, hj_norm]
          linarith [mul_pos hlam_pos hc_pos]
        exact lt_of_pow_lt_pow_left₀ 2 hG_pos.le hsq_lt
      · calc
          ‖a j - (V *ᵥ w) j‖ = ‖(a j - (V *ᵥ uhat) j) - (lam : 𝕜) * (V *ᵥ u) j‖ := by rw [hwj]
          _ ≤ ‖a j - (V *ᵥ uhat) j‖ + ‖(lam : 𝕜) * (V *ᵥ u) j‖ := norm_sub_le _ _
          _ ≤ ‖a j - (V *ᵥ uhat) j‖ + lam * M := add_le_add_right (hlam_norm j) _
          _ < G := hlam_notE j hjE
    exact ((pi_norm_lt_iff hG_pos).mpr hlt_all).not_ge (isBestCoeff_iff.mp hbest w)
  · intro h
    rw [isBestCoeff_iff]
    intro w
    obtain ⟨j₀, hj₀E, hj₀le⟩ := h (w - uhat)
    have hj₀_eq : ‖a - V *ᵥ uhat‖ = ‖a j₀ - (V *ᵥ uhat) j₀‖ :=
      (mem_extremalResidualSet_iff.mp hj₀E).symm
    have hsub : a j₀ - (V *ᵥ w) j₀ = (a j₀ - (V *ᵥ uhat) j₀) - (V *ᵥ (w - uhat)) j₀ := by
      simp [Matrix.mulVec_sub]
    have hsq_le : ‖a j₀ - (V *ᵥ uhat) j₀‖ ^ 2 ≤ ‖a j₀ - (V *ᵥ w) j₀‖ ^ 2 := by
      conv_rhs => rw [hsub, norm_sub_sq_rclike]
      linarith [sq_nonneg ‖(V *ᵥ (w - uhat)) j₀‖]
    exact hj₀_eq.le.trans ((le_of_sq_le_sq hsq_le (norm_nonneg _)).trans
      (norm_le_pi_norm (a - V *ᵥ w) j₀))

/-- Infimum formulation of **Kolmogorov's criterion** matching `\min_{j \in E} \le 0`
(`arXiv:2201.12301`, Sec. 3.4). -/
theorem kolmogorov_criterion_inf' [Fintype m] [Nonempty m] [Fintype n]
    (V : Matrix m n 𝕜) (a : m → 𝕜) (uhat : n → 𝕜) :
    IsBestCoeff V a uhat ↔
      ∀ u : n → 𝕜,
        (extremalResidualSet V a uhat).inf' (extremalResidualSet_nonempty V a uhat)
          (fun j ↦ RCLike.re ((V *ᵥ u) j * star (a j - (V *ᵥ uhat) j))) ≤ 0 := by
  simp only [kolmogorov_criterion, Finset.inf'_le_iff]

end Kolmogorov

section FarkasAndRemez

variable {𝕜 ι κ m n : Type*} [RCLike 𝕜]

private lemma dual_real_pi_iff [Fintype κ] (U : Matrix ι κ 𝕜) :
    (∃ y : Module.Dual ℝ (κ → 𝕜), ∀ i : ι, 0 < y (U i)) ↔
      ∃ c : κ → 𝕜, ∀ i : ι, 0 < RCLike.re (∑ j : κ, c j * U i j) := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    let c : κ → 𝕜 :=
      fun j ↦ (y (Pi.single j (1 : 𝕜)) : 𝕜) - RCLike.I * (y (Pi.single j (RCLike.I : 𝕜)) : 𝕜)
    refine ⟨c, fun i ↦ ?_⟩
    have hre_eq : RCLike.re (∑ j : κ, c j * U i j) = y (U i) := by
      have hdecomp : U i = ∑ j : κ,
          (RCLike.re (U i j) • (Pi.single j (1 : 𝕜) : κ → 𝕜) +
            RCLike.im (U i j) • (Pi.single j (RCLike.I : 𝕜) : κ → 𝕜)) := by
        ext k
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_ite, smul_zero,
          Pi.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
      calc
        RCLike.re (∑ j : κ, c j * U i j) = ∑ j : κ, RCLike.re (c j * U i j) := map_sum _ _ _
        _ = ∑ j : κ, (y (Pi.single j (1 : 𝕜)) * RCLike.re (U i j) +
              y (Pi.single j (RCLike.I : 𝕜)) * RCLike.im (U i j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [c, sub_mul, map_sub, RCLike.re_ofReal_mul, mul_assoc, RCLike.I_mul_re,
            RCLike.im_ofReal_mul, sub_neg_eq_add]
        _ = y (U i) := by
          conv_rhs => rw [hdecomp]
          simp [map_sum, map_add, map_smul, smul_eq_mul, mul_comm]
    exact hre_eq.symm ▸ hy i
  · rintro ⟨c, hc⟩
    let y : Module.Dual ℝ (κ → 𝕜) :=
      { toFun := fun v ↦ RCLike.re (∑ j : κ, c j * v j)
        map_add' := fun u v ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, RingHom.id_apply, smul_eq_mul]
          have hsum : ∑ j : κ, c j * ((r : 𝕜) * v j) = (r : 𝕜) * ∑ j : κ, c j * v j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum, RCLike.re_ofReal_mul] }
    exact ⟨y, hc⟩

/-- **Complex Farkas–Gordan alternative** over any `[RCLike 𝕜]` (`arXiv:2201.12301`, Sec. 3.4,
Lemma and Note 1). -/
theorem complex_farkas_alternative [Fintype ι] [Fintype κ] (U : Matrix ι κ 𝕜) :
    (∃ δ : ι → ℝ, (∀ i, 0 ≤ δ i) ∧ (∃ i, 0 < δ i) ∧
        ∀ j : κ, ∑ i : ι, (δ i : 𝕜) * U i j = 0) ↔
      ¬ ∃ c : κ → 𝕜, ∀ i : ι, 0 < RCLike.re (∑ j : κ, c j * U i j) := by
  rw [← dual_real_pi_iff U, TauCeti.exists_forall_dual_pos_iff (K := ℝ) U]
  push Not
  constructor
  · rintro ⟨δ, hδ_nonneg, ⟨i₀, hi₀⟩, hδ_sum⟩
    refine ⟨δ, hδ_nonneg, ?_, fun h0 ↦ lt_irrefl 0 (by simp [h0] at hi₀)⟩
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
      Pi.zero_apply] using hδ_sum j
  · rintro ⟨δ, hδ_nonneg, hδ_sum, hδ_ne⟩
    have hpos : ∃ i, 0 < δ i := by
      by_contra hnone
      push Not at hnone
      exact hδ_ne (funext fun i ↦ le_antisymm (hnone i) (hδ_nonneg i))
    refine ⟨δ, hδ_nonneg, hpos, fun j ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
      Pi.zero_apply] using congrFun hδ_sum j

/-- **Real Farkas–Gordan alternative** (`arXiv:2201.12301`, Sec. 3.4, Note 1). -/
theorem real_farkas_alternative [Fintype ι] [Fintype κ] (U : Matrix ι κ ℝ) :
    (∃ δ : ι → ℝ, (∀ i, 0 ≤ δ i) ∧ (∃ i, 0 < δ i) ∧ ∀ j : κ, ∑ i : ι, δ i * U i j = 0) ↔
      ¬ ∃ c : κ → ℝ, ∀ i : ι, 0 < ∑ j : κ, c j * U i j := by
  simpa using complex_farkas_alternative (𝕜 := ℝ) U

/-- **Remez's optimality criterion** for best uniform approximation by columns of
`V : Matrix m n 𝕜` (`arXiv:2201.12301`, Sec. 3.4). -/
theorem remez_criterion [Fintype m] [Nonempty m] [Fintype n]
    (V : Matrix m n 𝕜) (a : m → 𝕜) (uhat : n → 𝕜) :
    IsBestCoeff V a uhat ↔
      ∃ δ : m → ℝ,
        (∀ k ∈ extremalResidualSet V a uhat, 0 ≤ δ k) ∧
        (∃ k ∈ extremalResidualSet V a uhat, 0 < δ k) ∧
        ∀ j : n, ∑ k ∈ extremalResidualSet V a uhat,
          (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j = 0 := by
  classical
  let E : Finset m := extremalResidualSet V a uhat
  let U : Matrix E n 𝕜 := fun k j ↦ star (a k.1 - (V *ᵥ uhat) k.1) * V k.1 j
  have hkolm : IsBestCoeff V a uhat ↔ ¬ ∃ c : n → 𝕜, ∀ k : E,
      0 < RCLike.re (∑ j : n, c j * U k j) := by
    rw [kolmogorov_criterion]
    have hsum : ∀ (c : n → 𝕜) (k : m),
        (V *ᵥ c) k * star (a k - (V *ᵥ uhat) k) =
          ∑ j : n, c j * (star (a k - (V *ᵥ uhat) k) * V k j) := fun c k ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    constructor
    · rintro h ⟨c, hc⟩
      obtain ⟨k, hkE, hle⟩ := h c
      have hpos := hc ⟨k, hkE⟩
      simp only [U, ← hsum c k] at hpos
      exact hle.not_gt hpos
    · intro h c
      by_contra hnot
      push Not at hnot
      exact h ⟨c, fun k ↦ by simpa only [U, ← hsum c k.1] using hnot k.1 k.2⟩
  rw [hkolm, ← complex_farkas_alternative U]
  constructor
  · rintro ⟨δ', hδ'_nonneg, ⟨k₀, hk₀pos⟩, hδ'_sum⟩
    let δ : m → ℝ := fun k ↦ if hk : k ∈ E then δ' ⟨k, hk⟩ else 0
    have hδ_eq : ∀ k (hk : k ∈ E), δ k = δ' ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
    refine ⟨δ, fun k hk ↦ (hδ_eq k hk).symm ▸ hδ'_nonneg ⟨k, hk⟩,
      ⟨k₀.1, k₀.2, (hδ_eq k₀.1 k₀.2).symm ▸ hk₀pos⟩, fun j ↦ ?_⟩
    have hsum_eq : ∑ k ∈ E, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j =
        ∑ k : E, (δ' k : 𝕜) * U k j := by
      rw [← Finset.sum_coe_sort E]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hδ_eq k.1 k.2, mul_assoc]
    exact hsum_eq.trans (hδ'_sum j)
  · rintro ⟨δ, hδ_nonneg, ⟨k₀, hk₀E, hk₀pos⟩, hδ_sum⟩
    refine ⟨fun k ↦ δ k.1, fun k ↦ hδ_nonneg k.1 k.2, ⟨⟨k₀, hk₀E⟩, hk₀pos⟩, fun j ↦ ?_⟩
    have hsum_eq : ∑ k : E, (δ k.1 : 𝕜) * U k j =
        ∑ k ∈ E, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j := by
      rw [← Finset.sum_coe_sort E]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [U, mul_assoc]
    exact hsum_eq.trans (hδ_sum j)

/-- Sign-multiplier formulation of **Remez's criterion** in the real case (`arXiv:2201.12301`,
Sec. 3.4, Note 3). -/
theorem remez_criterion_real_sign [Fintype m] [Nonempty m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (uhat : n → ℝ) :
    IsBestCoeff V a uhat ↔
      ∃ δ : m → ℝ,
        (∀ k ∈ extremalResidualSet V a uhat, 0 ≤ δ k) ∧
        (∃ k ∈ extremalResidualSet V a uhat, 0 < δ k) ∧
        ∀ j : n, ∑ k ∈ extremalResidualSet V a uhat,
          δ k * Real.sign (a k - (V *ᵥ uhat) k) * V k j = 0 := by
  let G : ℝ := ‖a - V *ᵥ uhat‖
  rcases eq_or_ne G 0 with hG0 | hGne
  · have hzero : ∀ k : m, a k - (V *ᵥ uhat) k = 0 := fun k ↦
      norm_eq_zero.mp (le_antisymm ((norm_le_pi_norm (a - V *ᵥ uhat) k).trans_eq hG0)
        (norm_nonneg _))
    rw [remez_criterion]
    exact ⟨fun ⟨δ, h1, h2, _⟩ ↦ ⟨δ, h1, h2, fun j ↦ by simp [hzero]⟩,
      fun ⟨δ, h1, h2, _⟩ ↦ ⟨δ, h1, h2, fun j ↦ by simp [hzero]⟩⟩
  · have hG_pos : 0 < G := lt_of_le_of_ne (norm_nonneg _) hGne.symm
    have hsign_eq : ∀ k ∈ extremalResidualSet V a uhat,
        a k - (V *ᵥ uhat) k = G * Real.sign (a k - (V *ᵥ uhat) k) := by
      intro k hk
      have hk_abs : |a k - (V *ᵥ uhat) k| = G := by
        simpa [Real.norm_eq_abs] using mem_extremalResidualSet_iff.mp hk
      rcases lt_trichotomy (a k - (V *ᵥ uhat) k) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, mul_neg_one, ← hk_abs, abs_of_neg hlt, neg_neg]
      · exact absurd (by simpa [heq] using hk_abs.symm) hGne
      · rw [Real.sign_of_pos hgt, mul_one, ← hk_abs, abs_of_pos hgt]
    rw [remez_criterion]
    constructor
    · rintro ⟨δ, h1, ⟨k₀, hk₀, hpos⟩, hsum⟩
      refine ⟨fun k ↦ δ k * G, fun k hk ↦ mul_nonneg (h1 k hk) hG_pos.le,
        ⟨k₀, hk₀, mul_pos hpos hG_pos⟩, fun j ↦ ?_⟩
      have hterm : ∑ k ∈ extremalResidualSet V a uhat,
          (δ k * G) * Real.sign (a k - (V *ᵥ uhat) k) * V k j =
          ∑ k ∈ extremalResidualSet V a uhat,
            (δ k : ℝ) * star (a k - (V *ᵥ uhat) k) * V k j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [star_trivial]
        conv_rhs => rw [hsign_eq k hk]
        ring
      exact hterm.trans (hsum j)
    · rintro ⟨δ, h1, ⟨k₀, hk₀, hpos⟩, hsum⟩
      refine ⟨fun k ↦ δ k / G, fun k hk ↦ div_nonneg (h1 k hk) hG_pos.le,
        ⟨k₀, hk₀, div_pos hpos hG_pos⟩, fun j ↦ ?_⟩
      have hterm : ∑ k ∈ extremalResidualSet V a uhat,
          ((δ k / G : ℝ) : ℝ) * star (a k - (V *ᵥ uhat) k) * V k j =
          ∑ k ∈ extremalResidualSet V a uhat,
            δ k * Real.sign (a k - (V *ᵥ uhat) k) * V k j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [star_trivial]
        conv_lhs => rw [hsign_eq k hk]
        field_simp [hGne]
      exact hterm.trans (hsum j)

end FarkasAndRemez

section SupportAndSubsets

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Note 3 (`arXiv:2201.12301`, Sec. 3.4): if `T ⊆ extremalResidualSet V a uhat` satisfies the
Remez condition with nonnegative multipliers not all zero on `T`, then `uhat` is already a
global best coefficient vector. -/
theorem isBestCoeff_of_remez_on_subset [Fintype m] [Fintype n]
    {V : Matrix m n 𝕜} {a : m → 𝕜} {uhat : n → 𝕜} {T : Finset m}
    (hT : T ⊆ extremalResidualSet V a uhat) {δ : m → ℝ}
    (hδ_nonneg : ∀ k ∈ T, 0 ≤ δ k) (hδ_pos : ∃ k ∈ T, 0 < δ k)
    (hδ_sum : ∀ j : n, ∑ k ∈ T, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j = 0) :
    IsBestCoeff V a uhat := by
  classical
  obtain ⟨k₀, hk₀T, hk₀_pos⟩ := hδ_pos
  have : Nonempty m := ⟨k₀⟩
  rw [remez_criterion]
  let δ' : m → ℝ := fun k ↦ if k ∈ T then δ k else 0
  refine ⟨δ', fun k _ ↦ ?_, ⟨k₀, hT hk₀T, by simpa [δ', hk₀T] using hk₀_pos⟩, fun j ↦ ?_⟩
  · by_cases hk : k ∈ T
    · simpa [δ', hk] using hδ_nonneg k hk
    · simp [δ', hk]
  · have hterm (k : m) : (δ' k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j =
        if k ∈ T then (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j else 0 := by
      by_cases hk : k ∈ T <;> simp [δ', hk]
    have hfilt : (extremalResidualSet V a uhat).filter (fun k ↦ k ∈ T) = T :=
      Finset.ext fun k ↦ by simpa only [Finset.mem_filter, and_iff_right_iff_imp] using @hT k
    simp_rw [hterm, ← Finset.sum_filter, hfilt]
    exact hδ_sum j

/-- Note 3 (`arXiv:2201.12301`, Sec. 3.4): if `T ⊆ extremalResidualSet V a uhat` satisfies the
Remez condition with nonnegative multipliers not all zero on `T`, then `uhat` is a best
coefficient vector for `(subMatrix V T, subVec a T)` and
`subsetChebError V a T = chebApproxError V a`. -/
theorem subsetChebError_eq_of_remez_on_subset [Fintype m] [Fintype n]
    {V : Matrix m n 𝕜} {a : m → 𝕜} {uhat : n → 𝕜} {T : Finset m}
    (hT : T ⊆ extremalResidualSet V a uhat) {δ : m → ℝ}
    (hδ_nonneg : ∀ k ∈ T, 0 ≤ δ k) (hδ_pos : ∃ k ∈ T, 0 < δ k)
    (hδ_sum : ∀ j : n, ∑ k ∈ T, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j = 0) :
    IsBestCoeff (subMatrix V T) (subVec a T) uhat ∧
      subsetChebError V a T = chebApproxError V a := by
  obtain ⟨k₀, hk₀T, hk₀_pos⟩ := hδ_pos
  have : Nonempty T := ⟨⟨k₀, hk₀T⟩⟩
  have hnorm_sub : ‖subVec a T - subMatrix V T *ᵥ uhat‖ = ‖a - V *ᵥ uhat‖ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      simp only [Pi.sub_apply, subVec_apply, subMatrix_mulVec]
      exact (mem_extremalResidualSet_iff.mp (hT k.2)).le
    · rw [← mem_extremalResidualSet_iff.mp (hT hk₀T)]
      simpa only [Pi.sub_apply, subVec_apply, subMatrix_mulVec] using
        norm_le_pi_norm (subVec a T - subMatrix V T *ᵥ uhat) ⟨k₀, hk₀T⟩
  have hE_sub : extremalResidualSet (subMatrix V T) (subVec a T) uhat = Finset.univ := by
    ext k
    simp only [mem_extremalResidualSet_iff, Finset.mem_univ, iff_true, subVec_apply,
      subMatrix_mulVec, hnorm_sub]
    exact mem_extremalResidualSet_iff.mp (hT k.2)
  have hbest_sub : IsBestCoeff (subMatrix V T) (subVec a T) uhat := by
    rw [remez_criterion]
    refine ⟨fun k ↦ δ k.1, fun k _ ↦ hδ_nonneg k.1 k.2,
      ⟨⟨k₀, hk₀T⟩, hE_sub ▸ Finset.mem_univ _, hk₀_pos⟩, fun j ↦ ?_⟩
    rw [hE_sub]
    simp only [subVec_apply, subMatrix_mulVec, subMatrix_apply]
    exact (Finset.sum_coe_sort T
      (fun k ↦ (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j)).trans (hδ_sum j)
  have hbest_full : IsBestCoeff V a uhat :=
    isBestCoeff_of_remez_on_subset hT hδ_nonneg ⟨k₀, hk₀T, hk₀_pos⟩ hδ_sum
  refine ⟨hbest_sub, ?_⟩
  rw [subsetChebError_def, ← hbest_sub.norm_sub_mulVec_eq, hnorm_sub,
    hbest_full.norm_sub_mulVec_eq]

/-- **Carathéodory support reduction** for Remez's criterion (`arXiv:2201.12301`, Sec. 3.4,
Note 2): every optimal `uhat` admits an extremal subset `T` of cardinality between `1` and
`Module.finrank ℝ (n → 𝕜) + 1` with `subsetChebError V a T = chebApproxError V a` and strictly
positive Remez multipliers on `T`. -/
theorem remez_caratheodory_support [Fintype m] [Nonempty m] [Fintype n]
    {V : Matrix m n 𝕜} {a : m → 𝕜} {uhat : n → 𝕜} (hu : IsBestCoeff V a uhat) :
    ∃ T : Finset m,
      T ⊆ extremalResidualSet V a uhat ∧
      1 ≤ T.card ∧
      T.card ≤ Module.finrank ℝ (n → 𝕜) + 1 ∧
      subsetChebError V a T = chebApproxError V a ∧
      ∃ δ : m → ℝ, (∀ k ∈ T, 0 < δ k) ∧
        ∀ j : n, ∑ k ∈ T, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j = 0 := by
  classical
  let E : Finset m := extremalResidualSet V a uhat
  obtain ⟨δ₀, hδ₀_nonneg, ⟨k₀, hk₀E, hk₀_pos⟩, hδ₀_sum⟩ := (remez_criterion V a uhat).mp hu
  let S : ℝ := ∑ k ∈ E, δ₀ k
  have hS_pos : 0 < S := Finset.sum_pos' hδ₀_nonneg ⟨k₀, hk₀E, hk₀_pos⟩
  let w₀ : m → ℝ := fun k ↦ δ₀ k / S
  let zVec : m → (n → 𝕜) := fun k j ↦ star (a k - (V *ᵥ uhat) k) * V k j
  have hsum_zero : ∑ k ∈ E, w₀ k • zVec k = (0 : n → 𝕜) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, Pi.zero_apply,
      w₀, zVec]
    have hpull : ∑ k ∈ E, ((δ₀ k / S : ℝ) : 𝕜) * (star (a k - (V *ᵥ uhat) k) * V k j) =
        ((S⁻¹ : ℝ) : 𝕜) * ∑ k ∈ E, (δ₀ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul, RCLike.ofReal_mul]; ring
    rw [hpull, hδ₀_sum j, mul_zero]
  have h0_mem : (0 : n → 𝕜) ∈ convexHull ℝ (zVec '' (E : Set m)) := by
    rw [← hsum_zero]
    exact (convex_convexHull ℝ (zVec '' (E : Set m))).sum_mem
      (fun k hk ↦ div_nonneg (hδ₀_nonneg k hk) hS_pos.le)
      (by simp only [w₀, ← Finset.sum_div]; exact div_self hS_pos.ne')
      fun k hk ↦ subset_convexHull ℝ _ ⟨k, hk, rfl⟩
  obtain ⟨ι, (_ : Fintype ι), z, w, hz_range, haff, hw_pos, hw_sum, hsum_z⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  have hpre : ∀ i : ι, ∃ k ∈ E, zVec k = z i := fun i ↦ hz_range ⟨i, rfl⟩
  let idx : ι → m := fun i ↦ Classical.choose (hpre i)
  have hidx_eq : ∀ i : ι, zVec (idx i) = z i := fun i ↦ (Classical.choose_spec (hpre i)).2
  have hidx_inj : Function.Injective idx := fun i₁ i₂ heq ↦
    haff.injective (by rw [← hidx_eq i₁, ← hidx_eq i₂, heq])
  let T : Finset m := Finset.univ.image idx
  have hT_sub : T ⊆ E := fun k hk ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact (Classical.choose_spec (hpre i)).1
  have hT_card : T.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ]
  have hι_ne : Nonempty ι := by
    by_contra hnone
    have : IsEmpty ι := not_nonempty_iff.mp hnone
    simp [Finset.sum_empty] at hw_sum
  have hcard_ge : 1 ≤ T.card := hT_card ▸ Fintype.card_pos
  have hcard_le : T.card ≤ Module.finrank ℝ (n → 𝕜) + 1 :=
    hT_card ▸ haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let δ : m → ℝ := fun k ↦ ∑ i : ι, if idx i = k then w i else 0
  have hδ_eq (i : ι) : δ (idx i) = w i := by
    simp only [δ, hidx_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hδ_pos : ∀ k ∈ T, 0 < δ k := fun k hk ↦ by
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hk
    exact (hδ_eq i₀).symm ▸ hw_pos i₀
  have hδ_sum : ∀ j : n, ∑ k ∈ T, (δ k : 𝕜) * star (a k - (V *ᵥ uhat) k) * V k j = 0 := by
    intro j
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hidx_inj h)]
    have hterm : ∀ i : ι,
        (δ (idx i) : 𝕜) * star (a (idx i) - (V *ᵥ uhat) (idx i)) * V (idx i) j =
          (w i : 𝕜) * z i j := fun i ↦ by
      rw [hδ_eq i, mul_assoc]
      change (w i : 𝕜) * zVec (idx i) j = (w i : 𝕜) * z i j
      rw [hidx_eq i]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simpa only [Finset.sum_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
      Pi.zero_apply] using congrFun hsum_z j
  obtain ⟨i₀⟩ := hι_ne
  have hi₀T : idx i₀ ∈ T := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  have hsub_err : subsetChebError V a T = chebApproxError V a :=
    (subsetChebError_eq_of_remez_on_subset hT_sub (fun k hk ↦ (hδ_pos k hk).le)
      ⟨idx i₀, hi₀T, hδ_pos _ hi₀T⟩ hδ_sum).2
  exact ⟨T, hT_sub, hcard_ge, hcard_le, hsub_err, δ, hδ_pos, hδ_sum⟩

/-- Real specialization of **Carathéodory support reduction** (`1 ≤ T.card ≤ Fintype.card n + 1`,
`arXiv:2201.12301`, Sec. 3.4, Note 2). -/
theorem remez_caratheodory_support_real [Fintype m] [Nonempty m] [Fintype n]
    {V : Matrix m n ℝ} {a : m → ℝ} {uhat : n → ℝ} (hu : IsBestCoeff V a uhat) :
    ∃ T : Finset m,
      T ⊆ extremalResidualSet V a uhat ∧
      1 ≤ T.card ∧
      T.card ≤ Fintype.card n + 1 ∧
      subsetChebError V a T = chebApproxError V a ∧
      ∃ δ : m → ℝ, (∀ k ∈ T, 0 < δ k) ∧
        ∀ j : n, ∑ k ∈ T, δ k * (a k - (V *ᵥ uhat) k) * V k j = 0 := by
  simpa only [Module.finrank_pi, RCLike.ofReal_real_eq_id, id_eq, star_trivial] using
    remez_caratheodory_support hu

/-- Complex specialization of **Carathéodory support reduction**
(`1 ≤ T.card ≤ 2 * Fintype.card n + 1`, `arXiv:2201.12301`, Sec. 3.4, Note 2). -/
theorem remez_caratheodory_support_complex [Fintype m] [Nonempty m] [Fintype n]
    {V : Matrix m n ℂ} {a : m → ℂ} {uhat : n → ℂ} (hu : IsBestCoeff V a uhat) :
    ∃ T : Finset m,
      T ⊆ extremalResidualSet V a uhat ∧
      1 ≤ T.card ∧
      T.card ≤ 2 * Fintype.card n + 1 ∧
      subsetChebError V a T = chebApproxError V a ∧
      ∃ δ : m → ℝ, (∀ k ∈ T, 0 < δ k) ∧
        ∀ j : n, ∑ k ∈ T, (δ k : ℂ) * star (a k - (V *ᵥ uhat) k) * V k j = 0 := by
  have hdim : Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [Nat.mul_comm]
  obtain ⟨T, hT, h1, h2, h3, δ, hpos, hsum⟩ := remez_caratheodory_support hu
  exact ⟨T, hT, h1, h2.trans_eq (by rw [hdim]), h3, δ, hpos, hsum⟩

end SupportAndSubsets

end Papers.arxiv_2201_12301
