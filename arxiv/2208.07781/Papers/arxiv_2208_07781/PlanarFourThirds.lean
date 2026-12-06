module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Note on the pinned distance
   problem over finite fields", arXiv:2208.07781, https://arxiv.org/abs/2208.07781v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07781.PinnedCounting

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Planar Four-Thirds Distance Bound and Circle Restriction (`arXiv:2208.07781`)

This module proves the explicit planar `4 / 3` distance theorem of
Chapman–Erdoğan–Hart–Iosevich–Koh, the positivity, asymptotic limit, and
uniform positive lower bound of the explicit coefficient `C_q`, and the uniform planar `4 / 3`
distance proportion corollary from Section 1 of Doowon Koh, *Note on the pinned distance problem
over finite fields* (`arXiv:2208.07781v1`), under standard Lean axioms.

The proof establishes the discrete planar circle `L⁴` restriction / spectral mass estimate via
two-circle intersection bounds, derives the exact planar second-moment identity for distance
multiplicities via Gauss sums and Parseval's identity, and performs the sharp polynomial second-
moment comparison in both residue classes `q ≡ 3 (mod 4)` and `q ≡ 1 (mod 4)`.

## Main declarations

- **Planar circle `L⁴` restriction and second-moment decomposition**:
  - `Papers.arxiv_2208_07781.sphereSpectralMass_le_sqrt_three`: planar circle spectral mass
    bound `M_j ≤ √3 * |E| ^ (3 / 2) / |F| ^ 3` for nonzero quadratic radii `j ≠ 0`.
  - `Papers.arxiv_2208_07781.sum_distCount_sq_planar_eq`: exact planar second-moment identity for
    `∑ t : F, N_t(E, E)²`.
  - `Papers.arxiv_2208_07781.sum_ne_zero_distCount_sq_planar_le`: nonzero-distance second-moment
    upper bound in terms of `N_0(E, E)` and `M_0`.
  - `Papers.arxiv_2208_07781.sub_distCount_zero_sq_le_card_distanceSet_mul`: Cauchy–Schwarz lower
    bound relating `(|E|² - N_0(E, E))²` to `|distanceSet E|`.
- **Explicit planar `4 / 3` distance bounds and `C_q` asymptotics**:
  - `Papers.arxiv_2208_07781.cehikConst`, `Papers.arxiv_2208_07781.cehikConst_def`,
    `Papers.arxiv_2208_07781.cehikConst_pos`: explicit constant
    `C_q = (1 - 2 * q⁻¹)² / (1 + √3 - √3 * q ^ (-2 / 3))` and its positivity for `q ≥ 3`.
  - `Papers.arxiv_2208_07781.theorem_1_2_mod_four_eq_three`,
    `Papers.arxiv_2208_07781.theorem_1_2_mod_four_eq_one`,
    `Papers.arxiv_2208_07781.theorem_1_2_wolff_planar`: explicit planar `4 / 3` distance bounds
    on `distanceSet E` for `|F| ≡ 3 (mod 4)` and `|F| ≡ 1 (mod 4)`.
  - `Papers.arxiv_2208_07781.tendsto_cehikConst_atTop`,
    `Papers.arxiv_2208_07781.cehikConst_ge_of_three_le`,
    `Papers.arxiv_2208_07781.exists_pos_lower_bound_cehikConst`,
    `Papers.arxiv_2208_07781.corollary_1_3_planar_four_thirds`: convergence of `C_q` to
    `1 / (1 + √3)`, uniform positive lower bound for `q ≥ 3`, and uniform `|Δ(E)| ~ q` corollary.
- **Concrete non-vacuity witnesses**:
  - `Papers.arxiv_2208_07781.witness_theorem_1_2_zmod_three`,
    `Papers.arxiv_2208_07781.witness_theorem_1_2_zmod_five`,
    `Papers.arxiv_2208_07781.witness_theorem_1_2_zmod_thirteen`.

## Source correspondence

- `main.tex` (`arXiv:2208.07781v1`, Section 1):
  - Theorem 1.2 (`\label{wolffin2d}`, lines 107–114): `cehikConst`,
    `theorem_1_2_mod_four_eq_three`, `theorem_1_2_mod_four_eq_one`, `theorem_1_2_wolff_planar`.
  - Positivity, limit, and uniform lower bound of `C_q` (line 116) and Corollary 1.3 (lines
    117–119): `cehikConst_pos`, `tendsto_cehikConst_atTop`, `cehikConst_ge_of_three_le`,
    `exists_pos_lower_bound_cehikConst`, `corollary_1_3_planar_four_thirds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07781

open PaperLib

/-! ### Planar circle `L⁴` restriction and spectral mass bound -/

section PlanarRestriction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma card_add_fiber_sphere_two_le_two (hF : ringChar F ≠ 2) {j : F} (hj : j ≠ 0)
    {u : Fin 2 → F} (hu : u ≠ 0) :
    (((FiniteFieldDistance.sphere 2 j ×ˢ FiniteFieldDistance.sphere 2 j).filter
      (fun p ↦ p.1 + p.2 = u)).card) ≤ 2 := by
  let S := FiniteFieldDistance.sphere 2 j
  let fib := (S ×ˢ S).filter (fun p ↦ p.1 + p.2 = u)
  let g : (Fin 2 → F) × (Fin 2 → F) → F × F := fun p ↦ (p.1 0, p.1 1)
  have hg_inj : Set.InjOn g fib := fun p hp q hq heq ↦ by
    have h1 : p.1 = q.1 := by
      ext i; fin_cases i <;> [exact (Prod.mk.inj heq).1; exact (Prod.mk.inj heq).2]
    exact Prod.ext h1 (by rw [eq_sub_of_add_eq' (Finset.mem_filter.mp hp).2, h1,
      ← eq_sub_of_add_eq' (Finset.mem_filter.mp hq).2])
  have hsub : fib.image g ⊆
      PlanarDistance.planarCircleAt 0 j ∩ PlanarDistance.planarCircleAt (u 0, u 1) j := by
    intro z hz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    rw [Finset.mem_inter, PlanarDistance.mem_planarCircleAt_iff,
      PlanarDistance.mem_planarCircleAt_iff, sub_zero,
      ← FiniteFieldDistance.quadNormSq_fin_two_eq_planarNormSq]
    refine ⟨FiniteFieldDistance.mem_sphere_iff.mp hp1, ?_⟩
    change PlanarDistance.planarNormSq (((p.1 - u) 0, (p.1 - u) 1)) = j
    rw [← FiniteFieldDistance.quadNormSq_fin_two_eq_planarNormSq,
      FiniteFieldDistance.quadNormSq_sub_comm, ← eq_sub_of_add_eq' hp_sum]
    exact FiniteFieldDistance.mem_sphere_iff.mp hp2
  have hc_ne : (0 : F × F) ≠ (u 0, u 1) := fun h0 ↦ hu <| by
    ext i; fin_cases i <;> [exact ((Prod.mk.inj h0).1).symm; exact ((Prod.mk.inj h0).2).symm]
  exact (Finset.card_image_of_injOn hg_inj).symm.trans_le
    ((Finset.card_le_card hsub).trans (PlanarDistance.card_inter_planarCircleAt_le_two hF hj hc_ne))

omit [DecidableEq F] in
private lemma vecFourier_sum_mul_addChar_two {e : AddChar F ℂ} (he : e.IsPrimitive)
    (h : (Fin 2 → F) → ℂ) (k : Fin 2 → F) :
    FiniteFieldDistance.vecFourier e (fun y ↦ ∑ m : Fin 2 → F, e (m ⬝ᵥ y) * h m) k = h k := by
  classical
  have hq2 : ((Fintype.card F : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [FiniteFieldDistance.vecFourier_def]
  have hsw : ∑ y : Fin 2 → F, (∑ m : Fin 2 → F, e (m ⬝ᵥ y) * h m) * e (-(y ⬝ᵥ k)) =
      ∑ m : Fin 2 → F, h m * ∑ y : Fin 2 → F, e (y ⬝ᵥ (m - k)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_comm m y]; ring
  rw [hsw]; simp_rw [FiniteFieldDistance.sum_addChar_dotProduct_eq_ite he]
  rw [show ∑ m : Fin 2 → F, h m * (if m - k = 0 then (Fintype.card F : ℂ) ^ 2 else 0) =
    h k * (Fintype.card F : ℂ) ^ 2 by simp [sub_eq_zero], mul_comm (h k), ← mul_assoc,
    inv_mul_cancel₀ hq2, one_mul]

private lemma sum_norm_sphere_exp_pow_four_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (E : Finset (Fin 2 → F)) {j : F} (hj : j ≠ 0) :
    ∑ x : Fin 2 → F,
        ‖∑ m ∈ FiniteFieldDistance.sphere 2 j,
          star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m) *
            e (-(x ⬝ᵥ m))‖ ^ 4 ≤
      3 * (Fintype.card F : ℝ) ^ 2 * FiniteFieldDistance.sphereSpectralMass e E j ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let S : Finset (Fin 2 → F) := FiniteFieldDistance.sphere 2 j
  let M : ℝ := FiniteFieldDistance.sphereSpectralMass e E j
  have hM_def : M = ∑ m ∈ S, ‖FiniteFieldDistance.vecFourier e
      (FiniteFieldDistance.finsetIndicator E) m‖ ^ 2 := by
    dsimp only [M, S]
    rw [FiniteFieldDistance.sphereSpectralMass_def, FiniteFieldDistance.sphere_def]
  let Φ : (Fin 2 → F) → ℂ := fun x ↦
    ∑ m ∈ S, star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m) *
      e (-(x ⬝ᵥ m))
  let fib : (Fin 2 → F) → Finset ((Fin 2 → F) × (Fin 2 → F)) :=
    fun u ↦ (S ×ˢ S).filter (fun p ↦ p.1 + p.2 = u)
  let c : (Fin 2 → F) → ℂ := fun u ↦
    ∑ p ∈ fib u,
      star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) p.1) *
        star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) p.2)
  have hΦ_sq (x : Fin 2 → F) : Φ x ^ 2 = ∑ u : Fin 2 → F, e (u ⬝ᵥ x) * c (-u) := by
    have hexp : Φ x ^ 2 = ∑ p ∈ S ×ˢ S,
        (star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) p.1) *
          star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) p.2)) *
          e (-(x ⬝ᵥ (p.1 + p.2))) := by
      dsimp only [Φ]; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dotProduct_add, neg_add, e.map_add_eq_mul]; ring
    rw [hexp, ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := Finset.univ)
      (g := fun p : (Fin 2 → F) × (Fin 2 → F) ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)]
    have hcu (u : Fin 2 → F) :
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 + p.2 = u),
            (star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) p.1) *
              star (FiniteFieldDistance.vecFourier e
                (FiniteFieldDistance.finsetIndicator E) p.2)) * e (-(x ⬝ᵥ (p.1 + p.2))) =
          c u * e (-(x ⬝ᵥ u)) := by
      dsimp only [c, fib]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl fun u _ ↦ hcu u]
    refine Fintype.sum_equiv (Equiv.neg (Fin 2 → F)) _ _ fun u ↦ ?_
    rw [Equiv.neg_apply, neg_neg, neg_dotProduct, dotProduct_comm u x, mul_comm]
  have hL4_eq : ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 = q ^ 2 * ∑ u : Fin 2 → F, ‖c u‖ ^ 2 := by
    let ψ : (Fin 2 → F) → ℂ := fun x ↦ ∑ u : Fin 2 → F, e (u ⬝ᵥ x) * c (-u)
    have hψ_four : FiniteFieldDistance.vecFourier e ψ = fun u ↦ c (-u) :=
      funext fun k ↦ vecFourier_sum_mul_addChar_two he (fun u ↦ c (-u)) k
    have hpl := FiniteFieldDistance.sum_norm_vecFourier_sq he ψ
    have hre_c : ∑ u : Fin 2 → F, ‖c (-u)‖ ^ 2 = ∑ u : Fin 2 → F, ‖c u‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (Fin 2 → F)) _ _ fun _ ↦ rfl
    have hψ_norm (x : Fin 2 → F) : ‖ψ x‖ ^ 2 = ‖Φ x‖ ^ 4 := by
      dsimp only [ψ]; rw [(hΦ_sq x).symm, norm_pow, ← pow_mul]
    rw [hψ_four, hre_c] at hpl; simp_rw [hψ_norm] at hpl
    calc ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4
        = q ^ 2 * ((q ^ 2)⁻¹ * ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq_pos.ne'), one_mul]
      _ = q ^ 2 * ∑ u : Fin 2 → F, ‖c u‖ ^ 2 := by rw [← hpl]
  let a : (Fin 2 → F) → ℝ :=
    fun m ↦ ‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖
  have ha_even (m : Fin 2 → F) : a (-m) = a m := by
    dsimp only [a]; rw [← FiniteFieldDistance.star_vecFourier_finsetIndicator e E m, norm_star]
  have hc_norm_le (u : Fin 2 → F) : ‖c u‖ ≤ ∑ p ∈ fib u, a p.1 * a p.2 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul, norm_star, norm_star])
  have hc0_sq : ‖c 0‖ ^ 2 ≤ M ^ 2 := by
    have hfib0_sub : fib 0 ⊆ S.image (fun m ↦ (m, -m)) := fun p hp ↦ by
      obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_image.mpr ⟨p.1, (Finset.mem_product.mp hp_prod).1,
        Prod.ext rfl (eq_neg_of_add_eq_zero_right hp_sum).symm⟩
    have hc0_le : ‖c 0‖ ≤ M :=
      calc ‖c 0‖ ≤ ∑ p ∈ fib 0, a p.1 * a p.2 := hc_norm_le 0
        _ ≤ ∑ p ∈ S.image (fun m ↦ (m, -m)), a p.1 * a p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hfib0_sub fun _ _ _ ↦ by positivity
        _ = ∑ m ∈ S, a m * a (-m) := Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1
        _ = ∑ m ∈ S, a m ^ 2 := Finset.sum_congr rfl fun m _ ↦ by rw [ha_even, sq]
        _ = M := hM_def.symm
    exact pow_le_pow_left₀ (norm_nonneg _) hc0_le 2
  have hcnz_sq (u : Fin 2 → F) (hu : u ≠ 0) :
      ‖c u‖ ^ 2 ≤ 2 * ∑ p ∈ fib u, a p.1 ^ 2 * a p.2 ^ 2 := by
    have hcard : ((fib u).card : ℝ) ≤ 2 := by
      exact_mod_cast card_add_fiber_sphere_two_le_two hF hj hu
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fib u) (fun _ ↦ (1 : ℝ)) (fun p ↦ a p.1 * a p.2)
    calc ‖c u‖ ^ 2 ≤ (∑ p ∈ fib u, a p.1 * a p.2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hc_norm_le u) 2
      _ ≤ ((fib u).card : ℝ) * ∑ p ∈ fib u, (a p.1 * a p.2) ^ 2 := by simpa using hcs
      _ ≤ 2 * ∑ p ∈ fib u, (a p.1 * a p.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 2 * ∑ p ∈ fib u, a p.1 ^ 2 * a p.2 ^ 2 := by simp_rw [mul_pow]
  have hsum_c_le : ∑ u : Fin 2 → F, ‖c u‖ ^ 2 ≤ 3 * M ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F))]
    have hnz : ∑ u ∈ Finset.univ.erase (0 : Fin 2 → F), ‖c u‖ ^ 2 ≤ 2 * M ^ 2 :=
      calc ∑ u ∈ Finset.univ.erase (0 : Fin 2 → F), ‖c u‖ ^ 2
          ≤ ∑ u ∈ Finset.univ.erase (0 : Fin 2 → F), (2 * ∑ p ∈ fib u, a p.1 ^ 2 * a p.2 ^ 2) :=
            Finset.sum_le_sum fun u hu ↦ hcnz_sq u (Finset.mem_erase.mp hu).1
        _ = 2 * ∑ u ∈ Finset.univ.erase (0 : Fin 2 → F), ∑ p ∈ fib u, a p.1 ^ 2 * a p.2 ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ u : Fin 2 → F, ∑ p ∈ fib u, a p.1 ^ 2 * a p.2 ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun u ↦
              Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 2 * ∑ p ∈ S ×ˢ S, a p.1 ^ 2 * a p.2 ^ 2 := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := Finset.univ)
              (g := fun p : (Fin 2 → F) × (Fin 2 → F) ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _) _
        _ = 2 * M ^ 2 := by
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, ← sq, ← hM_def]
    linarith
  change ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 ≤ 3 * q ^ 2 * M ^ 2
  rw [hL4_eq]; nlinarith [sq_nonneg q]

/-- **Planar circle `L⁴` restriction / spectral mass estimate**: over a finite field `F` of odd
characteristic with a primitive additive character `e : AddChar F ℂ`, for every planar subset
`E : Finset (Fin 2 → F)` and every nonzero quadratic radius `j ≠ 0`,
`sphereSpectralMass e E j ≤ √3 * |E| ^ (3 / 2) / |F| ^ 3`. -/
theorem sphereSpectralMass_le_sqrt_three (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (E : Finset (Fin 2 → F)) {j : F} (hj : j ≠ 0) :
    FiniteFieldDistance.sphereSpectralMass e E j ≤
      Real.sqrt 3 * (E.card : ℝ) ^ ((3 : ℝ) / 2) / (Fintype.card F : ℝ) ^ 3 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : ((Fintype.card F : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let S : Finset (Fin 2 → F) := FiniteFieldDistance.sphere 2 j
  let M : ℝ := FiniteFieldDistance.sphereSpectralMass e E j
  have hM_def : M = ∑ m ∈ S, ‖FiniteFieldDistance.vecFourier e
      (FiniteFieldDistance.finsetIndicator E) m‖ ^ 2 := by
    dsimp only [M, S]
    rw [FiniteFieldDistance.sphereSpectralMass_def, FiniteFieldDistance.sphere_def]
  have hM_nonneg : 0 ≤ M := FiniteFieldDistance.sphereSpectralMass_nonneg e E j
  let Φ : (Fin 2 → F) → ℂ := fun x ↦
    ∑ m ∈ S, star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m) *
      e (-(x ⬝ᵥ m))
  have hsum_Φ : ∑ x ∈ E, Φ x = ((q ^ 2 * M : ℝ) : ℂ) := by
    have hfour (m : Fin 2 → F) : ∑ x ∈ E, e (-(x ⬝ᵥ m)) = (Fintype.card F : ℂ) ^ 2 *
        FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m := by
      rw [FiniteFieldDistance.vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul,
        ← Finset.sum_subset (Finset.subset_univ E)
          (fun x _ hx ↦ by simp [FiniteFieldDistance.finsetIndicator_apply, hx])]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [FiniteFieldDistance.finsetIndicator_apply, hx]
    calc ∑ x ∈ E, Φ x = ∑ m ∈ S,
          star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m) *
            ∑ x ∈ E, e (-(x ⬝ᵥ m)) := by
          dsimp only [Φ]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card F : ℂ) ^ 2 * ∑ m ∈ S,
          FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m *
            star (FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m) := by
          simp_rw [hfour]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ((q ^ 2 * M : ℝ) : ℂ) := by
          simp_rw [show ∀ z : ℂ, z * star z = (‖z‖ : ℂ) ^ 2 from fun z ↦ by
            rw [RCLike.star_def, RCLike.mul_conj]; simp]
          rw [hM_def]; push_cast; rfl
  have hq2M_le : q ^ 2 * M ≤ ∑ x ∈ E, ‖Φ x‖ := by
    rw [show q ^ 2 * M = ‖((q ^ 2 * M : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)], ← hsum_Φ]
    exact norm_sum_le E Φ
  have hcs1 : (∑ x ∈ E, ‖Φ x‖) ^ 2 ≤ (E.card : ℝ) * ∑ x ∈ E, ‖Φ x‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖Φ x‖)
  have hcs2 : (∑ x ∈ E, ‖Φ x‖ ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖Φ x‖ ^ 2)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, ← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (Nat.cast_nonneg _))
  have hmain_ineq : (q ^ 2 * M) ^ 4 ≤ (E.card : ℝ) ^ 3 * (3 * q ^ 2 * M ^ 2) := by
    have hsq1 : (q ^ 2 * M) ^ 2 ≤ (E.card : ℝ) * ∑ x ∈ E, ‖Φ x‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hq2M_le 2).trans hcs1
    have hL4 := sum_norm_sphere_exp_pow_four_le hF he E hj
    calc (q ^ 2 * M) ^ 4 = ((q ^ 2 * M) ^ 2) ^ 2 := by ring
      _ ≤ ((E.card : ℝ) * ∑ x ∈ E, ‖Φ x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq1 2
      _ = (E.card : ℝ) ^ 2 * (∑ x ∈ E, ‖Φ x‖ ^ 2) ^ 2 := by ring
      _ ≤ (E.card : ℝ) ^ 2 * ((E.card : ℝ) * ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hcs2 (by positivity)
      _ ≤ (E.card : ℝ) ^ 2 * ((E.card : ℝ) * (3 * q ^ 2 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL4 (Nat.cast_nonneg _))
            (by positivity)
      _ = (E.card : ℝ) ^ 3 * (3 * q ^ 2 * M ^ 2) := by ring
  by_cases hM0 : M = 0
  · change M ≤ _; rw [hM0]; positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    have hq6M2 : q ^ 6 * M ^ 2 ≤ 3 * (E.card : ℝ) ^ 3 :=
      le_of_mul_le_mul_right (a := q ^ 2 * M ^ 2)
        (by linarith [show (q ^ 6 * M ^ 2) * (q ^ 2 * M ^ 2) = (q ^ 2 * M) ^ 4 by ring,
          show (E.card : ℝ) ^ 3 * (3 * q ^ 2 * M ^ 2) =
            (3 * (E.card : ℝ) ^ 3) * (q ^ 2 * M ^ 2) by ring]) (by positivity)
    have hrpow_sq : ((E.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (E.card : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (3 : ℝ) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq_rhs : (M * q ^ 3) ^ 2 ≤ (Real.sqrt 3 * (E.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hrpow_sq]; linarith
    change M ≤ _
    exact (le_div_iff₀ (pow_pos hq_pos 3)).mpr (le_of_sq_le_sq hsq_rhs (by positivity))

end PlanarRestriction

/-! ### Planar second-moment identity and nonzero-distance `L²` bound -/

section PlanarSecondMoment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma sum_norm_addChar_linear_sq {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F → ℂ) :
    ∑ t : F, ‖∑ s : F, a s * e (t * s)‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ s : F, ‖a s‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective; push_cast
  simp_rw [show ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z from fun z ↦ by
    rw [RCLike.star_def, RCLike.mul_conj]; simp]
  have hstar (t : F) :
      star (∑ s : F, a s * e (t * s)) = ∑ s : F, star (a s) * e (-(t * s)) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [star_mul', RCLike.star_def, ← e.map_neg_eq_conj]
  simp_rw [hstar]
  have hexp (t : F) :
      (∑ s₁ : F, a s₁ * e (t * s₁)) * (∑ s₂ : F, star (a s₂) * e (-(t * s₂))) =
        ∑ s₁ : F, ∑ s₂ : F, (a s₁ * star (a s₂)) * e (t * (s₁ - s₂)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [show (a s₁ * e (t * s₁)) * (star (a s₂) * e (-(t * s₂))) =
      (a s₁ * star (a s₂)) * (e (t * s₁) * e (-(t * s₂))) by ring, ← e.map_add_eq_mul]
    congr 2; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner (s₁ : F) : ∑ t : F, ∑ s₂ : F, (a s₁ * star (a s₂)) * e (t * (s₁ - s₂)) =
      (Fintype.card F : ℂ) * (a s₁ * star (a s₁)) := by
    rw [Finset.sum_comm]
    have hterm (s₂ : F) : ∑ t : F, (a s₁ * star (a s₂)) * e (t * (s₁ - s₂)) =
        (a s₁ * star (a s₂)) * (if s₁ - s₂ = 0 then (Fintype.card F : ℂ) else 0) := by
      rw [← Finset.mul_sum]; congr 1; simpa using AddChar.sum_mulShift (s₁ - s₂) he
    simp_rw [hterm]; simp [sub_eq_zero, mul_comm]
  simp_rw [hinner, ← Finset.mul_sum]

omit [Fintype F] [DecidableEq F] in
private def invFourEquiv (hF : ringChar F ≠ 2) : F ≃ F :=
  let invol (x : F) : (4 * (4 * x)⁻¹)⁻¹ = x := by
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
    rw [mul_inv_rev, inv_inv, mul_comm (4 : F) x, mul_assoc, mul_inv_cancel₀ h4, mul_one]
  ⟨fun x ↦ (4 * x)⁻¹, fun u ↦ (4 * u)⁻¹, invol, invol⟩

omit [Fintype F] [DecidableEq F] in
@[simp]
private lemma invFourEquiv_apply (hF : ringChar F ≠ 2) (x : F) :
    invFourEquiv hF x = (4 * x)⁻¹ := rfl

private lemma distCount_sub_planar_eq_sum (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (E : Finset (Fin 2 → F)) (t : F) :
    (((FiniteFieldDistance.distCount t E E : ℝ) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℝ) : ℂ) =
      ∑ s ∈ Finset.univ.erase (0 : F),
        (((quadraticChar F (-1) : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 *
          ∑ j : F, (FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (j / (4 * s))) *
          e (t * s) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ε : ℂ := ((quadraticChar F (-1) : ℤ) : ℂ)
  have hG_sq : gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ 2 =
      ε * (Fintype.card F : ℂ) := by
    have hχ₁ : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
    have hχ₂ : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
      (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
    simpa [MulChar.ringHomComp_apply, ε] using gaussSum_sq hχ₁ hχ₂ he
  have hd := FiniteFieldDistance.distCount_sub_eq_fourier_sum hF he 2 t E E
  have hd' : (((FiniteFieldDistance.distCount t E E : ℝ) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ 4 * ∑ m : Fin 2 → F,
        (‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖ : ℂ) ^ 2 *
          FiniteFieldDistance.sphereFourierDeviation 2 e t m := by
    have hcast : (((FiniteFieldDistance.distCount t E E : ℝ) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℝ) : ℂ) =
        (FiniteFieldDistance.distCount t E E : ℂ) -
          (E.card : ℂ) * (E.card : ℂ) / (Fintype.card F : ℂ) := by push_cast; ring
    rw [hcast, hd]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← FiniteFieldDistance.star_vecFourier_finsetIndicator e E m, mul_comm (star _),
      RCLike.star_def, RCLike.mul_conj]; simp
  have hsc : ((Fintype.card F : ℂ) ^ (2 + 1))⁻¹ * (ε * (Fintype.card F : ℂ)) =
      ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ := by field_simp [hqC]; ring
  have hdev (m : Fin 2 → F) : FiniteFieldDistance.sphereFourierDeviation 2 e t m =
      ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : F),
        e (t * s) * e (FiniteFieldDistance.quadNormSq m / (4 * s)) := by
    rw [FiniteFieldDistance.sphereFourierDeviation_def, hG_sq, hsc]; congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsq : ((quadraticChar F (-s) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (Finset.mem_erase.mp hs).1)
    rw [hsq, one_mul, e.map_add_eq_mul]
  rw [hd']; simp_rw [hdev]
  have hterm (m : Fin 2 → F) :
      (‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖ : ℂ) ^ 2 *
          (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : F),
            e (t * s) * e (FiniteFieldDistance.quadNormSq m / (4 * s))) =
        ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : F),
          (‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖ : ℂ) ^ 2 *
            e (FiniteFieldDistance.quadNormSq m / (4 * s)) * e (t * s) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_assoc,
    show (Fintype.card F : ℂ) ^ 4 * (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹) =
      ε * (Fintype.card F : ℂ) ^ 2 by field_simp [hqC], Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 2 → F))) (t := Finset.univ)
    (g := fun m : Fin 2 → F ↦ FiniteFieldDistance.quadNormSq m) (fun _ _ ↦ Finset.mem_univ _)]
  have hj (j : F) :
      ∑ m ∈ Finset.univ.filter (fun m : Fin 2 → F ↦ FiniteFieldDistance.quadNormSq m = j),
          (‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖ : ℂ) ^ 2 *
            e (FiniteFieldDistance.quadNormSq m / (4 * s)) * e (t * s) =
        ((FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (j / (4 * s))) * e (t * s) := by
    rw [FiniteFieldDistance.sphereSpectralMass_def]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  simp_rw [hj, ← Finset.sum_mul]; ring

/-- **Exact planar second-moment identity**: over a finite field `F` of odd characteristic with a
primitive additive character `e : AddChar F ℂ`, for every `E : Finset (Fin 2 → F)`,
`∑ t : F, (distCount t E E)²` equals
`|E|⁴ / |F| - |F| * |E|² + |F|⁶ * ∑ j : F, (sphereSpectralMass e E j)²`. -/
theorem sum_distCount_sq_planar_eq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (Fin 2 → F)) :
    ∑ t : F, (FiniteFieldDistance.distCount t E E : ℝ) ^ 2 =
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) - (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 +
        (Fintype.card F : ℝ) ^ 6 * ∑ j : F, FiniteFieldDistance.sphereSpectralMass e E j ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Δ : F → ℝ := fun t ↦ (FiniteFieldDistance.distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / q
  have hsum_dist : ∑ t : F, (FiniteFieldDistance.distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    exact_mod_cast (FiniteFieldDistance.sum_distCount_eq_mul E E).trans (sq E.card).symm
  have hmean : ∑ t : F, (FiniteFieldDistance.distCount t E E : ℝ) ^ 2 =
      (E.card : ℝ) ^ 4 / q + ∑ t : F, Δ t ^ 2 := by
    have hsum_Δ : ∑ t : F, Δ t ^ 2 =
        (∑ t : F, (FiniteFieldDistance.distCount t E E : ℝ) ^ 2) - (E.card : ℝ) ^ 4 / q := by
      simp_rw [show ∀ t : F, Δ t ^ 2 = (FiniteFieldDistance.distCount t E E : ℝ) ^ 2 -
        2 * ((E.card : ℝ) ^ 2 / q) * (FiniteFieldDistance.distCount t E E : ℝ) +
        ((E.card : ℝ) ^ 2 / q) ^ 2 from fun t ↦ by dsimp only [Δ]; ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_dist,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hq_pos.ne']; ring
    linarith
  let ε : ℂ := ((quadraticChar F (-1) : ℤ) : ℂ)
  let b : F → ℂ := fun s ↦ if s = 0 then 0 else ε * (Fintype.card F : ℂ) ^ 2 *
    ∑ j : F, (FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (j / (4 * s))
  have hΔ_four (t : F) : (Δ t : ℂ) = ∑ s : F, b s * e (t * s) := by
    rw [distCount_sub_planar_eq_sum hF he E t, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
      show b 0 * e (t * 0) = 0 by simp [b], zero_add]
    exact Finset.sum_congr rfl fun s hs ↦ by simp [b, ε, (Finset.mem_erase.mp hs).1]
  have hpl1 : ∑ t : F, Δ t ^ 2 = q * ∑ s : F, ‖b s‖ ^ 2 := by
    simp_rw [show ∀ t : F, Δ t ^ 2 = ‖∑ s : F, b s * e (t * s)‖ ^ 2 from fun t ↦ by
      rw [← hΔ_four t, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    exact sum_norm_addChar_linear_sq he b
  have hε_norm : ‖ε‖ = 1 := by
    dsimp only [ε]
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
  have hsum_b : ∑ s : F, ‖b s‖ ^ 2 = q ^ 4 *
      (q * ∑ j : F, FiniteFieldDistance.sphereSpectralMass e E j ^ 2 -
        ((E.card : ℝ) / q ^ 2) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), show ‖b 0‖ ^ 2 = 0 by simp [b],
      zero_add]
    have hbs (s : F) (hs : s ∈ Finset.univ.erase (0 : F)) : ‖b s‖ ^ 2 = q ^ 4 *
        ‖∑ j : F, (FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (j * (4 * s)⁻¹)‖ ^ 2 := by
      simp only [b, (Finset.mem_erase.mp hs).1, ite_false, norm_mul, norm_pow, hε_norm, one_mul,
        Complex.norm_natCast, mul_pow, ← pow_mul, div_eq_mul_inv, q]
    rw [Finset.sum_congr rfl hbs, ← Finset.mul_sum]; congr 1
    let g : F → ℝ := fun u ↦
      ‖∑ j : F, (FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (u * j)‖ ^ 2
    have hre : ∑ s ∈ Finset.univ.erase (0 : F),
        ‖∑ j : F, (FiniteFieldDistance.sphereSpectralMass e E j : ℂ) * e (j * (4 * s)⁻¹)‖ ^ 2 =
        ∑ u ∈ Finset.univ.erase (0 : F), g u := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset F)
        (fun s ↦ g (invFourEquiv hF s)) (Finset.mem_univ (0 : F))
      have h2 := Finset.add_sum_erase (Finset.univ : Finset F) g (Finset.mem_univ (0 : F))
      rw [show invFourEquiv hF 0 = 0 by simp, (invFourEquiv hF).sum_comp g] at h1
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (add_left_cancel (h1.trans h2.symm))
      simp only [g, invFourEquiv_apply]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm j]
    have hfull := Finset.add_sum_erase (Finset.univ : Finset F) g (Finset.mem_univ (0 : F))
    have hg0 : g 0 = ((E.card : ℝ) / q ^ 2) ^ 2 := by
      dsimp only [g]; simp only [zero_mul, e.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
        FiniteFieldDistance.sum_sphereSpectralMass_eq he E, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, q]
    have hgall : ∑ u : F, g u = q * ∑ j : F, FiniteFieldDistance.sphereSpectralMass e E j ^ 2 := by
      dsimp only [g]
      rw [sum_norm_addChar_linear_sq he
        (fun j ↦ (FiniteFieldDistance.sphereSpectralMass e E j : ℂ))]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hre]; linarith
  rw [hmean, hpl1, hsum_b]; field_simp [hq_pos.ne']; ring

/-- **Planar nonzero-distance second-moment upper bound**: combining `sum_distCount_sq_planar_eq`
with `sphereSpectralMass_le_sqrt_three` bounds `∑_{t ≠ 0} N_t(E, E)²` in terms of `N_0(E, E)` and
`α = |F| ^ 3 * sphereSpectralMass e E 0`. -/
theorem sum_ne_zero_distCount_sq_planar_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (E : Finset (Fin 2 → F)) :
    ∑ t ∈ Finset.univ.erase (0 : F), (FiniteFieldDistance.distCount t E E : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) - (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 +
        ((Fintype.card F : ℝ) ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0) ^ 2 -
        (FiniteFieldDistance.distCount (0 : F) E E : ℝ) ^ 2 +
        Real.sqrt 3 * (Fintype.card F : ℝ) * (E.card : ℝ) ^ ((3 : ℝ) / 2) * (E.card : ℝ) -
        Real.sqrt 3 * (E.card : ℝ) ^ ((3 : ℝ) / 2) *
          ((Fintype.card F : ℝ) ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := q ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0
  have hsplit_t := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun t ↦ (FiniteFieldDistance.distCount t E E : ℝ) ^ 2) (Finset.mem_univ (0 : F))
  have hsplit_j := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun j ↦ FiniteFieldDistance.sphereSpectralMass e E j ^ 2) (Finset.mem_univ (0 : F))
  have hsum_j_nz : ∑ j ∈ Finset.univ.erase (0 : F), FiniteFieldDistance.sphereSpectralMass e E j =
      (E.card : ℝ) / q ^ 2 - FiniteFieldDistance.sphereSpectralMass e E 0 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun j ↦ FiniteFieldDistance.sphereSpectralMass e E j) (Finset.mem_univ (0 : F))
    linarith [FiniteFieldDistance.sum_sphereSpectralMass_eq he E]
  let B : ℝ := Real.sqrt 3 * (E.card : ℝ) ^ ((3 : ℝ) / 2) / q ^ 3
  have hnz_sq : ∑ j ∈ Finset.univ.erase (0 : F), FiniteFieldDistance.sphereSpectralMass e E j ^ 2 ≤
      B * ((E.card : ℝ) / q ^ 2 - FiniteFieldDistance.sphereSpectralMass e E 0) :=
    (Finset.sum_le_sum (g := fun j ↦ B * FiniteFieldDistance.sphereSpectralMass e E j) fun j hj ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (sphereSpectralMass_le_sqrt_three hF he E (Finset.mem_erase.mp hj).1)
        (FiniteFieldDistance.sphereSpectralMass_nonneg e E j)).trans_eq
      (by rw [← Finset.mul_sum, hsum_j_nz])
  have hq6_nz :
      q ^ 6 * ∑ j ∈ Finset.univ.erase (0 : F), FiniteFieldDistance.sphereSpectralMass e E j ^ 2 ≤
        Real.sqrt 3 * q * (E.card : ℝ) ^ ((3 : ℝ) / 2) * (E.card : ℝ) -
          Real.sqrt 3 * (E.card : ℝ) ^ ((3 : ℝ) / 2) * α :=
    (mul_le_mul_of_nonneg_left hnz_sq (by positivity)).trans_eq
      (by dsimp only [B, α]; field_simp [hq_pos.ne'])
  have hall := sum_distCount_sq_planar_eq hF he E
  rw [← hsplit_j, mul_add] at hall
  dsimp only [α] at *; linarith [show q ^ 6 * FiniteFieldDistance.sphereSpectralMass e E 0 ^ 2 =
    (q ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0) ^ 2 by ring]

/-- **Nonzero-distance Cauchy–Schwarz inequality**: for any finite subset `E ⊆ F ^ d`,
`(|E|² - distCount 0 E E)² ≤ |distanceSet E| * ∑_{t ≠ 0} (distCount t E E)²`. -/
theorem sub_distCount_zero_sq_le_card_distanceSet_mul {d : ℕ} (E : Finset (Fin d → F)) :
    ((E.card : ℝ) ^ 2 - (FiniteFieldDistance.distCount (0 : F) E E : ℝ)) ^ 2 ≤
      ((distanceSet E).card : ℝ) *
        ∑ t ∈ Finset.univ.erase (0 : F), (FiniteFieldDistance.distCount t E E : ℝ) ^ 2 := by
  rw [distanceSet_def]
  let Dnz := (FiniteFieldDistance.quadDistSet E).erase (0 : F)
  have htot : ∑ t : F, (FiniteFieldDistance.distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    exact_mod_cast (FiniteFieldDistance.sum_distCount_eq_mul E E).trans (sq E.card).symm
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun t ↦ (FiniteFieldDistance.distCount t E E : ℝ)) (Finset.mem_univ (0 : F))
  have hsupp : ∑ t ∈ Dnz, (1 : ℝ) * (FiniteFieldDistance.distCount t E E : ℝ) =
      (E.card : ℝ) ^ 2 - (FiniteFieldDistance.distCount (0 : F) E E : ℝ) := by
    have hsub : ∑ t ∈ Dnz, (FiniteFieldDistance.distCount t E E : ℝ) =
        ∑ t ∈ Finset.univ.erase (0 : F), (FiniteFieldDistance.distCount t E E : ℝ) :=
      Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun t ht hnot ↦ by
        rw [FiniteFieldDistance.distCount_eq_zero_of_notMem_quadDistSet fun hmem ↦
          hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hmem⟩), Nat.cast_zero]
    simp only [one_mul, hsub]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Dnz (fun _ ↦ (1 : ℝ))
    (fun t ↦ (FiniteFieldDistance.distCount t E E : ℝ))
  rw [hsupp] at hcs
  exact (by simpa using hcs : _ ≤ (Dnz.card : ℝ) * ∑ t ∈ Dnz,
      (FiniteFieldDistance.distCount t E E : ℝ) ^ 2).trans
    (mul_le_mul (Nat.cast_le.mpr Finset.card_erase_le)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_univ _))
        fun _ _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

end PlanarSecondMoment

/-! ### Explicit planar `4 / 3` distance bounds (under standard Lean axioms) -/

section PlanarFourThirds

/-- The explicit coefficient `C_q = (1 - 2 * q⁻¹)² / (1 + √3 - √3 * q ^ (-2 / 3))` governing the
planar `4 / 3` distance bound when `q ≡ 1 (mod 4)`. -/
noncomputable def cehikConst (q : ℝ) : ℝ :=
  (1 - 2 * q⁻¹) ^ 2 / (1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3))

theorem cehikConst_def (q : ℝ) :
    cehikConst q = (1 - 2 * q⁻¹) ^ 2 / (1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3)) := by
  rfl

/-- For every `q ≥ 3`, the explicit constant `cehikConst q` is strictly positive. -/
theorem cehikConst_pos {q : ℝ} (hq : 3 ≤ q) : 0 < cehikConst q := by
  have hq_pos : 0 < q := by linarith
  have h2_lt : 2 * q⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hq_pos]; linarith
  have hrpow_le1 : q ^ (-(2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  rw [cehikConst_def]
  exact div_pos (sq_pos_of_pos (by linarith)) (by nlinarith [Real.sqrt_nonneg 3])

private lemma sqrt_three_bounds : (19 / 11 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 7 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 11)]; exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma le_of_pow_le_pow_left {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (hb : 0 ≤ b)
    (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  exact absurd (h.trans_lt (pow_lt_pow_left₀ (lt_of_not_ge hlt) hb hn)) (lt_irrefl _)

private lemma rpow_div_le_of_pow_le {a b : ℝ} {p q : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : q ≠ 0)
    (h : a ^ p ≤ b ^ q) : a ^ ((p : ℝ) / (q : ℝ)) ≤ b := by
  refine le_of_pow_le_pow_left hq hb ?_
  rw [← Real.rpow_natCast (a ^ _) q, ← Real.rpow_mul ha,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_natCast]
  exact h

private lemma le_rpow_div_of_pow_le {a b : ℝ} {p q : ℕ} (hb : 0 ≤ b) (hq : q ≠ 0)
    (h : a ^ q ≤ b ^ p) : a ≤ b ^ ((p : ℝ) / (q : ℝ)) := by
  refine le_of_pow_le_pow_left hq (Real.rpow_nonneg hb _) ?_
  rw [← Real.rpow_natCast (b ^ _) q, ← Real.rpow_mul hb,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_natCast]
  exact h

private lemma rpow_four_thirds_le_sq {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m)
    (h : q ^ ((4 : ℝ) / 3) ≤ m) : q ^ 2 ≤ (Real.sqrt m) ^ 3 := by
  have hpow3 : (q ^ ((4 : ℝ) / 3)) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have hq4 : (q ^ ((4 : ℝ) / 3)) ^ 3 = (q ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq,
      show (4 : ℝ) / 3 * (3 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hs6 : m ^ 3 = ((Real.sqrt m) ^ 3) ^ 2 := by
    conv_lhs => rw [(Real.sq_sqrt hm).symm]
    ring
  rw [hq4, hs6] at hpow3
  exact le_of_pow_le_pow_left (by norm_num) (pow_nonneg (Real.sqrt_nonneg m) 3) hpow3

private lemma le_rpow_three_halves_sq {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m)
    (h : m ≤ q ^ ((3 : ℝ) / 2)) : (Real.sqrt m) ^ 4 ≤ q ^ 3 := by
  have hsq : m ^ 2 ≤ (q ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hm h 2
  have hq3 : (q ^ ((3 : ℝ) / 2)) ^ 2 = q ^ 3 := by
    rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq,
      show (3 : ℝ) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (Real.sqrt m) ^ 4 = (Real.sqrt m ^ 2) ^ 2 := by ring
    _ = m ^ 2 := by rw [Real.sq_sqrt hm]
    _ ≤ q ^ 3 := hsq.trans_eq hq3

private lemma rpow_three_halves_eq_mul_sqrt {m : ℝ} (hm : 0 ≤ m) :
    m ^ ((3 : ℝ) / 2) = (Real.sqrt m) ^ 3 := by
  conv_lhs => rw [(Real.sq_sqrt hm).symm]
  rw [← Real.rpow_natCast (Real.sqrt m) 2, ← Real.rpow_mul (Real.sqrt_nonneg m),
    show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Planar `4 / 3` distance bound for `q ≡ 3 (mod 4)`** (Chapman–Erdoğan–Hart–Iosevich–Koh,
*Math. Z.* **271** (2012), 63–93): over a finite field `F` of odd characteristic with
`|F| % 4 = 3`, every planar subset `E : Finset (Fin 2 → F)` satisfying `|F| ^ (4 / 3) ≤ |E|`
determines at least `|F| / (1 + √3)` quadratic distances in `distanceSet E`. -/
theorem theorem_1_2_mod_four_eq_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq4 : Fintype.card F % 4 = 3) (E : Finset (Fin 2 → F))
    (hE : (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ)) :
    (Fintype.card F : ℝ) / (1 + Real.sqrt 3) ≤ ((distanceSet E).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  by_cases hlarge : q ^ ((3 : ℝ) / 2) ≤ (E.card : ℝ)
  · have hlarge' : (Fintype.card F : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
      simpa [show ((2 : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num] using hlarge
    have hhalf := FiniteFieldDistance.iosevich_rudnev_card_quadDistSet_ge_half hF E hlarge'
    rw [distanceSet_def]
    exact (div_le_div_of_nonneg_left hq_pos.le (by positivity) (by linarith)).trans hhalf
  push Not at hlarge
  have hnot_sq : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have hnorm_zero_iff (z : Fin 2 → F) : FiniteFieldDistance.quadNormSq z = 0 ↔ z = 0 := by
    refine ⟨fun hz ↦ ?_, fun h ↦ by simp [h]⟩
    rw [FiniteFieldDistance.quadNormSq_fin_two_eq_planarNormSq] at hz
    have hmem : (z 0, z 1) ∈ PlanarDistance.planarCircle (0 : F) :=
      PlanarDistance.mem_planarCircle_iff.mpr hz
    rw [PlanarDistance.planarCircle_zero_eq_singleton_of_not_isSquare_neg_one hnot_sq,
      Finset.mem_singleton] at hmem
    ext i; fin_cases i
    · exact (Prod.mk.inj hmem).1
    · exact (Prod.mk.inj hmem).2
  by_cases hcard3 : Fintype.card F = 3
  · have hE2 : 1 < E.card := by
      have h4_le : (17 / 4 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 3) :=
        le_rpow_div_of_pow_le (p := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      have hq3 : q = 3 := by simp [q, hcard3]
      rw [hq3] at hE; exact_mod_cast (by linarith : (1 : ℝ) < (E.card : ℝ))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hE2
    have hd_ne : FiniteFieldDistance.quadNormSq (x - y) ≠ 0 :=
      fun h0 ↦ hxy (sub_eq_zero.mp ((hnorm_zero_iff (x - y)).mp h0))
    have hpair_sub : ({0, FiniteFieldDistance.quadNormSq (x - y)} : Finset F) ⊆
        distanceSet E := fun t ht ↦ by
      rw [distanceSet_def]
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact FiniteFieldDistance.zero_mem_quadDistSet_of_nonempty ⟨x, hx⟩
      · exact Finset.mem_singleton.mp ht' ▸
          FiniteFieldDistance.mem_quadDistSet_iff.mpr ⟨x, hx, y, hy, rfl⟩
    have hcard_ge2 : (2 : ℝ) ≤ ((distanceSet E).card : ℝ) := by
      exact_mod_cast (Finset.card_pair hd_ne.symm).symm.trans_le (Finset.card_le_card hpair_sub)
    have h3_le : q / (1 + Real.sqrt 3) ≤ 2 := by
      dsimp only [q]; rw [hcard3, Nat.cast_ofNat, div_le_iff₀ (by linarith)]; linarith
    exact h3_le.trans hcard_ge2
  · have hq7 : (7 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (by omega)
    let e := AddChar.FiniteField.stdAddChar F
    have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
    have hM0 : FiniteFieldDistance.sphereSpectralMass e E 0 = (E.card : ℝ) ^ 2 / q ^ 4 := by
      have hfilt : Finset.univ.filter (fun m : Fin 2 → F ↦
          FiniteFieldDistance.quadNormSq m = 0) = {0} := by ext m; simp [hnorm_zero_iff]
      rw [FiniteFieldDistance.sphereSpectralMass_def, hfilt, Finset.sum_singleton,
        FiniteFieldDistance.vecFourier_finsetIndicator_zero, norm_div, Complex.norm_natCast,
        norm_pow, Complex.norm_natCast, div_pow, ← pow_mul]
    have hN0 : FiniteFieldDistance.distCount (0 : F) E E = E.card := by
      rw [FiniteFieldDistance.distCount_eq_sum_card_filter]
      have hrow (x : Fin 2 → F) (hx : x ∈ E) :
          (E.filter (fun y ↦ FiniteFieldDistance.quadNormSq (x - y) = 0)).card = 1 := by
        have hfeq : E.filter (fun y ↦ FiniteFieldDistance.quadNormSq (x - y) = 0) = {x} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton, hnorm_zero_iff, sub_eq_zero]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hx, h.symm⟩⟩
        rw [hfeq, Finset.card_singleton]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one]
    set m : ℝ := (E.card : ℝ)
    let s : ℝ := Real.sqrt m
    have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg m
    have hs2 : s ^ 2 = m := Real.sq_sqrt hm_nonneg
    have hq2_le_s3 : q ^ 2 ≤ s ^ 3 := rpow_four_thirds_le_sq hq_pos.le hm_nonneg hE
    have hs4_le_q3 : s ^ 4 ≤ q ^ 3 := le_rpow_three_halves_sq hq_pos.le hm_nonneg hlarge.le
    have hs_ge : (7 / 2 : ℝ) ≤ s :=
      le_of_pow_le_pow_left (n := 3) (by norm_num) hs_nonneg
        (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hq7 2])
    have hm_gt1 : 1 < m := by nlinarith [hs2, hs_ge]
    set Snz : ℝ := ∑ t ∈ Finset.univ.erase (0 : F), (FiniteFieldDistance.distCount t E E : ℝ) ^ 2
    have hcs : (m ^ 2 - m) ^ 2 ≤ ((distanceSet E).card : ℝ) * Snz := by
      have h := sub_distCount_zero_sq_le_card_distanceSet_mul E
      rwa [hN0] at h
    have hSnz_pos : 0 < Snz := by
      have hmul_pos : 0 < ((distanceSet E).card : ℝ) * Snz :=
        lt_of_lt_of_le (sq_pos_of_pos (by nlinarith : 0 < m ^ 2 - m)) hcs
      have hSnz_nn : 0 ≤ Snz := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hSnz_nn with h0 | hpos
      · rw [← h0, mul_zero] at hmul_pos; exact absurd hmul_pos (lt_irrefl 0)
      · exact hpos
    have hSnz_bound : Snz ≤ s ^ 8 / q - q * s ^ 4 + s ^ 8 / q ^ 2 - s ^ 4 +
        Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q := by
      have hb := sum_ne_zero_distCount_sq_planar_le hF he E
      have hα : q ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0 = s ^ 4 / q := by
        rw [hM0, ← hs2]; field_simp [hq_pos.ne']
      rw [hN0, hα, rpow_three_halves_eq_mul_sqrt hm_nonneg] at hb
      change Snz ≤ m ^ 4 / q - q * m ^ 2 + (s ^ 4 / q) ^ 2 - m ^ 2 +
        Real.sqrt 3 * q * s ^ 3 * m - Real.sqrt 3 * s ^ 3 * (s ^ 4 / q) at hb
      rw [← hs2] at hb
      linarith [show (s ^ 2) ^ 4 / q - q * (s ^ 2) ^ 2 + (s ^ 4 / q) ^ 2 - (s ^ 2) ^ 2 +
          Real.sqrt 3 * q * s ^ 3 * s ^ 2 - Real.sqrt 3 * s ^ 3 * (s ^ 4 / q) =
        s ^ 8 / q - q * s ^ 4 + s ^ 8 / q ^ 2 - s ^ 4 +
          Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q by ring]
    have halg : q * Snz ≤ (1 + Real.sqrt 3) * (m ^ 2 - m) ^ 2 := by
      have h1 : s ^ 4 / q ≤ q ^ 2 := (div_le_iff₀ hq_pos).mpr hs4_le_q3
      have h2 : Real.sqrt 3 * q ^ 2 * s ≤ Real.sqrt 3 * s ^ 4 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by calc q ^ 2 * s ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right hq2_le_s3 hs_nonneg
                _ = s ^ 4 := by ring) (Real.sqrt_nonneg 3)
      have h3 : 2 * (1 + Real.sqrt 3) * s ^ 2 ≤ Real.sqrt 3 * s ^ 3 := by
        nlinarith [sq_nonneg s, show 2 * (1 + Real.sqrt 3) ≤ Real.sqrt 3 * s by nlinarith]
      calc q * Snz
          ≤ q * (s ^ 8 / q - q * s ^ 4 + s ^ 8 / q ^ 2 - s ^ 4 +
              Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q) :=
            mul_le_mul_of_nonneg_left hSnz_bound hq_pos.le
        _ = s ^ 4 * (s ^ 4 - q ^ 2 + s ^ 4 / q - q +
              Real.sqrt 3 * q ^ 2 * s - Real.sqrt 3 * s ^ 3) := by field_simp [hq_pos.ne']
        _ ≤ s ^ 4 * ((1 + Real.sqrt 3) * (s ^ 2 - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (1 + Real.sqrt 3) * (m ^ 2 - m) ^ 2 := by rw [← hs2]; ring
    rw [div_le_iff₀ (by linarith)]
    have hmul : q * Snz ≤ (((distanceSet E).card : ℝ) * (1 + Real.sqrt 3)) * Snz := by
      linarith [mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt 3)]
    exact le_of_mul_le_mul_right hmul hSnz_pos

private lemma rpow_neg_two_thirds_ge_two_div {q : ℝ} (hq : 8 ≤ q) :
    2 / q ≤ q ^ (-(2 : ℝ) / 3) := by
  have hq_pos : 0 < q := by linarith
  refine le_of_pow_le_pow_left (n := 3) (by norm_num) (Real.rpow_nonneg hq_pos.le _) ?_
  rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq_pos.le,
    show -(2 : ℝ) / 3 * (3 : ℕ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
    Real.rpow_natCast, div_pow, div_le_iff₀ (pow_pos hq_pos 3)]
  linarith [show (q ^ 2)⁻¹ * q ^ 3 = q by field_simp [hq_pos.ne']]

private lemma quad_pair_on_interval {q s y : ℝ} (a b : ℝ) (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hq2 : q ^ 2 ≤ s ^ 3) (hs4 : s ^ 4 ≤ q ^ 3)
    (hnum : 0 ≤ b ∧ a < b ∧ a ^ 3 ≤ q ^ 2 ∧ q ^ 3 ≤ b ^ 4 ∧
      0 ≤ 7 / 4 - 4 / q ∧ 0 ≤ 2 * (7 / 4 - 4 / q) * a - q / 2 ∧
      0 ≤ 2 * (1 - 2 / q) * a ^ 2 +
        ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) * (q - 1 / 3) - ((q + a) / 2) ^ 2 ∧
      0 ≤ 2 * (1 - 2 / q) - 2 * ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) / q ∧
      0 ≤ ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) *
        (2 * a ^ 2 / q - 2 + (19 / 11 : ℝ) * a) - 2 * (1 - 2 / q) * a ^ 2 - 2 + (q + a) ∧
      0 ≤ ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) *
        (2 * b ^ 2 / q - 2 + (19 / 11 : ℝ) * b) - 2 * (1 - 2 / q) * b ^ 2 - 2 + (q + b)) :
    0 ≤ y ^ 2 + (((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) *
        (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) - 2 * (1 - 2 / q) * s ^ 2 - 2) * y +
      (2 * (1 - 2 / q) * s ^ 2 +
        ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) * (q - 1 / 3)) := by
  obtain ⟨hb, hab, ha3, hb4, hc1, hc2, hc3, hc4, hpa, hpb⟩ := hnum
  let K_lb := (q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))
  let t0 := (q + s) / 2
  have hlo : 0 ≤ s - a := sub_nonneg.mpr
    (le_of_pow_le_pow_left (n := 3) (by norm_num) hs (ha3.trans hq2))
  have hhi : 0 ≤ b - s := sub_nonneg.mpr
    (le_of_pow_le_pow_left (n := 4) (by norm_num) hb (hs4.trans hb4))
  have h1 : 0 ≤ 2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3) - t0 ^ 2 := by
    have hid1 : 2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3) - t0 ^ 2 =
        (7 / 4 - 4 / q) * (s - a) ^ 2 + (2 * (7 / 4 - 4 / q) * a - q / 2) * (s - a) +
          (2 * (1 - 2 / q) * a ^ 2 + K_lb * (q - 1 / 3) - ((q + a) / 2) ^ 2) := by
      dsimp only [K_lb, t0]; ring
    rw [hid1]
    exact add_nonneg (add_nonneg (mul_nonneg hc1 (sq_nonneg _)) (mul_nonneg hc2 hlo)) hc3
  have h2 : 0 ≤ K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2 + 2 * t0 := by
    have hid2 : (b - a) * (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
        2 * (1 - 2 / q) * s ^ 2 - 2 + 2 * t0) =
      (K_lb * (2 * b ^ 2 / q - 2 + (19 / 11 : ℝ) * b) -
          2 * (1 - 2 / q) * b ^ 2 - 2 + (q + b)) * (s - a) +
        (K_lb * (2 * a ^ 2 / q - 2 + (19 / 11 : ℝ) * a) -
          2 * (1 - 2 / q) * a ^ 2 - 2 + (q + a)) * (b - s) +
        (2 * (1 - 2 / q) - 2 * K_lb / q) * (b - a) * (s - a) * (b - s) := by
      dsimp only [K_lb, t0]; ring
    have hprod : 0 ≤ (b - a) * (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
        2 * (1 - 2 / q) * s ^ 2 - 2 + 2 * t0) := by
      rw [hid2]
      exact add_nonneg (add_nonneg (mul_nonneg hpb hlo) (mul_nonneg hpa hhi))
        (mul_nonneg (mul_nonneg (mul_nonneg hc4 (sub_pos.mpr hab).le) hlo) hhi)
    exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hab)
  have hidy : y ^ 2 + (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
        2 * (1 - 2 / q) * s ^ 2 - 2) * y + (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3)) =
      (y - t0) ^ 2 + (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
        2 * (1 - 2 / q) * s ^ 2 - 2 + 2 * t0) * y +
      (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3) - t0 ^ 2) := by ring
  change 0 ≤ y ^ 2 + (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2) * y + (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3))
  rw [hidy]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h2 hy)) h1

private lemma small_q_mod_four_eq_one_quad {q s y : ℝ}
    (hq_cases : q = 9 ∨ q = 13 ∨ q = 17 ∨ q = 21 ∨ q = 25 ∨ q = 29 ∨ q = 33 ∨ q = 37)
    (hs_pos : 0 < s) (hy : 0 ≤ y) (hq2_le_s3 : q ^ 2 ≤ s ^ 3) (hs4_le_q3 : s ^ 4 ≤ q ^ 3) :
    0 ≤ y ^ 2 + (((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) *
        (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) - 2 * (1 - 2 / q) * s ^ 2 - 2) * y +
      (2 * (1 - 2 / q) * s ^ 2 +
        ((q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2))) * (q - 1 / 3)) := by
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quad_pair_on_interval (43 / 10) (52 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (55 / 10) (69 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (66 / 10) (84 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (76 / 10) (99 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (85 / 10) (112 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (94 / 10) (125 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (102 / 10) (138 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)
  · exact quad_pair_on_interval (111 / 10) (151 / 10) hs_pos.le hy hq2_le_s3 hs4_le_q3 (by norm_num)

private lemma large_q_mod_four_eq_one_lin {q s K_lb : ℝ} (hq : 41 ≤ q) (hs_pos : 0 < s)
    (hK_nn : 0 ≤ K_lb) (hK_eq : K_lb * (q + (7 / 4 : ℝ) * (q - 2)) = (q - 2) ^ 2)
    (hq2_le_s3 : q ^ 2 ≤ s ^ 3) (hs4_le_q3 : s ^ 4 ≤ q ^ 3) :
    0 ≤ K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) - 2 * (1 - 2 / q) * s ^ 2 - 2 := by
  have hq41 : 0 ≤ q - 41 := sub_nonneg.mpr hq
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 41) hq
  have hq2_nn : 0 ≤ q - 2 := (by norm_num : (0 : ℝ) ≤ 41 - 2).trans (sub_le_sub_right hq 2)
  have hden_pos : 0 < q + (7 / 4 : ℝ) * (q - 2) :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (by norm_num) hq2_nn)
  have hK_le : 0 ≤ q - 2 - K_lb := by
    have h1 : 0 ≤ (q - 2 - K_lb) * (q + (7 / 4 : ℝ) * (q - 2)) := by
      rw [sub_mul, hK_eq, show (q - 2) * (q + (7 / 4 : ℝ) * (q - 2)) - (q - 2) ^ 2 =
        (7 / 4 : ℝ) * (q - 2) ^ 2 + 2 * (q - 2) by ring]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) hq2_nn)
    exact nonneg_of_mul_nonneg_left h1 hden_pos
  have hs_ge11 : (11 : ℝ) ≤ s :=
    le_of_pow_le_pow_left (n := 3) (by norm_num) hs_pos.le
      ((by norm_num : (11 : ℝ) ^ 3 ≤ 41 ^ 2).trans
        ((pow_le_pow_left₀ (by norm_num) hq 2).trans hq2_le_s3))
  have hs_le_q : s ≤ (2 / 5 : ℝ) * q := by
    have h41 : (1 : ℝ) ≤ (16 / 625 : ℝ) * q :=
      (by norm_num : (1 : ℝ) ≤ (16 / 625 : ℝ) * 41).trans
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    refine le_of_pow_le_pow_left (n := 4) (by norm_num) (mul_nonneg (by norm_num) hq_pos.le) ?_
    calc s ^ 4 ≤ q ^ 3 := hs4_le_q3
      _ = q ^ 3 * 1 := (mul_one _).symm
      _ ≤ q ^ 3 * ((16 / 625 : ℝ) * q) := mul_le_mul_of_nonneg_left h41 (pow_nonneg hq_pos.le 3)
      _ = ((2 / 5 : ℝ) * q) ^ 4 := by ring
  have hcoeff_pos : 0 ≤ K_lb * (129 / 55 : ℝ) - ((4 / 5 : ℝ) * (q - 2) + 2 / 11) := by
    have hprod_ge : 0 ≤ (K_lb * (129 / 55 : ℝ) - ((4 / 5 : ℝ) * (q - 2) + 2 / 11)) *
        (q + (7 / 4 : ℝ) * (q - 2)) := by
      have hexp : (K_lb * (129 / 55 : ℝ) - ((4 / 5 : ℝ) * (q - 2) + 2 / 11)) *
          (q + (7 / 4 : ℝ) * (q - 2)) =
        (129 / 55 : ℝ) * (K_lb * (q + (7 / 4 : ℝ) * (q - 2))) -
          ((4 / 5 : ℝ) * (q - 2) + 2 / 11) * (q + (7 / 4 : ℝ) * (q - 2)) := by ring
      have hexp2 : (129 / 55 : ℝ) * (q - 2) ^ 2 -
          ((4 / 5 : ℝ) * (q - 2) + 2 / 11) * (q + (7 / 4 : ℝ) * (q - 2)) =
        (8 / 55 : ℝ) * (q - 41) ^ 2 + (1017 / 110 : ℝ) * (q - 41) + 15287 / 110 := by ring
      rw [hexp, hK_eq, hexp2]
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) hq41)) (by norm_num)
    exact nonneg_of_mul_nonneg_left hprod_ge hden_pos
  have hquad_s : (2 * (1 - 2 / q) - 2 * K_lb / q) * s ^ 2 ≤
      ((4 / 5 : ℝ) * (q - 2) - (4 / 5 : ℝ) * K_lb) * s := by
    have hpos_c : 0 ≤ 2 * (1 - 2 / q) - 2 * K_lb / q := by
      rw [show 2 * (1 - 2 / q) - 2 * K_lb / q = 2 * (q - 2 - K_lb) / q by field_simp [hq_pos.ne']]
      exact div_nonneg (mul_nonneg (by norm_num) hK_le) hq_pos.le
    calc (2 * (1 - 2 / q) - 2 * K_lb / q) * s ^ 2
        = ((2 * (1 - 2 / q) - 2 * K_lb / q) * s) * s := by ring
      _ ≤ ((2 * (1 - 2 / q) - 2 * K_lb / q) * s) * ((2 / 5 : ℝ) * q) :=
          mul_le_mul_of_nonneg_left hs_le_q (mul_nonneg hpos_c hs_pos.le)
      _ = ((4 / 5 : ℝ) * (q - 2) - (4 / 5 : ℝ) * K_lb) * s := by field_simp [hq_pos.ne']; ring
  have hconst_s : 2 * K_lb + 2 ≤ (2 * K_lb + 2) / 11 * s := by
    calc 2 * K_lb + 2 = (2 * K_lb + 2) / 11 * 11 := by ring
      _ ≤ (2 * K_lb + 2) / 11 * s := mul_le_mul_of_nonneg_left hs_ge11 (by positivity)
  have hid : K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) - 2 * (1 - 2 / q) * s ^ 2 - 2 =
      (K_lb * (129 / 55) - (4 / 5 * (q - 2) + 2 / 11)) * s +
        (((4 / 5) * (q - 2) - (4 / 5) * K_lb) * s - (2 * (1 - 2 / q) - 2 * K_lb / q) * s ^ 2) +
        ((2 * K_lb + 2) / 11 * s - (2 * K_lb + 2)) := by ring
  rw [hid]
  exact add_nonneg (add_nonneg (mul_nonneg hcoeff_pos hs_pos.le) (sub_nonneg.mpr hquad_s))
    (sub_nonneg.mpr hconst_s)

private lemma nat_cast_mod_four_eq_one_lt_41 {n : ℕ} (hn9 : 9 ≤ n) (hn4 : n % 4 = 1)
    (hlt : ¬ 41 ≤ n) :
    (n : ℝ) = 9 ∨ (n : ℝ) = 13 ∨ (n : ℝ) = 17 ∨ (n : ℝ) = 21 ∨
      (n : ℝ) = 25 ∨ (n : ℝ) = 29 ∨ (n : ℝ) = 33 ∨ (n : ℝ) = 37 := by
  rcases (by omega :
    n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 21 ∨ n = 25 ∨ n = 29 ∨ n = 33 ∨ n = 37) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma planar_S0_bound {q m s : ℝ} (hq9 : 9 ≤ q) (hm_pos : 0 < m) (hs_pos : 0 < s)
    (hs2 : s ^ 2 = m) (hq2_le_s3 : q ^ 2 ≤ s ^ 3) :
    (cehikConst q * q) * (m ^ 4 / q - q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2 +
        Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q) ≤
      (1 - 2 / q) ^ 2 * m ^ 4 - (cehikConst q * q) * (q - 1 / 3) * m ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hden_pos : 0 < 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3) := by
    have hq_rpow : q ^ (-(2 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith
  have hCq_pos : 0 < cehikConst q := cehikConst_pos (by linarith)
  let r : ℝ := q ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr3 : r ^ 3 = q := by
    rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq_pos.le]; norm_num
  have hr_neg2 : q ^ (-(2 : ℝ) / 3) = (r ^ 2)⁻¹ := by
    rw [← hr3, ← Real.rpow_natCast r 3, ← Real.rpow_mul hr_pos.le,
      show ((3 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  have hr2_le_s : r ^ 2 ≤ s := le_of_pow_le_pow_left (n := 3) (by norm_num) hs_pos.le
    (by calc (r ^ 2) ^ 3 = q ^ 2 := by rw [← hr3]; ring
          _ ≤ s ^ 3 := hq2_le_s3)
  have hr2_gt1 : 1 < r ^ 2 := by
    have hr_gt1 : 1 < r := by
      by_contra hle; linarith [pow_le_pow_left₀ hr_pos.le (le_of_not_gt hle) 3]
    nlinarith
  have hrad_diff : q ^ 2 * s ^ 5 - s ^ 7 ≤ (1 - q ^ (-(2 : ℝ) / 3)) * s ^ 8 := by
    rw [hr_neg2, ← hr3]
    have h1 : (1 - (r ^ 2)⁻¹) * s ^ 8 - (r ^ 6 * s ^ 5 - s ^ 7) =
        s ^ 5 / r ^ 2 * ((s - r ^ 2) * ((r ^ 2 - 1) * s ^ 2 + r ^ 4 * s + r ^ 6)) := by
      field_simp [hr_pos.ne']; ring
    have hfac : 0 ≤ (r ^ 2 - 1) * s ^ 2 + r ^ 4 * s + r ^ 6 :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg s)) (by positivity))
        (by positivity)
    have hprod : 0 ≤ s ^ 5 / r ^ 2 * ((s - r ^ 2) * ((r ^ 2 - 1) * s ^ 2 + r ^ 4 * s + r ^ 6)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hfac)
    linarith
  have hrem_sq : -q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2 ≤
      -(q - 1 / 3) * m ^ 2 := by
    linarith [sq_nonneg (m ^ 2 / q - 2 * m / 3),
      show (-(q - 1 / 3) * m ^ 2) - (-q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2) =
        3 * (m ^ 2 / q - 2 * m / 3) ^ 2 by field_simp [hq_pos.ne']; ring]
  set S0 : ℝ := m ^ 4 / q - q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2 +
    Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q
  have hqS0 : q * S0 ≤ (1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3)) * m ^ 4 -
      q * (q - 1 / 3) * m ^ 2 := by
    have hmul_s3 := mul_le_mul_of_nonneg_left hrad_diff (Real.sqrt_nonneg 3)
    rw [show s ^ 8 = m ^ 4 by rw [← hs2]; ring] at hmul_s3
    linarith [mul_le_mul_of_nonneg_left hrem_sq hq_pos.le,
      show q * S0 = m ^ 4 + Real.sqrt 3 * (q ^ 2 * s ^ 5 - s ^ 7) +
        q * (-q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2) by
          dsimp only [S0]; field_simp [hq_pos.ne']; ring]
  have hCq_mul : cehikConst q * (1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3)) =
      (1 - 2 / q) ^ 2 := by rw [cehikConst_def, div_mul_cancel₀ _ hden_pos.ne', div_eq_mul_inv]
  calc (cehikConst q * q) * S0 = cehikConst q * (q * S0) := by ring
    _ ≤ cehikConst q * ((1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3)) * m ^ 4 -
          q * (q - 1 / 3) * m ^ 2) := mul_le_mul_of_nonneg_left hqS0 hCq_pos.le
    _ = (1 - 2 / q) ^ 2 * m ^ 4 - (cehikConst q * q) * (q - 1 / 3) * m ^ 2 := by
        rw [mul_sub, ← mul_assoc, hCq_mul]; ring

private lemma planar_K_ge_lb {q : ℝ} (hq9 : 9 ≤ q) :
    (q - 2) ^ 2 / (q + (7 / 4 : ℝ) * (q - 2)) ≤ cehikConst q * q := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hrpow_ge := rpow_neg_two_thirds_ge_two_div (by linarith : (8 : ℝ) ≤ q)
  have hden_pos : 0 < 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3) := by
    have hq_rpow : q ^ (-(2 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith
  have hden1_pos : 0 < q + Real.sqrt 3 * (q - 2) := by nlinarith
  have hK_ge1 : (q - 2) ^ 2 / (q + Real.sqrt 3 * (q - 2)) ≤ cehikConst q * q := by
    rw [cehikConst_def, div_mul_eq_mul_div, div_le_div_iff₀ hden1_pos hden_pos]
    have hnum_eq : (1 - 2 * q⁻¹) ^ 2 * q * (q + Real.sqrt 3 * (q - 2)) =
        (q - 2) ^ 2 * (1 + Real.sqrt 3 - 2 * Real.sqrt 3 / q) := by field_simp [hq_pos.ne']; ring
    have hden_ineq : 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3) ≤
        1 + Real.sqrt 3 - 2 * Real.sqrt 3 / q := by
      rw [show 2 * Real.sqrt 3 / q = Real.sqrt 3 * (2 / q) by ring]; nlinarith
    nlinarith [sq_nonneg (q - 2)]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hden1_pos (by nlinarith)).trans hK_ge1

private lemma planar_poly_combine {q m s δ K K_lb S0 : ℝ} (hq9 : 9 ≤ q) (hm_pos : 0 < m)
    (hs_pos : 0 < s) (hs2 : s ^ 2 = m) (hδ_nonneg : 0 ≤ δ) (hK_pos : 0 < K)
    (hq2_le_s3 : q ^ 2 ≤ s ^ 3) (hK_ge_lb : K_lb ≤ K)
    (hS0 : K * S0 ≤ (1 - 2 / q) ^ 2 * m ^ 4 - K * (q - 1 / 3) * m ^ 2)
    (hy_poly : 0 ≤ (δ / m) ^ 2 + (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2) * (δ / m) + (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3))) :
    K * (S0 - (2 * m ^ 2 / q - 2 * m + Real.sqrt 3 * s ^ 3) * δ) ≤
      ((1 - 2 / q) * m ^ 2 + m - δ) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hs3_lo, _⟩ := sqrt_three_bounds
  set A : ℝ := (1 - 2 / q) * m ^ 2 + m
  set L : ℝ := 2 * m ^ 2 / q - 2 * m + Real.sqrt 3 * s ^ 3
  have hKL_ge : K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) ≤ K * L / m := by
    have hL_div : K * L / m = K * (2 * s ^ 2 / q - 2 + Real.sqrt 3 * s) := by
      dsimp only [L]; rw [← hs2]; field_simp [hs_pos.ne', hq_pos.ne']
    rw [hL_div]
    have hs_ge4 : 4 ≤ s := le_of_pow_le_pow_left (n := 3) (by norm_num) hs_pos.le (by nlinarith)
    have h2s_nonneg : 0 ≤ 2 * s ^ 2 / q := by positivity
    exact mul_le_mul hK_ge_lb (by nlinarith) (by linarith) hK_pos.le
  have hC_ge : m ^ 2 * (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3)) ≤ A ^ 2 - K * S0 := by
    have hm_Kq : K_lb * (q - 1 / 3) * m ^ 2 ≤ K * (q - 1 / 3) * m ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge_lb (by linarith)) (sq_nonneg m)
    rw [hs2]
    linarith [sq_nonneg m, show A ^ 2 - m ^ 2 * (2 * (1 - 2 / q) * m + K_lb * (q - 1 / 3)) =
        (1 - 2 / q) ^ 2 * m ^ 4 - K_lb * (q - 1 / 3) * m ^ 2 + m ^ 2 by dsimp only [A]; ring]
  have hB_ge : m * (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2) ≤ K * L - 2 * A := by
    linarith [mul_le_mul_of_nonneg_left hKL_ge hm_pos.le, mul_div_cancel₀ (K * L) hm_pos.ne',
      show 2 * A = m * (2 * (1 - 2 / q) * s ^ 2 + 2) by dsimp only [A]; rw [hs2]; ring]
  have hm2_poly := mul_le_mul_of_nonneg_left hy_poly (sq_nonneg m)
  have hexp_m2 : m ^ 2 * ((δ / m) ^ 2 + (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2) * (δ / m) + (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3))) =
    δ ^ 2 + (m * (K_lb * (2 * s ^ 2 / q - 2 + (19 / 11 : ℝ) * s) -
      2 * (1 - 2 / q) * s ^ 2 - 2)) * δ +
    m ^ 2 * (2 * (1 - 2 / q) * s ^ 2 + K_lb * (q - 1 / 3)) := by field_simp [hm_pos.ne']
  linarith [mul_le_mul_of_nonneg_right hB_ge hδ_nonneg, show (A - δ) ^ 2 - K * (S0 - L * δ) =
    δ ^ 2 + (K * L - 2 * A) * δ + (A ^ 2 - K * S0) by ring]

private lemma planar_mod_four_eq_one_poly_nonneg {n : ℕ} (hn9 : 9 ≤ n) (hn4 : n % 4 = 1)
    {m δ : ℝ} (hm_pos : 0 < m) (hδ_nonneg : 0 ≤ δ)
    (hq2_le_s3 : (n : ℝ) ^ 2 ≤ (Real.sqrt m) ^ 3)
    (hs4_le_q3 : (Real.sqrt m) ^ 4 ≤ (n : ℝ) ^ 3) :
    (cehikConst (n : ℝ) * (n : ℝ)) *
        ((m ^ 4 / (n : ℝ) - (n : ℝ) * m ^ 2 - 3 * m ^ 4 / (n : ℝ) ^ 2 + 4 * m ^ 3 / (n : ℝ) -
            m ^ 2 + Real.sqrt 3 * (n : ℝ) * (Real.sqrt m) ^ 5 -
            Real.sqrt 3 * (Real.sqrt m) ^ 7 / (n : ℝ)) -
          (2 * m ^ 2 / (n : ℝ) - 2 * m + Real.sqrt 3 * (Real.sqrt m) ^ 3) * δ) ≤
      ((1 - 2 / (n : ℝ)) * m ^ 2 + m - δ) ^ 2 := by
  have hq9 : (9 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn9
  have hq_pos : 0 < (n : ℝ) := by linarith
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hy_nn : 0 ≤ δ / m := div_nonneg hδ_nonneg hm_pos.le
  refine planar_poly_combine hq9 hm_pos hs_pos (Real.sq_sqrt hm_pos.le) hδ_nonneg
    (mul_pos (cehikConst_pos (by linarith)) hq_pos) hq2_le_s3 (planar_K_ge_lb hq9)
    (planar_S0_bound hq9 hm_pos hs_pos (Real.sq_sqrt hm_pos.le) hq2_le_s3) ?_
  by_cases hn41 : 41 ≤ n
  · have hK0 : 0 ≤ ((n : ℝ) - 2) ^ 2 / ((n : ℝ) + (7 / 4 : ℝ) * ((n : ℝ) - 2)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hKeq : ((n : ℝ) - 2) ^ 2 / ((n : ℝ) + (7 / 4 : ℝ) * ((n : ℝ) - 2)) *
        ((n : ℝ) + (7 / 4 : ℝ) * ((n : ℝ) - 2)) = ((n : ℝ) - 2) ^ 2 :=
      div_mul_cancel₀ _ (by linarith)
    have hlin := large_q_mod_four_eq_one_lin (Nat.ofNat_le_cast.mpr hn41) hs_pos hK0 hKeq
      hq2_le_s3 hs4_le_q3
    have hq1 : 0 ≤ 2 * (1 - 2 / (n : ℝ)) := by
      have := (div_le_one hq_pos).mpr (by linarith : 2 ≤ (n : ℝ)); linarith
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlin hy_nn))
      (add_nonneg (mul_nonneg hq1 (sq_nonneg _)) (mul_nonneg hK0 (by linarith)))
  · exact small_q_mod_four_eq_one_quad (nat_cast_mod_four_eq_one_lt_41 hn9 hn4 hn41) hs_pos
      hy_nn hq2_le_s3 hs4_le_q3

/-- **Planar `4 / 3` distance bound for `q ≡ 1 (mod 4)`** (Chapman–Erdoğan–Hart–Iosevich–Koh,
*Math. Z.* **271** (2012), 63–93): over a finite field `F` of odd characteristic with
`|F| % 4 = 1`, every planar subset `E : Finset (Fin 2 → F)` satisfying `|F| ^ (4 / 3) ≤ |E|`
determines at least `cehikConst |F| * |F|` quadratic distances in `distanceSet E`. -/
theorem theorem_1_2_mod_four_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq4 : Fintype.card F % 4 = 1) (E : Finset (Fin 2 → F))
    (hE : (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ)) :
    cehikConst (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ≤ ((distanceSet E).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hE_pos : 0 < E.card := by
    exact_mod_cast lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  have hD_ge1 : (1 : ℝ) ≤ ((distanceSet E).card : ℝ) := by
    rw [distanceSet_def]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hE_pos
    exact_mod_cast Finset.card_pos.mpr ⟨0, FiniteFieldDistance.zero_mem_quadDistSet_of_nonempty
      ⟨x, hx⟩⟩
  by_cases hcard5 : Fintype.card F = 5
  · have h5_lt1 : cehikConst 5 * 5 < 1 := by
      rw [cehikConst_def]
      have h5_rpow : (5 : ℝ) ^ (-(2 : ℝ) / 3) ≤ 23 / 50 := by
        refine le_of_pow_le_pow_left (n := 3) (by norm_num) (by norm_num) ?_
        rw [← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul (by norm_num),
          show -(2 : ℝ) / 3 * (3 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
      rw [div_mul_eq_mul_div, div_lt_one (by nlinarith)]; nlinarith
    exact (by simpa [q, hcard5] using h5_lt1 : cehikConst q * q < 1).le.trans hD_ge1
  have hq9_nat : 9 ≤ Fintype.card F := by omega
  have hq9 : (9 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq9_nat
  have hden_gt2 : 2 < 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3) := by
    have hq_rpow : q ^ (-(2 : ℝ) / 3) ≤ 6 / 25 := by
      refine le_of_pow_le_pow_left (n := 3) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq_pos.le,
        show -(2 : ℝ) / 3 * (3 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hq_pos.le, Real.rpow_natCast]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    nlinarith
  by_cases hlarge : q ^ ((3 : ℝ) / 2) ≤ (E.card : ℝ)
  · have hlarge' : (Fintype.card F : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
      simpa [show ((2 : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num] using hlarge
    have hhalf := FiniteFieldDistance.iosevich_rudnev_card_quadDistSet_ge_half hF E hlarge'
    have hnum_lt1 : (1 - 2 * q⁻¹) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 2 * q⁻¹ := by positivity
      have h2 : 2 * q⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hq_pos]; linarith
      nlinarith
    have hCq_le : cehikConst q ≤ 1 / 2 := by
      rw [cehikConst_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    rw [distanceSet_def]
    exact (mul_le_mul_of_nonneg_right hCq_le hq_pos.le).trans (by linarith)
  push Not at hlarge
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hχ1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  set m : ℝ := (E.card : ℝ)
  let s : ℝ := Real.sqrt m
  have hm_pos : 0 < m := Nat.cast_pos.mpr hE_pos
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hq2_le_s3 : q ^ 2 ≤ s ^ 3 := rpow_four_thirds_le_sq hq_pos.le hm_pos.le hE
  have hs4_le_q3 : s ^ 4 ≤ q ^ 3 := le_rpow_three_halves_sq hq_pos.le hm_pos.le hlarge.le
  let α : ℝ := q ^ 3 * FiniteFieldDistance.sphereSpectralMass e E 0
  have hN0 : (FiniteFieldDistance.distCount (0 : F) E E : ℝ) = m ^ 2 / q + α - m := by
    have hd0 := FiniteFieldDistance.distCount_zero_eq_even hF he (le_refl 1) E
    rw [hχ1] at hd0
    simp only [Int.cast_one, pow_one, one_mul, Nat.mul_one, tsub_self, pow_zero] at hd0
    dsimp only [q, m, α]; linarith [hd0]
  have hα_ge : m ^ 2 / q ≤ α := by
    have hM0_ge : ‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) 0‖ ^
        2 ≤ FiniteFieldDistance.sphereSpectralMass e E 0 := by
      rw [FiniteFieldDistance.sphereSpectralMass_def]
      exact Finset.single_le_sum
        (f := fun m : Fin 2 → F ↦
          ‖FiniteFieldDistance.vecFourier e (FiniteFieldDistance.finsetIndicator E) m‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, FiniteFieldDistance.quadNormSq_zero⟩)
    rw [FiniteFieldDistance.vecFourier_finsetIndicator_zero, norm_div, Complex.norm_natCast,
      norm_pow, Complex.norm_natCast, div_pow, ← pow_mul] at hM0_ge
    exact (by field_simp [hq_pos.ne'] : m ^ 2 / q = q ^ 3 * (m ^ 2 / q ^ 4)).trans_le
      (mul_le_mul_of_nonneg_left hM0_ge (by positivity))
  have hα_le : α ≤ q * m :=
    (mul_le_mul_of_nonneg_left (FiniteFieldDistance.sphereSpectralMass_le_card_div he E 0)
      (by positivity)).trans_eq (by dsimp only [q, m]; field_simp [hq_pos.ne'])
  have hm_gt_q : q < m := by
    have hq4_le : q ^ 4 ≤ m ^ 3 := (by ring : q ^ 4 = (q ^ 2) ^ 2).trans_le
      ((pow_le_pow_left₀ (by positivity) hq2_le_s3 2).trans_eq (by rw [← hs2]; ring))
    by_contra hle; exact absurd ((by nlinarith [pow_pos hq_pos 3] : q ^ 3 < m ^ 3).trans_le
      (pow_le_pow_left₀ hm_pos.le (le_of_not_gt hle) 3)) (lt_irrefl _)
  set Snz : ℝ := ∑ t ∈ Finset.univ.erase (0 : F), (FiniteFieldDistance.distCount t E E : ℝ) ^ 2
  have hcs : ((E.card : ℝ) ^ 2 - (FiniteFieldDistance.distCount (0 : F) E E : ℝ)) ^ 2 ≤
      ((distanceSet E).card : ℝ) * Snz :=
    sub_distCount_zero_sq_le_card_distanceSet_mul E
  have hdiff_pos : 0 < m ^ 2 - (FiniteFieldDistance.distCount (0 : F) E E : ℝ) := by
    rw [hN0]; have h1 : 0 < 1 - 1 / q := by
      have := (div_lt_one hq_pos).mpr (by linarith : 1 < q); linarith
    linarith [mul_pos (mul_pos h1 hm_pos) (by linarith : 0 < m - q),
      show m ^ 2 - (m ^ 2 / q + q * m - m) = (1 - 1 / q) * m * (m - q) by
        field_simp [hq_pos.ne']; ring]
  have hSnz_pos : 0 < Snz := by
    have hmul_pos : 0 < ((distanceSet E).card : ℝ) * Snz :=
      lt_of_lt_of_le (sq_pos_of_pos hdiff_pos) hcs
    have hSnz_nn : 0 ≤ Snz := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hSnz_nn with h0 | hpos
    · rw [← h0, mul_zero] at hmul_pos; exact absurd hmul_pos (lt_irrefl 0)
    · exact hpos
  let δ : ℝ := α - m ^ 2 / q
  let A : ℝ := (1 - 2 / q) * m ^ 2 + m
  let L : ℝ := 2 * m ^ 2 / q - 2 * m + Real.sqrt 3 * s ^ 3
  let S0 : ℝ := m ^ 4 / q - q * m ^ 2 - 3 * m ^ 4 / q ^ 2 + 4 * m ^ 3 / q - m ^ 2 +
    Real.sqrt 3 * q * s ^ 5 - Real.sqrt 3 * s ^ 7 / q
  have hSnz_le : Snz ≤ S0 - L * δ := by
    have hb := sum_ne_zero_distCount_sq_planar_le hF he E
    change Snz ≤ m ^ 4 / q - q * m ^ 2 + α ^ 2 -
      (FiniteFieldDistance.distCount (0 : F) E E : ℝ) ^ 2 +
      Real.sqrt 3 * q * m ^ ((3 : ℝ) / 2) * m -
      Real.sqrt 3 * m ^ ((3 : ℝ) / 2) * α at hb
    rw [hN0, rpow_three_halves_eq_mul_sqrt hm_pos.le,
      show α = m ^ 2 / q + δ by dsimp only [δ]; ring] at hb
    linarith [show m ^ 4 / q - q * m ^ 2 + (m ^ 2 / q + δ) ^ 2 -
        (m ^ 2 / q + (m ^ 2 / q + δ) - m) ^ 2 +
        Real.sqrt 3 * q * s ^ 3 * m - Real.sqrt 3 * s ^ 3 * (m ^ 2 / q + δ) = S0 - L * δ by
      dsimp only [S0, L]; rw [← hs2]; field_simp [hq_pos.ne']; ring]
  let K : ℝ := cehikConst q * q
  have hK_pos : 0 < K := mul_pos (cehikConst_pos (by linarith)) hq_pos
  have hquad := planar_mod_four_eq_one_poly_nonneg hq9_nat hq4 hm_pos (sub_nonneg.mpr hα_ge)
    hq2_le_s3 hs4_le_q3
  have hK_Snz : K * Snz ≤ ((distanceSet E).card : ℝ) * Snz :=
    (mul_le_mul_of_nonneg_left hSnz_le hK_pos.le).trans
      (hquad.trans ((by rw [hN0]; dsimp only [A, δ]; ring :
        (A - δ) ^ 2 = (m ^ 2 - (FiniteFieldDistance.distCount (0 : F) E E : ℝ)) ^ 2).trans_le hcs))
  exact le_of_mul_le_mul_right hK_Snz hSnz_pos

/-- **Chapman–Erdoğan–Hart–Iosevich–Koh planar `4 / 3` distance theorem** (*Math. Z.* **271**
(2012), 63–93): over a finite field `F` of odd characteristic, for every subset `E ⊆ F²` with
`|F| ^ (4 / 3) ≤ |E|`, `(1)` if `|F| ≡ 3 (mod 4)` then `|F| / (1 + √3) ≤ |distanceSet E|`, and
`(2)` if `|F| ≡ 1 (mod 4)` then `cehikConst |F| * |F| ≤ |distanceSet E|`. -/
theorem theorem_1_2_wolff_planar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F))
    (hE : (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ)) :
    (Fintype.card F % 4 = 3 →
        (Fintype.card F : ℝ) / (1 + Real.sqrt 3) ≤ ((distanceSet E).card : ℝ)) ∧
      (Fintype.card F % 4 = 1 →
        cehikConst (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ≤ ((distanceSet E).card : ℝ)) :=
  ⟨fun h3 ↦ theorem_1_2_mod_four_eq_three hF h3 E hE,
    fun h1 ↦ theorem_1_2_mod_four_eq_one hF h1 E hE⟩

end PlanarFourThirds

/-! ### Asymptotics of `cehikConst`, uniform `4 / 3` corollary, and concrete witnesses -/

section CehikAsymptoticsAndWitnesses

/-- As `q → ∞`, `cehikConst q` converges to `1 / (1 + √3)`. -/
theorem tendsto_cehikConst_atTop :
    Filter.Tendsto cehikConst Filter.atTop (nhds (1 / (1 + Real.sqrt 3))) := by
  have hrpow0 : Filter.Tendsto (fun q : ℝ ↦ q ^ (-(2 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)
  have h1 : Filter.Tendsto (fun q : ℝ ↦ 1 - 2 * q⁻¹) Filter.atTop (nhds (1 - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hnum : Filter.Tendsto (fun q : ℝ ↦ (1 - 2 * q⁻¹) ^ 2) Filter.atTop (nhds 1) := by
    simpa using h1.pow 2
  have hden : Filter.Tendsto
      (fun q : ℝ ↦ 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3))
      Filter.atTop (nhds (1 + Real.sqrt 3)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hrpow0)
  exact hnum.div hden (by positivity)

/-- Explicit uniform positive lower bound `1 / (9 * (1 + √3)) ≤ cehikConst q` for all `q ≥ 3`. -/
theorem cehikConst_ge_of_three_le {q : ℝ} (hq : 3 ≤ q) :
    1 / (9 * (1 + Real.sqrt 3)) ≤ cehikConst q := by
  have hq_pos : 0 < q := by linarith
  rw [cehikConst_def]
  have h1 : 1 / 3 ≤ 1 - 2 * q⁻¹ := by
    have : 2 * q⁻¹ ≤ 2 / 3 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    linarith
  have hrpow_pos : 0 < q ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hq_pos _
  have hrpow_le1 : q ^ (-(2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hden_pos : 0 < 1 + Real.sqrt 3 - Real.sqrt 3 * q ^ (-(2 : ℝ) / 3) := by
    nlinarith [Real.sqrt_nonneg 3]
  exact (by field_simp [show (1 + Real.sqrt 3 : ℝ) ≠ 0 by positivity] :
      1 / (9 * (1 + Real.sqrt 3)) = (1 / 9) / (1 + Real.sqrt 3)).trans_le
    ((div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by nlinarith [Real.sqrt_nonneg 3])))

/-- There exists an absolute constant `c > 0`, independent of `q`, such that `c ≤ cehikConst n`
for all integers `n ≥ 3`. -/
theorem exists_pos_lower_bound_cehikConst :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c ≤ cehikConst (n : ℝ) :=
  ⟨1 / (9 * (1 + Real.sqrt 3)), by positivity, fun n hn ↦
    cehikConst_ge_of_three_le (Nat.ofNat_le_cast.mpr hn)⟩

/-- **Planar `4 / 3` distance corollary** (Chapman–Erdoğan–Hart–Iosevich–Koh, *Math. Z.* **271**
(2012), 63–93): there exists an absolute constant `c ∈ (0, 1]` such that over every finite field
`F` of odd characteristic, every subset `E : Finset (Fin 2 → F)` with `|F| ^ (4 / 3) ≤ |E|`
satisfies `c * |F| ≤ |distanceSet E| ≤ |F|`. -/
theorem corollary_1_3_planar_four_thirds :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
        ∀ E : Finset (Fin 2 → F), (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((distanceSet E).card : ℝ) ∧
          ((distanceSet E).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  let c : ℝ := 1 / (9 * (1 + Real.sqrt 3))
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one (by positivity)]; nlinarith [Real.sqrt_nonneg 3]
  refine ⟨c, by positivity, hc_le1,
    fun {F} _ _ _ hF E hE ↦ ⟨?_, Nat.cast_le.mpr (card_distanceSet_le_card E)⟩⟩
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  rcases (by omega : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3) with h1 | h3
  · exact (mul_le_mul_of_nonneg_right
      (cehikConst_ge_of_three_le (Nat.ofNat_le_cast.mpr (by omega))) (Nat.cast_nonneg _)).trans
      (theorem_1_2_mod_four_eq_one hF h1 E hE)
  · have hcle : c ≤ 1 / (1 + Real.sqrt 3) := by
      dsimp only [c]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_nonneg 3]
    exact ((mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg _)).trans_eq
      (one_div_mul_eq_div _ _)).trans (theorem_1_2_mod_four_eq_three hF h3 E hE)

/-- Concrete non-vacuity witness on `(ZMod 3)²` (`|F| = 3 ≡ 3 (mod 4)`): a `5`-element planar
subset satisfies `3 ^ (4 / 3) ≤ 5` and instantiates `theorem_1_2_mod_four_eq_three`. -/
theorem witness_theorem_1_2_zmod_three :
    let E : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1]}
    ringChar (ZMod 3) ≠ 2 ∧ Fintype.card (ZMod 3) % 4 = 3 ∧ E.card = 5 ∧
      (Fintype.card (ZMod 3) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) ∧
      (Fintype.card (ZMod 3) : ℝ) / (1 + Real.sqrt 3) ≤ ((distanceSet E).card : ℝ) := by
  intro E; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hmod : Fintype.card (ZMod 3) % 4 = 3 := by rw [ZMod.card]
  have hcard : E.card = 5 := by decide
  have hE : (Fintype.card (ZMod 3) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hcard]
    exact rpow_div_le_of_pow_le (p := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨hchar, hmod, hcard, hE, theorem_1_2_mod_four_eq_three hchar hmod E hE⟩

/-- Concrete non-vacuity witness on `(ZMod 5)²` (`|F| = 5 ≡ 1 (mod 4)`): a `9`-element planar
grid satisfies `5 ^ (4 / 3) ≤ 9` and instantiates `theorem_1_2_mod_four_eq_one`. -/
theorem witness_theorem_1_2_zmod_five :
    let E : Finset (Fin 2 → ZMod 5) := Finset.univ.filter
      (fun x ↦ x 0 ∈ ({0, 1, 2} : Finset (ZMod 5)) ∧ x 1 ∈ ({0, 1, 2} : Finset (ZMod 5)))
    ringChar (ZMod 5) ≠ 2 ∧ Fintype.card (ZMod 5) % 4 = 1 ∧ E.card = 9 ∧
      (Fintype.card (ZMod 5) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) ∧
      cehikConst (Fintype.card (ZMod 5) : ℝ) * (Fintype.card (ZMod 5) : ℝ) ≤
        ((distanceSet E).card : ℝ) := by
  intro E; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card]
  have hcard : E.card = 9 := by decide
  have hE : (Fintype.card (ZMod 5) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hcard]
    exact rpow_div_le_of_pow_le (p := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨hchar, hmod, hcard, hE, theorem_1_2_mod_four_eq_one hchar hmod E hE⟩

/-- Concrete non-vacuity witness on `(ZMod 13)²` (`|F| = 13 ≡ 1 (mod 4)`, `|F| ≥ 9`) in the
intermediate regime `13 ^ (4 / 3) ≤ |E| ≤ 13 ^ (3 / 2)` (`|E| = 39`), instantiating
`theorem_1_2_mod_four_eq_one`. -/
theorem witness_theorem_1_2_zmod_thirteen :
    let E : Finset (Fin 2 → ZMod 13) :=
      Finset.univ.filter (fun x ↦ x 0 ∈ ({0, 1, 2} : Finset (ZMod 13)))
    ringChar (ZMod 13) ≠ 2 ∧ Fintype.card (ZMod 13) % 4 = 1 ∧ E.card = 39 ∧
      (Fintype.card (ZMod 13) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) ∧
      (E.card : ℝ) ≤ (Fintype.card (ZMod 13) : ℝ) ^ ((3 : ℝ) / 2) ∧
      cehikConst (Fintype.card (ZMod 13) : ℝ) * (Fintype.card (ZMod 13) : ℝ) ≤
        ((distanceSet E).card : ℝ) := by
  intro E; have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hchar : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hmod : Fintype.card (ZMod 13) % 4 = 1 := by rw [ZMod.card]
  have hcard : E.card = 39 := by decide
  have hE_lo : (Fintype.card (ZMod 13) : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hcard]
    exact rpow_div_le_of_pow_le (p := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hE_hi : (E.card : ℝ) ≤ (Fintype.card (ZMod 13) : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [ZMod.card, hcard]
    exact le_rpow_div_of_pow_le (p := 3) (q := 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hchar, hmod, hcard, hE_lo, hE_hi, theorem_1_2_mod_four_eq_one hchar hmod E hE_lo⟩

end CehikAsymptoticsAndWitnesses

end Papers.arxiv_2208_07781

end
