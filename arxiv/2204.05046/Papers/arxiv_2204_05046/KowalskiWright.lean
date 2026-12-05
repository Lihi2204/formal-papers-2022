module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RootLocation
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Kowalski–Wright Root Separation and the Sparse Two-Term Model

Quantitative root-separation bounds via Pellet's theorem and Fujiwara's bound for normalized
complex polynomials, and the two-term sparse model, from `main.tex` (`arXiv:2204.05046v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05046

open Polynomial

/-! ### Explicit constants and Pellet–Fujiwara separation for Kowalski–Wright -/

/-- Upper root-radius bound $1 + 2 / \gamma$ for Kowalski–Wright separation. -/
noncomputable def kowalskiWrightUpperRadius (γ : ℝ) : ℝ := 1 + 2 / γ
/-- Definitional unfolding of `kowalskiWrightUpperRadius`. -/
theorem kowalskiWrightUpperRadius_def (γ : ℝ) : kowalskiWrightUpperRadius γ = 1 + 2 / γ := by rfl
/-- Threshold $\delta_{\max}(d, \gamma) = \gamma / (2 d (2 (1 + 2 / \gamma))^d)$. -/
noncomputable def kowalskiWrightDeltaMax (d : ℕ) (γ : ℝ) : ℝ :=
  γ / (2 * (d : ℝ) * (2 * kowalskiWrightUpperRadius γ) ^ d)
/-- Definitional unfolding of `kowalskiWrightDeltaMax`. -/
theorem kowalskiWrightDeltaMax_def (d : ℕ) (γ : ℝ) :
    kowalskiWrightDeltaMax d γ = γ / (2 * (d : ℝ) * (2 * kowalskiWrightUpperRadius γ) ^ d) := by rfl
/-- Lower separation constant $c_1(d) = 1 / (4 d)$ for the $k$ large roots. -/
noncomputable def kowalskiWrightLowerConst (d : ℕ) : ℝ := 1 / (4 * (d : ℝ))
/-- Definitional unfolding of `kowalskiWrightLowerConst`. -/
theorem kowalskiWrightLowerConst_def (d : ℕ) :
    kowalskiWrightLowerConst d = 1 / (4 * (d : ℝ)) := by rfl
/-- Strict lower bound `1 < kowalskiWrightUpperRadius γ` for `0 < γ`. -/
theorem one_lt_kowalskiWrightUpperRadius {γ : ℝ} (hγ : 0 < γ) :
    1 < kowalskiWrightUpperRadius γ := by
  rw [kowalskiWrightUpperRadius_def]; linarith [div_pos zero_lt_two hγ]
/-- Positivity of `kowalskiWrightUpperRadius` for `0 < γ`. -/
theorem kowalskiWrightUpperRadius_pos {γ : ℝ} (hγ : 0 < γ) : 0 < kowalskiWrightUpperRadius γ :=
  zero_lt_one.trans (one_lt_kowalskiWrightUpperRadius hγ)
/-- Positivity of `kowalskiWrightDeltaMax` for `1 ≤ d` and `0 < γ`. -/
theorem kowalskiWrightDeltaMax_pos {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    0 < kowalskiWrightDeltaMax d γ := by
  rw [kowalskiWrightDeltaMax_def]; exact div_pos hγ (mul_pos (mul_pos two_pos
    (Nat.cast_pos.mpr hd)) (pow_pos (mul_pos two_pos (kowalskiWrightUpperRadius_pos hγ)) d))
/-- Positivity of `kowalskiWrightLowerConst` for `1 ≤ d`. -/
theorem kowalskiWrightLowerConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < kowalskiWrightLowerConst d := by
  rw [kowalskiWrightLowerConst_def]
  exact one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hd))

/-- Every complex polynomial of degree `d` admits a modulus-decreasing root enumeration. -/
theorem exists_sorted_isRootEnumeration_of_natDegree {d : ℕ} (p : ℂ[X]) (hp : p.natDegree = d) :
    ∃ z : Fin d → ℂ, p.IsRootEnumeration z ∧ Antitone (fun i ↦ ‖z i‖) := by
  have hdeg : (p.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin d) := by simp [hp]
  obtain ⟨w, hw⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg).mpr (IsAlgClosed.splits _)
  let σ := Tuple.sortDesc (fun i ↦ ‖w i‖)
  exact ⟨w ∘ σ, (Polynomial.isRootEnumeration_comp_equiv_iff σ).mpr hw,
    by simpa [Function.comp_def] using Tuple.antitone_sortDesc (fun i ↦ ‖w i‖)⟩

private lemma rpow_inv_le_of_div_le {a C : ℝ} (ha : 0 ≤ a) (hC : 1 ≤ C) (hac : a ≤ C)
    {n : ℕ} (hn : 1 ≤ n) : a ^ (1 / (n : ℝ)) ≤ C :=
  (Real.rpow_le_rpow ha hac (by positivity)).trans <| (Real.rpow_le_rpow_of_exponent_le hC
    (div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity))).trans_eq (Real.rpow_one C)

private lemma norm_root_le_two_mul {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]} (hp : p.natDegree = d)
    {C : ℝ} (hC : 1 ≤ C) (hle : ∀ l ≤ d, ‖p.coeff l‖ ≤ C * ‖p.coeff d‖)
    {z : ℂ} (hz : z ∈ p.roots) : ‖z‖ ≤ 2 * C := by
  have hlc_pos : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_mem_roots hz))
  have hlc : ‖p.leadingCoeff‖ = ‖p.coeff d‖ := by rw [leadingCoeff, hp]
  have hnn : (Finset.Ico 1 p.natDegree).sup (fun k ↦ (‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊) ^
      (1 / ((p.natDegree - k : ℕ) : ℝ))) ≤ ⟨C, by linarith⟩ := Finset.sup_le fun k hk ↦
    mod_cast rpow_inv_le_of_div_le (by positivity) hC ((div_le_iff₀ hlc_pos).mpr
      (hlc ▸ hle k (hp ▸ (Finset.mem_Ico.mp hk).2.le))) (by have := (Finset.mem_Ico.mp hk).2; omega)
  refine (Polynomial.norm_le_fujiwaraBound_of_mem_roots hz).trans ?_
  rw [Polynomial.fujiwaraBound_of_natDegree_ne_zero (by omega)]
  exact mul_le_mul_of_nonneg_left (max_le (rpow_inv_le_of_div_le (by positivity) hC
    ((div_le_iff₀ (by positivity)).mpr (by have := hle 0 (Nat.zero_le d); nlinarith)) (hp ▸ hd))
    (by exact_mod_cast hnn)) zero_le_two

/-- In the $k = 0$ regime, $\|a_l\| \le 1$ ($l \le d$) and $0 < \gamma \le \|a_d\|$ give
$\|z\| \le 2 / \gamma$ for every root $z$ via Fujiwara's bound. -/
theorem norm_root_le_two_div_of_leadingCoeff_ge {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hp : p.natDegree = d) (hle : ∀ l ≤ d, ‖p.coeff l‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lead : γ ≤ ‖p.coeff d‖) {z : ℂ} (hz : z ∈ p.roots) : ‖z‖ ≤ 2 / γ :=
  (norm_root_le_two_mul hd hp (one_le_one_div hγ (hγ_lead.trans (hle d le_rfl)))
    (fun l hl ↦ (hle l hl).trans (by rw [one_div, inv_mul_eq_div, one_le_div hγ]; exact hγ_lead))
    hz).trans_eq (by ring)

/-- When $\|a_l\| \le \|a_d\|$ for all $l \le d$, Fujiwara's bound yields $\|z\| \le 2$. -/
theorem norm_root_le_two_of_norm_coeff_le_leadingCoeff {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hp : p.natDegree = d) (hle : ∀ l ≤ d, ‖p.coeff l‖ ≤ ‖p.coeff d‖)
    {z : ℂ} (hz : z ∈ p.roots) : ‖z‖ ≤ 2 :=
  (norm_root_le_two_mul hd hp le_rfl (fun l hl ↦ by simpa using hle l hl) hz).trans_eq (mul_one 2)

private lemma pellet_dom_of_radius {d k : ℕ} {p : ℂ[X]} (hle : ∀ l ≤ d, ‖p.coeff l‖ ≤ 1)
    (hk : k ≤ d) {γ r : ℝ} (hγ : 0 < γ) (hγ_coeff : γ ≤ ‖p.coeff (d - k)‖)
    (hr : kowalskiWrightUpperRadius γ ≤ r) {Δ : ℝ} (hΔ_pos : 0 ≤ Δ)
    (hupp_le : (k : ℝ) * Δ * r ^ k ≤ γ / 2)
    (hδ_ub : ∀ j : Fin k, ‖p.coeff (d - (j : ℕ))‖ ≤ Δ) :
    ∑ j ∈ (Finset.range (d + 1)).erase (d - k), ‖p.coeff j‖ * r ^ j <
      ‖p.coeff (d - k)‖ * r ^ (d - k) := by
  have hr1 : 1 ≤ r := (one_lt_kowalskiWrightUpperRadius hγ).le.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr_sub : 2 / γ ≤ r - 1 := by rw [kowalskiWrightUpperRadius_def] at hr; linarith
  have hlow : ∑ j ∈ Finset.range (d - k), ‖p.coeff j‖ * r ^ j < (γ / 2) * r ^ (d - k) := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (d - k)) ↦ mul_le_of_le_one_left
      (pow_nonneg hr0.le j) (hle j (by have := Finset.mem_range.mp hj; omega))
    have h2 : ∑ j ∈ Finset.range (d - k), r ^ j < r ^ (d - k) / (r - 1) := by
      rw [lt_div_iff₀ ((div_pos zero_lt_two hγ).trans_le hr_sub), geom_sum_mul r (d - k)]; linarith
    have h3 : r ^ (d - k) / (r - 1) ≤ (γ / 2) * r ^ (d - k) := (div_le_div_of_nonneg_left
      (pow_nonneg hr0.le _) (div_pos zero_lt_two hγ) hr_sub).trans_eq (by field_simp)
    linarith
  have hupp : ∑ j ∈ Finset.Ico (d - k + 1) (d + 1), ‖p.coeff j‖ * r ^ j ≤ (γ / 2) * r ^ (d - k) :=
    (Finset.sum_le_sum (g := fun _ ↦ Δ * r ^ k * r ^ (d - k)) fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact (mul_le_mul (by simpa [show d - (d - j) = j by omega] using hδ_ub ⟨d - j, by omega⟩)
        (by rw [← pow_add]; exact pow_le_pow_right₀ hr1 (by omega))
        (pow_nonneg hr0.le _) hΔ_pos).trans_eq (mul_assoc _ _ _).symm).trans <| by
      rw [Finset.sum_const, show (Finset.Ico (d - k + 1) (d + 1)).card = k by
        rw [Nat.card_Ico]; omega, nsmul_eq_mul]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hupp_le (pow_nonneg hr0.le _)
  rw [show (Finset.range (d + 1)).erase (d - k) = Finset.range (d - k) ∪
      Finset.Ico (d - k + 1) (d + 1) by ext j; simp only [Finset.mem_erase, Finset.mem_range,
        Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega)]
  linarith [mul_le_mul_of_nonneg_right hγ_coeff (pow_nonneg hr0.le (d - k))]

private lemma order_from_card_roots_lt {d k : ℕ} (hk : k ≤ d) {p : ℂ[X]} {r : ℝ}
    (hcard : (p.roots.filter fun w ↦ ‖w‖ < r).card = d - k)
    {z : Fin d → ℂ} (hz : p.IsRootEnumeration z) (hanti : Antitone (fun i ↦ ‖z i‖)) :
    (∀ i : Fin d, (i : ℕ) < k → r ≤ ‖z i‖) ∧ (∀ i : Fin d, k ≤ (i : ℕ) → ‖z i‖ < r) := by
  have hlt : (Finset.univ.filter fun i : Fin d ↦ ‖z i‖ < r).card = d - k := by
    rw [show p.roots = (Finset.univ : Finset (Fin d)).val.map z by
      simpa using Polynomial.isRootEnumeration_iff.mp hz, Multiset.filter_map,
      Multiset.card_map] at hcard; simpa [Finset.card_def] using hcard
  have hge : (Finset.univ.filter fun i : Fin d ↦ r ≤ ‖z i‖).card = k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin d ↦ ‖z i‖ < r)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h; omega
  refine ⟨fun i hi ↦ by_contra fun h ↦ ?_, fun i hi ↦ by_contra fun h ↦ ?_⟩
  · have := (Finset.card_le_card fun j (hj : j ∈ Finset.Ici i) ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hanti (Finset.mem_Ici.mp hj)).trans_lt (not_le.mp h)⟩).trans_eq hlt
    rw [Fin.card_Ici] at this; omega
  · have := (Finset.card_le_card fun j (hj : j ∈ Finset.Iic i) ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (not_lt.mp h).trans (hanti (Finset.mem_Iic.mp hj))⟩).trans_eq hge
    rw [Fin.card_Iic] at this; omega

/-- Quantitative Pellet separation theorem (Kowalski–Wright): under normalization
$\max_{0 \le l \le d} \|a_l\| = 1$, $\gamma \le \|a_{d-k}\|$, and
$\|a_{d-j}\| \le \delta_j \le \delta_{\max}(d, \gamma)$ ($0 \le j < k$), Pellet isolates $d - k$
roots inside $R_0 = 1 + 2 / \gamma$ and $k$ roots outside $R_1 \ge R_0$, with zero-free annulus
$R_0 \le \|w\| \le R_1$. -/
theorem kowalskiWright_pellet_separation {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]} (hp : p.natDegree = d)
    (hmax : (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
      (fun l ↦ ‖p.coeff l‖) = 1)
    {k : ℕ} (hk : k ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ_coeff : γ ≤ ‖p.coeff (d - k)‖)
    {δ : Fin k → ℝ} (hδ_pos : ∀ j : Fin k, 0 < δ j)
    (hδ_coeff : ∀ j : Fin k, ‖p.coeff (d - (j : ℕ))‖ ≤ δ j)
    (hδ_small : ∀ j : Fin k, δ j ≤ kowalskiWrightDeltaMax d γ) :
    let R₀ := kowalskiWrightUpperRadius γ
    (p.roots.filter fun w ↦ ‖w‖ < R₀).card = d - k ∧
    (∀ (hk0 : 0 < k), let Δ := Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ
      let R₁ := (1 / 2) * (γ / (2 * (k : ℝ) * Δ)) ^ (1 / (k : ℝ))
      R₀ ≤ R₁ ∧ kowalskiWrightLowerConst d * (γ / Δ) ^ (1 / (d : ℝ)) ≤ R₁ ∧
      (p.roots.filter fun w ↦ ‖w‖ < R₁).card = d - k ∧
      (∀ w : ℂ, R₀ ≤ ‖w‖ → ‖w‖ ≤ R₁ → p.eval w ≠ 0)) ∧
    (∀ z : Fin d → ℂ, p.IsRootEnumeration z → Antitone (fun i ↦ ‖z i‖) →
      (∀ i : Fin d, k ≤ (i : ℕ) → ‖z i‖ < R₀) ∧
      (∀ (hk0 : 0 < k) (i : Fin d), (i : ℕ) < k → kowalskiWrightLowerConst d *
        (γ / Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ) ^ (1 / (d : ℝ)) ≤ ‖z i‖)) := by
  intro R₀; have hR₀_pos := kowalskiWrightUpperRadius_pos hγ
  have h1_lt_R₀ := one_lt_kowalskiWrightUpperRadius hγ
  have hle : ∀ l ≤ d, ‖p.coeff l‖ ≤ 1 := fun l hl ↦ (Finset.le_sup' (fun j ↦ ‖p.coeff j‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans_eq hmax
  have hdeg : ∀ j > d, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp ▸ hj)
  have hΔ_k (hk0 : 0 < k) :
      Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ ≤ γ / (2 * (k : ℝ) * (2 * R₀) ^ k) :=
    (Finset.sup'_le _ _ fun j _ ↦ hδ_small j).trans <| by
      rw [kowalskiWrightDeltaMax_def]
      exact div_le_div_of_nonneg_left hγ.le (by positivity) <| mul_le_mul
        (by exact_mod_cast Nat.mul_le_mul_left 2 hk) (pow_le_pow_right₀ (by linarith) hk)
        (by positivity) (by positivity)
  have hdom₀ : ∑ j ∈ (Finset.range (d + 1)).erase (d - k), ‖p.coeff j‖ * R₀ ^ j <
      ‖p.coeff (d - k)‖ * R₀ ^ (d - k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact pellet_dom_of_radius hle hk hγ hγ_coeff le_rfl le_rfl
        (by simpa using div_nonneg hγ.le zero_le_two) (fun j ↦ Fin.elim0 j)
    · set Δ := Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ
      have hΔ_pos : 0 < Δ := (hδ_pos ⟨0, hk0⟩).trans_le (Finset.le_sup' δ (Finset.mem_univ _))
      exact pellet_dom_of_radius hle hk hγ hγ_coeff le_rfl hΔ_pos.le
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀_pos.le (by linarith : R₀ ≤ 2 * R₀) k)
          (by positivity)).trans (by have := (le_div_iff₀ (by positivity)).mp (hΔ_k hk0); linarith))
        fun j ↦ (hδ_coeff j).trans (Finset.le_sup' δ (Finset.mem_univ j))
  have hcard₀ := Polynomial.card_roots_lt_eq_of_pellet hdeg (Nat.sub_le _ _) hR₀_pos hdom₀
  have hpart1 (hk0 : 0 < k) :
      let Δ := Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ
      let R₁ := (1 / 2) * (γ / (2 * (k : ℝ) * Δ)) ^ (1 / (k : ℝ))
      R₀ ≤ R₁ ∧ kowalskiWrightLowerConst d * (γ / Δ) ^ (1 / (d : ℝ)) ≤ R₁ ∧
      (p.roots.filter fun w ↦ ‖w‖ < R₁).card = d - k ∧
      (∀ w : ℂ, R₀ ≤ ‖w‖ → ‖w‖ ≤ R₁ → p.eval w ≠ 0) := by
    intro Δ R₁; have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0
    have hΔ_pos : 0 < Δ := (hδ_pos ⟨0, hk0⟩).trans_le (Finset.le_sup' δ (Finset.mem_univ _))
    have hR₀_le_R₁ : R₀ ≤ R₁ := by
      have hr : 2 * R₀ ≤ (γ / (2 * (k : ℝ) * Δ)) ^ (1 / (k : ℝ)) := by
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
          Real.rpow_natCast, le_div_iff₀ (by positivity)]
        linarith [(le_div_iff₀ (by positivity)).mp (hΔ_k hk0)]
      dsimp [R₁]; linarith
    have hc₁_le : kowalskiWrightLowerConst d * (γ / Δ) ^ (1 / (d : ℝ)) ≤ R₁ := by
      have hΔ_le : Δ ≤ γ := (hΔ_k hk0).trans (div_le_self hγ.le
        (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))))
      have h2k : 1 / (2 * (d : ℝ)) ≤ (1 / (2 * (k : ℝ))) ^ (1 / (k : ℝ)) :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_left 2 hk : 2 * (k : ℝ) ≤ 2 * d)).trans <| by
          simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))
            ((div_le_one (by positivity)).mpr (by linarith)) (div_le_one_of_le₀ hk1 (by positivity))
      dsimp [R₁]; rw [kowalskiWrightLowerConst_def,
        show 1 / (4 * (d : ℝ)) = 1 / 2 * (1 / (2 * (d : ℝ))) by ring, mul_assoc,
        show (γ / (2 * (k : ℝ) * Δ)) ^ (1 / (k : ℝ)) =
          (1 / (2 * (k : ℝ))) ^ (1 / (k : ℝ)) * (γ / Δ) ^ (1 / (k : ℝ)) by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h2k (Real.rpow_le_rpow_of_exponent_le
        ((one_le_div hΔ_pos).mpr hΔ_le) (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk0)
          (Nat.cast_le.mpr hk))) (by positivity) (by positivity)) (by norm_num)
    have hdom₁ := pellet_dom_of_radius hle hk hγ hγ_coeff hR₀_le_R₁ hΔ_pos.le (by
      have hpow : ((γ / (2 * (k : ℝ) * Δ)) ^ (1 / (k : ℝ))) ^ k = γ / (2 * (k : ℝ) * Δ) := by
        rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
      rw [show (k : ℝ) * Δ * R₁ ^ k = (1 / 2 : ℝ) ^ k * (γ / 2) by
        dsimp [R₁]; rw [mul_pow, hpow]; field_simp]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))
      fun j ↦ (hδ_coeff j).trans (Finset.le_sup' δ (Finset.mem_univ j))
    exact ⟨hR₀_le_R₁, hc₁_le, Polynomial.card_roots_lt_eq_of_pellet hdeg (Nat.sub_le _ _)
      (hR₀_pos.trans_le hR₀_le_R₁) hdom₁, fun w hw0 hw1 ↦ Polynomial.eval_ne_zero_annulus_of_pellet
      hdeg (Nat.sub_le _ _) hR₀_pos hdom₀ hdom₁ hw0 hw1⟩
  refine ⟨hcard₀, hpart1, fun z hz hanti ↦ ⟨(order_from_card_roots_lt hk hcard₀ hz hanti).2,
    fun hk0 i hi ↦ (hpart1 hk0).2.1.trans
      ((order_from_card_roots_lt hk (hpart1 hk0).2.2.1 hz hanti).1 i hi)⟩⟩

/-- **Kowalski–Wright root-separation theorem.** Under $\max_{0 \le l \le d} \|a_l\| = 1$,
$\gamma \le \|a_{d-k}\|$, and $\|a_{d-j}\| \le \delta_j \le \delta_{\max}$, sorted roots satisfy
$c_1 (\gamma / \max_j \delta_j)^{1/d} \le \|z_i\|$ ($i < k$) and $\|z_i\| \le C_2$ ($k \le i$). -/
theorem kowalskiWright {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ_max > 0, ∃ c₁ > 0, ∃ C₂ > 0, ∀ (p : ℂ[X]), p.natDegree = d →
      (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
        (fun l ↦ ‖p.coeff l‖) = 1 →
      ∀ (k : ℕ), k ≤ d → γ ≤ ‖p.coeff (d - k)‖ → ∀ (δ : Fin k → ℝ), (∀ j : Fin k, 0 < δ j) →
        (∀ j : Fin k, ‖p.coeff (d - (j : ℕ))‖ ≤ δ j) → (∀ j : Fin k, δ j ≤ δ_max) →
        ∀ z : Fin d → ℂ, p.IsRootEnumeration z → Antitone (fun i ↦ ‖z i‖) →
          (∀ (hk0 : 0 < k) (i : Fin d), (i : ℕ) < k → c₁ *
            (γ / Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ δ) ^ (1 / (d : ℝ)) ≤ ‖z i‖) ∧
          (∀ i : Fin d, k ≤ (i : ℕ) → ‖z i‖ ≤ C₂) := by
  refine ⟨kowalskiWrightDeltaMax d γ, kowalskiWrightDeltaMax_pos hd hγ, kowalskiWrightLowerConst d,
    kowalskiWrightLowerConst_pos hd, kowalskiWrightUpperRadius γ, kowalskiWrightUpperRadius_pos hγ,
    fun p hp hmax k hk hγc δ hδp hδc hδs z hz hanti ↦ ?_⟩
  have hsep := (kowalskiWright_pellet_separation hd hp hmax hk hγ hγc hδp hδc hδs).2.2 z hz hanti
  exact ⟨hsep.2, fun i hi ↦ (hsep.1 i hi).le⟩

/-! ### Two-term sparse polynomial model example -/

/-- Two-term sparse model polynomial $y_2 (t^{k_1} - \alpha_1^{k_1}) (t^{k_1} - \alpha_2^{k_1})$. -/
noncomputable def modelPoly (k₁ : ℕ) (y₂ α₁ α₂ : ℂ) : ℂ[X] :=
  C y₂ * (X ^ k₁ - C (α₁ ^ k₁)) * (X ^ k₁ - C (α₂ ^ k₁))
/-- Definitional unfolding of `modelPoly`. -/
theorem modelPoly_def (k₁ : ℕ) (y₂ α₁ α₂ : ℂ) :
    modelPoly k₁ y₂ α₁ α₂ = C y₂ * (X ^ k₁ - C (α₁ ^ k₁)) * (X ^ k₁ - C (α₂ ^ k₁)) := by rfl
/-- Sparse expanded form of `modelPoly`. -/
theorem modelPoly_eq_sparse (k₁ : ℕ) (y₂ α₁ α₂ : ℂ) : modelPoly k₁ y₂ α₁ α₂ =
    C (y₂ * (α₁ * α₂) ^ k₁) - C (y₂ * (α₁ ^ k₁ + α₂ ^ k₁)) * X ^ k₁ + C y₂ * X ^ (2 * k₁) := by
  rw [modelPoly_def, two_mul, pow_add]; simp only [map_mul, map_add, map_pow]; ring

private lemma X_pow_sub_C_ne_zero {k₁ : ℕ} (hk : 1 ≤ k₁) (a : ℂ) : (X ^ k₁ - C a : ℂ[X]) ≠ 0 :=
  (Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hk)).ne_zero

/-- Nonvanishing of `modelPoly` for `1 ≤ k₁` and `y₂ ≠ 0`. -/
theorem modelPoly_ne_zero {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0) (α₁ α₂ : ℂ) :
    modelPoly k₁ y₂ α₁ α₂ ≠ 0 := by
  rw [modelPoly_def]; exact mul_ne_zero
    (mul_ne_zero (C_ne_zero.mpr hy) (X_pow_sub_C_ne_zero hk _)) (X_pow_sub_C_ne_zero hk _)

/-- Degree of `modelPoly` for `1 ≤ k₁` and `y₂ ≠ 0`. -/
theorem modelPoly_natDegree {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0) (α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).natDegree = 2 * k₁ := by
  rw [modelPoly_def, mul_assoc, natDegree_C_mul hy,
    (Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hk)).natDegree_mul
      (Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hk)),
    Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C, two_mul]

/-- Constant coefficient of `modelPoly`. -/
theorem modelPoly_coeff_zero {k₁ : ℕ} (hk : 1 ≤ k₁) (y₂ α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).coeff 0 = y₂ * (α₁ * α₂) ^ k₁ := by
  rw [modelPoly_eq_sparse]; simp only [coeff_add, coeff_sub, coeff_C_zero, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring
/-- Middle coefficient at degree `k₁` of `modelPoly`. -/
theorem modelPoly_coeff_mid {k₁ : ℕ} (hk : 1 ≤ k₁) (y₂ α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).coeff k₁ = -y₂ * (α₁ ^ k₁ + α₂ ^ k₁) := by
  rw [modelPoly_eq_sparse]; simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring
/-- Top coefficient at degree `2 * k₁` of `modelPoly`. -/
theorem modelPoly_coeff_top {k₁ : ℕ} (hk : 1 ≤ k₁) (y₂ α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).coeff (2 * k₁) = y₂ := by
  rw [modelPoly_eq_sparse]; simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

/-- Every polynomial $x + y_1 t^{k_1} + y_2 t^{2 k_1}$ ($y_2 \neq 0$, $1 \le k_1$) can be
parameterized as `modelPoly k₁ y₂ α₁ α₂`. -/
theorem exists_modelPoly_params_of_sparse {k₁ : ℕ} (hk : 1 ≤ k₁) (x y₁ y₂ : ℂ) (hy : y₂ ≠ 0) :
    ∃ α₁ α₂ : ℂ, modelPoly k₁ y₂ α₁ α₂ = C x + C y₁ * X ^ k₁ + C y₂ * X ^ (2 * k₁) := by
  have hdeg : (X ^ 2 + (C (y₁ / y₂) * X + C (x / y₂))).degree = 2 := by compute_degree!
  obtain ⟨β₁, hβ₁⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; simp)
  have hpow (β : ℂ) : ∃ α : ℂ, α ^ k₁ = β :=
    have ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ k₁ - C β)
      (by rw [Polynomial.degree_X_pow_sub_C hk]; exact_mod_cast Nat.ne_of_gt hk)
    ⟨α, by simpa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hα⟩
  obtain ⟨α₁, hα₁⟩ := hpow β₁; obtain ⟨α₂, hα₂⟩ := hpow (-(y₁ / y₂) - β₁)
  have hq : β₁ ^ 2 + (y₁ / y₂) * β₁ + (x / y₂) = 0 := by simpa [add_assoc] using hβ₁
  exact ⟨α₁, α₂, by rw [modelPoly_eq_sparse, mul_pow, hα₁, hα₂,
    show β₁ * (-(y₁ / y₂) - β₁) = x / y₂ by linear_combination -hq,
    show β₁ + (-(y₁ / y₂) - β₁) = -(y₁ / y₂) by ring, mul_div_cancel₀ x hy,
    show y₂ * -(y₁ / y₂) = -y₁ by field_simp, C_neg, neg_mul, sub_neg_eq_add]⟩

/-- Multiset factorization of the roots of `modelPoly` into the two `k₁`-th-power factors. -/
theorem modelPoly_roots_eq {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0) (α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).roots =
      (X ^ k₁ - C (α₁ ^ k₁)).roots + (X ^ k₁ - C (α₂ ^ k₁)).roots := by
  have hne := mul_ne_zero (X_pow_sub_C_ne_zero hk (α₁ ^ k₁)) (X_pow_sub_C_ne_zero hk (α₂ ^ k₁))
  rw [modelPoly_def, mul_assoc, Polynomial.roots_C_mul _ hy, Polynomial.roots_mul hne]
/-- Every complex binomial `X ^ k₁ - C (α ^ k₁)` (`1 ≤ k₁`) has `k₁` roots with multiplicity. -/
theorem card_roots_X_pow_sub_C_pow {k₁ : ℕ} (hk : 1 ≤ k₁) (α : ℂ) :
    (X ^ k₁ - C (α ^ k₁)).roots.card = k₁ := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; exact hk),
    natDegree_X_pow]
/-- Membership characterization for roots of `X ^ k₁ - C (α ^ k₁)`. -/
theorem mem_roots_X_pow_sub_C_pow_iff {k₁ : ℕ} (hk : 1 ≤ k₁) (α w : ℂ) :
    w ∈ (X ^ k₁ - C (α ^ k₁)).roots ↔ w ^ k₁ = α ^ k₁ := by
  rw [Polynomial.mem_roots (X_pow_sub_C_ne_zero hk _), IsRoot.def,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]

private lemma norm_eq_of_mem_roots_pow {k₁ : ℕ} (hk : 1 ≤ k₁) {α w : ℂ}
    (hw : w ∈ (X ^ k₁ - C (α ^ k₁)).roots) : ‖w‖ = ‖α‖ :=
  (pow_left_inj₀ (norm_nonneg w) (norm_nonneg α) (Nat.ne_of_gt hk)).mp
    (by simpa only [norm_pow] using congrArg norm ((mem_roots_X_pow_sub_C_pow_iff hk α w).mp hw))
private lemma nodup_roots_pow {k₁ : ℕ} (hk : 1 ≤ k₁) {α : ℂ} (hα : α ≠ 0) :
    (X ^ k₁ - C (α ^ k₁)).roots.Nodup := Polynomial.nodup_roots
  (Polynomial.separable_X_pow_sub_C (α ^ k₁) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))
    (pow_ne_zero k₁ hα))

private lemma norm_pow_sub_pow_le {n : ℕ} {w z : ℂ} {M : ℝ} (hw : ‖w‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖w ^ n - z ^ n‖ ≤ ‖w - z‖ * ((n : ℝ) * M ^ (n - 1)) := by
  have hM : 0 ≤ M := (norm_nonneg w).trans hw
  rw [show w ^ n - z ^ n = (w - z) * ∑ j ∈ Finset.range n, w ^ j * z ^ (n - 1 - j) by
    rw [mul_comm, geom_sum₂_mul], norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| (Finset.sum_le_sum
    (g := fun _ ↦ M ^ (n - 1)) fun j hj ↦ ?_).trans_eq (by simp)) (norm_nonneg _)
  rw [norm_mul, norm_pow, norm_pow, show M ^ (n - 1) = M ^ j * M ^ (n - 1 - j) by
    rw [← pow_add]; congr 1; have := Finset.mem_range.mp hj; omega]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw _)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)

private lemma norm_sub_ge_of_pow_eq {k₁ : ℕ} (hk : 1 ≤ k₁) {α w w' : ℂ} (hα : α ≠ 0)
    (hw : w ^ k₁ = α ^ k₁) (hw' : w' ^ k₁ = α ^ k₁) (hne : w ≠ w') :
    ‖w‖ / (k₁ : ℝ) ≤ dist w' w := by
  set ζ := w' / w
  have hw0 : w ≠ 0 :=
    fun h0 ↦ hα (eq_zero_of_pow_eq_zero (by rw [← hw, h0, zero_pow (by omega)]))
  have hζ_pow : ζ ^ k₁ = 1 := by rw [div_pow, hw', hw, div_self (pow_ne_zero k₁ hα)]
  have hζ_norm : ‖ζ‖ = 1 := (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (Nat.ne_of_gt hk)).mp
    (by simpa [norm_pow] using congrArg norm hζ_pow)
  have hsum0 : ∑ j ∈ Finset.range k₁, ζ ^ j = 0 := (mul_eq_zero.mp (by rw [geom_sum_mul, hζ_pow,
    sub_self])).resolve_right (sub_ne_zero.mpr fun h1 ↦ hne ((div_eq_one_iff_eq hw0).mp h1).symm)
  have hk_le : (k₁ : ℝ) ≤ (k₁ : ℝ) ^ 2 * ‖1 - ζ‖ :=
    (by simp [hsum0] : (k₁ : ℝ) = ‖∑ j ∈ Finset.range k₁, (1 - ζ ^ j)‖).trans_le <|
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ ‖1 - ζ‖ * (k₁ : ℝ))
        fun j hj ↦ by
          have h := norm_pow_sub_pow_le (n := j) (by simp : ‖(1 : ℂ)‖ ≤ 1) hζ_norm.le
          simp only [one_pow, mul_one] at h
          exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_range.mp hj).le)
            (norm_nonneg _))).trans_eq (by simp [sq]; ring)
  have h1_le : 1 ≤ (k₁ : ℝ) * ‖1 - ζ‖ := le_of_mul_le_mul_left
    (by linarith : (k₁ : ℝ) * 1 ≤ (k₁ : ℝ) * ((k₁ : ℝ) * ‖1 - ζ‖)) (Nat.cast_pos.mpr hk)
  rw [show dist w' w = ‖w‖ * ‖1 - ζ‖ by
    rw [dist_eq_norm, norm_sub_rev, ← norm_mul]; congr 1; dsimp [ζ]; field_simp [hw0],
    div_le_iff₀ (Nat.cast_pos.mpr hk)]
  nlinarith [norm_nonneg w]

private lemma binomial_filter_singleton {k₁ : ℕ} (hk : 1 ≤ k₁) {α w : ℂ} (hα : α ≠ 0)
    (hw : w ∈ (X ^ k₁ - C (α ^ k₁)).roots) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / (k₁ : ℝ)) :
    ((X ^ k₁ - C (α ^ k₁)).roots.filter fun z ↦ dist z w < ε * ‖w‖) = {w} := by
  have hw0 : w ≠ 0 :=
    fun h0 ↦ hα (norm_eq_zero.mp ((norm_eq_of_mem_roots_pow hk hw).symm.trans (by simp [h0])))
  refine (Multiset.Nodup.ext ((nodup_roots_pow hk hα).filter _)
    (Multiset.nodup_singleton w)).mpr fun z ↦ ?_
  simp only [Multiset.mem_filter, Multiset.mem_singleton]
  refine ⟨fun ⟨hz, hdist⟩ ↦ by_contra fun hne ↦ ?_, fun hzw ↦
    by rw [hzw]; exact ⟨hw, by simpa using mul_pos hε (norm_pos_iff.mpr hw0)⟩⟩
  have hs := norm_sub_ge_of_pow_eq hk hα ((mem_roots_X_pow_sub_C_pow_iff hk α w).mp hw)
    ((mem_roots_X_pow_sub_C_pow_iff hk α z).mp hz) (Ne.symm hne)
  rw [div_eq_mul_one_div, mul_comm] at hs
  linarith [(mul_le_mul_of_nonneg_right hε_le (norm_nonneg w)).trans hs]

private lemma filter_add_card_eq_one {k₁ : ℕ} (hk : 1 ≤ k₁) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) {w : ℂ}
    (hw : w ∈ (X ^ k₁ - C (α₁ ^ k₁)).roots + (X ^ k₁ - C (α₂ ^ k₁)).roots)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / (k₁ : ℝ))
    (hsep1 : w ∈ (X ^ k₁ - C (α₁ ^ k₁)).roots →
      ∀ z ∈ (X ^ k₁ - C (α₂ ^ k₁)).roots, ε * ‖w‖ ≤ dist z w)
    (hsep2 : w ∈ (X ^ k₁ - C (α₂ ^ k₁)).roots →
      ∀ z ∈ (X ^ k₁ - C (α₁ ^ k₁)).roots, ε * ‖w‖ ≤ dist z w) :
    (((X ^ k₁ - C (α₁ ^ k₁)).roots + (X ^ k₁ - C (α₂ ^ k₁)).roots).filter
      fun z ↦ dist z w < ε * ‖w‖).card = 1 := by
  rcases Multiset.mem_add.mp hw with hw1 | hw2 <;> rw [Multiset.filter_add]
  · rw [binomial_filter_singleton hk hα₁ hw1 hε hε_le,
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt.mpr (hsep1 hw1 z hz), add_zero,
      Multiset.card_singleton]
  · rw [binomial_filter_singleton hk hα₂ hw2 hε hε_le,
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt.mpr (hsep2 hw2 z hz), zero_add,
      Multiset.card_singleton]

private lemma card_filter_ball_le_one_rel {k₁ : ℕ} (hk : 1 ≤ k₁) {α : ℂ} (hα : α ≠ 0) (w : ℂ)
    {ε : ℝ} (_hε : 0 < ε) (hε_le : ε ≤ 1 / (2 * (k₁ : ℝ) + 1)) :
    ((X ^ k₁ - C (α ^ k₁)).roots.filter fun z ↦ dist z w < ε * ‖w‖).card ≤ 1 := by
  rw [← Multiset.toFinset_card_of_nodup ((nodup_roots_pow hk hα).filter _), Finset.card_le_one]
  intro z₁ hz₁ z₂ hz₂; rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz₁ hz₂; by_contra hne
  have hsep := norm_sub_ge_of_pow_eq hk hα ((mem_roots_X_pow_sub_C_pow_iff hk α z₁).mp hz₁.1)
    ((mem_roots_X_pow_sub_C_pow_iff hk α z₂).mp hz₂.1) hne
  have htri : dist z₂ z₁ < 2 * ε * ‖w‖ :=
    (dist_triangle z₂ w z₁).trans_lt (by rw [dist_comm w z₁]; linarith [hz₁.2, hz₂.2])
  have hz1_norm : (1 - ε) * ‖w‖ < ‖z₁‖ := by
    have := norm_sub_norm_le w z₁; rw [← dist_eq_norm, dist_comm] at this; linarith [hz₁.2]
  have h2ε_le : 2 * ε * ‖w‖ ≤ (1 - ε) * ‖w‖ / (k₁ : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k₁ : ℝ) + 1)).mp hε_le
    nlinarith [norm_nonneg w]
  linarith [div_lt_div_of_pos_right hz1_norm (Nat.cast_pos.mpr hk)]

private lemma rpow_cancel_nat {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
private lemma rpow_sq_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / (2 : ℝ)) = x := by
  simpa using rpow_cancel_nat hx (by decide : 1 ≤ 2)
private lemma rpow_half_of_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (2 * (n : ℝ))) = x ^ (1 / (2 : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx]; congr 1; field_simp
private lemma le_rpow_inv_mul {a b x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (h : a * b ^ n ≤ x) : a ^ (1 / (n : ℝ)) * b ≤ x ^ (1 / (n : ℝ)) := by
  have hr := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rwa [Real.mul_rpow ha (pow_nonneg hb _), rpow_cancel_nat hb hn] at hr
private lemma rpow_inv_mul_le {a b x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (h : x ≤ a * b ^ n) : x ^ (1 / (n : ℝ)) ≤ a ^ (1 / (n : ℝ)) * b := by
  have hr := Real.rpow_le_rpow hx h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rwa [Real.mul_rpow ha (pow_nonneg hb _), rpow_cancel_nat hb hn] at hr
private lemma coeff_mid_div_top {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0) (α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).coeff k₁ / (modelPoly k₁ y₂ α₁ α₂).coeff (2 * k₁) =
      -(α₁ ^ k₁ + α₂ ^ k₁) := by rw [modelPoly_coeff_mid hk, modelPoly_coeff_top hk]; field_simp
private lemma coeff_zero_div_top {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0) (α₁ α₂ : ℂ) :
    (modelPoly k₁ y₂ α₁ α₂).coeff 0 / (modelPoly k₁ y₂ α₁ α₂).coeff (2 * k₁) =
      (α₁ * α₂) ^ k₁ := by rw [modelPoly_coeff_zero hk, modelPoly_coeff_top hk]; field_simp

/-- Model-example regime (a): when $\alpha_2 = 0$ and $\alpha_1 \neq 0$, `modelPoly` splits into
$k_1$ zero roots and $k_1$ separated roots of modulus $\|\alpha_1\|$. -/
theorem modelPoly_regime_zero_branch {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0)
    {α₁ : ℂ} (hα₁ : α₁ ≠ 0) : let P := modelPoly k₁ y₂ α₁ 0
    P = C y₂ * (X ^ k₁ - C (α₁ ^ k₁)) * X ^ k₁ ∧
    P.roots = (X ^ k₁ - C (α₁ ^ k₁)).roots + k₁ • ({0} : Multiset ℂ) ∧
    (P.roots.filter fun z ↦ ‖z‖ < ‖α₁‖).card = k₁ ∧ -(P.coeff k₁ / P.coeff (2 * k₁)) = α₁ ^ k₁ ∧
    (∀ w ∈ P.roots, w ≠ 0 → ‖w‖ = ‖α₁‖ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / (k₁ : ℝ) →
      (P.roots.filter fun z ↦ dist z w < ε * ‖w‖).card = 1) := by
  intro P; have hk0 : k₁ ≠ 0 := by omega
  have hroots : P.roots = (X ^ k₁ - C (α₁ ^ k₁)).roots + k₁ • ({0} : Multiset ℂ) := by
    rw [modelPoly_roots_eq hk hy, zero_pow hk0, map_zero, sub_zero, Polynomial.roots_X_pow]
  refine ⟨by simp [P, modelPoly_def, zero_pow hk0], hroots, by
      rw [hroots, Multiset.filter_add, Multiset.card_add, Multiset.card_eq_zero.mpr
        (Multiset.filter_eq_nil.mpr fun z hz hlt ↦ by linarith [norm_eq_of_mem_roots_pow hk hz]),
        zero_add]; simp [Multiset.filter_nsmul, Multiset.filter_singleton, norm_pos_iff.mpr hα₁],
    by rw [coeff_mid_div_top hk hy, zero_pow hk0, add_zero, neg_neg], fun w hw hw0 ↦ ?_⟩
  rw [hroots, Multiset.mem_add] at hw
  have hw_fac := hw.resolve_right fun h ↦ by have := Multiset.mem_of_mem_nsmul h; simp_all
  refine ⟨norm_eq_of_mem_roots_pow hk hw_fac, fun {ε} hε hε_le ↦ ?_⟩
  rw [hroots, Multiset.filter_add, binomial_filter_singleton hk hα₁ hw_fac hε hε_le,
    Multiset.filter_eq_nil.mpr fun z hz ↦ by
      rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hz).2, dist_zero_left, not_lt]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (hε_le.trans (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (by positivity))),
    add_zero, Multiset.card_singleton]

/-- Model-example regime (b): under cancellation
$\|\alpha_1^{k_1} + \alpha_2^{k_1}\| \le c \|\alpha_1\|^{k_1}$ ($0 \le c < 1$,
$\|\alpha_2\| \le \|\alpha_1\|$), all $2 k_1$ roots form a single tier and
$B(w, \varepsilon \|w\|)$ ($\varepsilon \le 1 / k_1$) contains only $w$. -/
theorem modelPoly_regime_cancellation {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hle : ‖α₂‖ ≤ ‖α₁‖) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcancel : ‖α₁ ^ k₁ + α₂ ^ k₁‖ ≤ c * ‖α₁‖ ^ k₁) : let P := modelPoly k₁ y₂ α₁ α₂
    (∀ w ∈ P.roots, (1 - c) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ≤ ‖w‖ ∧ ‖w‖ ≤ ‖α₁‖) ∧
    (∀ w ∈ P.roots, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / (k₁ : ℝ) →
      (P.roots.filter fun z ↦ dist z w < ε * ‖w‖).card = 1) ∧
    ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ≤ c ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ∧
    (1 - c) ^ (1 / (2 * (k₁ : ℝ))) * ‖α₁‖ ≤
      ‖P.coeff 0 / P.coeff (2 * k₁)‖ ^ (1 / (2 * (k₁ : ℝ))) := by
  intro P; have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hα₁_pos : 0 < ‖α₁‖ := norm_pos_iff.mpr hα₁
  have hα₂_norm : (1 - c) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ≤ ‖α₂‖ := by
    have hr := le_rpow_inv_mul h1c.le (norm_nonneg α₁) hk (show (1 - c) * ‖α₁‖ ^ k₁ ≤ ‖α₂‖ ^ k₁ by
      have h := norm_sub_le (α₁ ^ k₁ + α₂ ^ k₁) (α₂ ^ k₁)
      rw [add_sub_cancel_right, norm_pow, norm_pow] at h; linarith)
    rwa [rpow_cancel_nat (norm_nonneg α₂) hk] at hr
  have hα₂ : α₂ ≠ 0 := fun h0 ↦ by
    have := mul_pos (Real.rpow_pos_of_pos h1c (1 / (k₁ : ℝ))) hα₁_pos
    rw [h0, norm_zero] at hα₂_norm; linarith
  have hcross {u v : ℂ} (hu : u ∈ (X ^ k₁ - C (α₁ ^ k₁)).roots)
      (hv : v ∈ (X ^ k₁ - C (α₂ ^ k₁)).roots) : ‖α₁‖ / (k₁ : ℝ) ≤ dist v u := by
    have h1 : ‖α₁‖ ^ k₁ ≤ ‖u ^ k₁ - v ^ k₁‖ := by
      rw [(mem_roots_X_pow_sub_C_pow_iff hk α₁ u).mp hu,
        (mem_roots_X_pow_sub_C_pow_iff hk α₂ v).mp hv]
      have h := norm_add_le (α₁ ^ k₁ - α₂ ^ k₁) (α₁ ^ k₁ + α₂ ^ k₁)
      rw [show (α₁ ^ k₁ - α₂ ^ k₁) + (α₁ ^ k₁ + α₂ ^ k₁) = 2 * α₁ ^ k₁ by ring,
        norm_mul, Complex.norm_ofNat, norm_pow] at h; nlinarith [pow_nonneg hα₁_pos.le k₁]
    have hmul := h1.trans (norm_pow_sub_pow_le (norm_eq_of_mem_roots_pow hk hu).le
      ((norm_eq_of_mem_roots_pow hk hv).le.trans hle))
    rw [show ‖α₁‖ ^ k₁ = ‖α₁‖ * ‖α₁‖ ^ (k₁ - 1) by rw [← pow_succ']; congr 1; omega] at hmul
    rw [dist_eq_norm, norm_sub_rev, div_le_iff₀ (Nat.cast_pos.mpr hk)]
    exact le_of_mul_le_mul_right (by linarith :
      ‖α₁‖ * ‖α₁‖ ^ (k₁ - 1) ≤ (‖u - v‖ * k₁) * ‖α₁‖ ^ (k₁ - 1)) (pow_pos hα₁_pos (k₁ - 1))
  refine ⟨fun w hw ↦ ?_, fun w hw {ε} hε hε_le ↦ ?_, ?_, ?_⟩
  · rw [modelPoly_roots_eq hk hy, Multiset.mem_add] at hw
    rcases hw with hw | hw <;> rw [norm_eq_of_mem_roots_pow hk hw]
    exacts [⟨mul_le_of_le_one_left hα₁_pos.le
      (Real.rpow_le_one h1c.le (by linarith) (by positivity)), le_rfl⟩, ⟨hα₂_norm, hle⟩]
  · rw [modelPoly_roots_eq hk hy] at hw ⊢
    refine filter_add_card_eq_one hk hα₁ hα₂ hw hε hε_le (fun hw1 z hz ↦ ?_) (fun hw2 z hz ↦ ?_)
    · have hs := hcross hw1 hz
      rw [div_eq_mul_one_div, mul_comm, ← norm_eq_of_mem_roots_pow hk hw1] at hs
      exact (mul_le_mul_of_nonneg_right hε_le (norm_nonneg w)).trans hs
    · have hs := hcross hz hw2; rw [div_eq_mul_one_div, mul_comm, dist_comm] at hs
      exact (mul_le_mul hε_le ((norm_eq_of_mem_roots_pow hk hw2).trans_le hle)
        (norm_nonneg w) (by positivity)).trans hs
  · rw [coeff_mid_div_top hk hy, norm_neg]
    exact rpow_inv_mul_le hc0 hα₁_pos.le hk (norm_nonneg _) hcancel
  · rw [coeff_zero_div_top hk hy, norm_pow, norm_mul, rpow_half_of_pow (by positivity) hk]
    have hr := le_rpow_inv_mul (Real.rpow_nonneg h1c.le _) hα₁_pos.le (by decide : 1 ≤ 2)
      (by nlinarith : (1 - c) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ^ 2 ≤ ‖α₁‖ * ‖α₂‖)
    rwa [← Real.rpow_mul h1c.le, show (1 / (k₁ : ℝ)) * (1 / ((2 : ℕ) : ℝ)) =
      1 / (2 * (k₁ : ℝ)) by push_cast; field_simp] at hr

/-- Model-example regime (c): when $\|\alpha_1\|$ and $\|\alpha_2\|$ are comparable and
$\|\alpha_1^{k_1} + \alpha_2^{k_1}\|$ has no cancellation, all roots lie in one tier and any ball
$B(w, \varepsilon \|w\|)$ ($\varepsilon \le 1 / (2 k_1 + 1)$) contains at most $2$ roots. -/
theorem modelPoly_regime_comparable {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) {m : ℝ} (hm0 : 0 < m) (hm_le : m * ‖α₁‖ ≤ ‖α₂‖)
    (hle : ‖α₂‖ ≤ ‖α₁‖) {c : ℝ} (hc0 : 0 < c)
    (hc_lower : c * ‖α₁‖ ^ k₁ ≤ ‖α₁ ^ k₁ + α₂ ^ k₁‖) : let P := modelPoly k₁ y₂ α₁ α₂
    (∀ w ∈ P.roots, m * ‖α₁‖ ≤ ‖w‖ ∧ ‖w‖ ≤ ‖α₁‖) ∧
    (∀ w : ℂ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / (2 * (k₁ : ℝ) + 1) →
      (P.roots.filter fun z ↦ dist z w < ε * ‖w‖).card ≤ 2) ∧
    (m ^ (1 / (2 : ℝ)) * ‖α₁‖ ≤ ‖P.coeff 0 / P.coeff (2 * k₁)‖ ^ (1 / (2 * (k₁ : ℝ))) ∧
      ‖P.coeff 0 / P.coeff (2 * k₁)‖ ^ (1 / (2 * (k₁ : ℝ))) ≤ ‖α₁‖) ∧
    (c ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ≤ ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ∧
      ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ≤ 2 ^ (1 / (k₁ : ℝ)) * ‖α₁‖) := by
  intro P; have hα₁_pos : 0 < ‖α₁‖ := norm_pos_iff.mpr hα₁
  have hα₂ : α₂ ≠ 0 :=
    fun h0 ↦ by have := mul_pos hm0 hα₁_pos; rw [h0, norm_zero] at hm_le; linarith
  refine ⟨fun w hw ↦ ?_, fun w {ε} hε hε_le ↦ ?_, ?_, ?_⟩
  · rw [modelPoly_roots_eq hk hy, Multiset.mem_add] at hw
    rcases hw with hw | hw <;> rw [norm_eq_of_mem_roots_pow hk hw]
    exacts [⟨hm_le.trans hle, le_rfl⟩, ⟨hm_le, hle⟩]
  · rw [modelPoly_roots_eq hk hy, Multiset.filter_add, Multiset.card_add]
    exact add_le_add (card_filter_ball_le_one_rel hk hα₁ w hε hε_le)
      (card_filter_ball_le_one_rel hk hα₂ w hε hε_le)
  · rw [coeff_zero_div_top hk hy, norm_pow, norm_mul, rpow_half_of_pow (by positivity) hk]
    have hr_lo := le_rpow_inv_mul hm0.le hα₁_pos.le (by decide : 1 ≤ 2)
      (show m * ‖α₁‖ ^ 2 ≤ ‖α₁‖ * ‖α₂‖ by nlinarith)
    have hr_hi := Real.rpow_le_rpow (by positivity) (show ‖α₁‖ * ‖α₂‖ ≤ ‖α₁‖ ^ 2 by nlinarith)
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ))
    rw [rpow_sq_half hα₁_pos.le] at hr_hi; exact ⟨by simpa using hr_lo, hr_hi⟩
  · rw [coeff_mid_div_top hk hy, norm_neg]
    have hhi : ‖α₁ ^ k₁ + α₂ ^ k₁‖ ≤ 2 * ‖α₁‖ ^ k₁ := (norm_add_le _ _).trans <| by
      rw [norm_pow, norm_pow]; linarith [pow_le_pow_left₀ (norm_nonneg α₂) hle k₁]
    exact ⟨le_rpow_inv_mul hc0.le hα₁_pos.le hk hc_lower,
      rpow_inv_mul_le zero_le_two hα₁_pos.le hk (norm_nonneg _) hhi⟩

/-- Sharpness of the `2`-clustering bound: when $\alpha_1 = \alpha_2 \neq 0$, every ball
$B(w, \varepsilon \|w\|)$ ($0 < \varepsilon \le 1 / k_1$) around a root $w$ contains $2$ roots. -/
theorem modelPoly_regime_comparable_double_root {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0)
    {α₁ : ℂ} (hα₁ : α₁ ≠ 0) {w : ℂ} (hw : w ∈ (modelPoly k₁ y₂ α₁ α₁).roots)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / (k₁ : ℝ)) :
    ((modelPoly k₁ y₂ α₁ α₁).roots.filter fun z ↦ dist z w < ε * ‖w‖).card = 2 := by
  have hroots := modelPoly_roots_eq hk hy α₁ α₁
  have hw_fac : w ∈ (X ^ k₁ - C (α₁ ^ k₁)).roots := by
    rw [hroots, Multiset.mem_add] at hw; exact hw.elim id id
  rw [hroots, Multiset.filter_add, Multiset.card_add,
    binomial_filter_singleton hk hα₁ hw_fac hε hε_le, Multiset.card_singleton]

/-- Model-example regime (d): when $0 < \|\alpha_2\| \le \theta \|\alpha_1\|$ ($\theta \le 1 / 3$),
the roots separate into two $1$-clustered tiers of size $k_1$ at moduli $\|\alpha_1\|$ and
$\|\alpha_2\|$, and $\|x / y_1\|^{1/k_1} \le (9/4) \theta \|y_1 / y_2\|^{1/k_1}$. -/
theorem modelPoly_regime_separated {k₁ : ℕ} (hk : 1 ≤ k₁) {y₂ : ℂ} (hy : y₂ ≠ 0)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 3)
    (hsep : ‖α₂‖ ≤ θ * ‖α₁‖) :
    let P := modelPoly k₁ y₂ α₁ α₂
    let T₁ := (X ^ k₁ - C (α₁ ^ k₁)).roots; let T₂ := (X ^ k₁ - C (α₂ ^ k₁)).roots
    P.roots = T₁ + T₂ ∧ T₁.card = k₁ ∧ T₂.card = k₁ ∧
    (∀ w ∈ T₁, ‖w‖ = ‖α₁‖) ∧ (∀ w ∈ T₂, ‖w‖ = ‖α₂‖) ∧
    (∀ w₁ ∈ T₁, ∀ w₂ ∈ T₂, ‖w₂‖ ≤ θ * ‖w₁‖) ∧
    (∀ w ∈ P.roots, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / (2 * (k₁ : ℝ)) →
      (P.roots.filter fun z ↦ dist z w < ε * ‖w‖).card = 1) ∧
    ‖P.coeff 0 / P.coeff (2 * k₁)‖ ^ (1 / (2 * (k₁ : ℝ))) <
      ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ∧
    (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ≤ ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ∧
    ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) ≤ (1 + θ ^ k₁) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ∧
    ‖α₂‖ / (1 + θ ^ k₁) ^ (1 / (k₁ : ℝ)) ≤ ‖P.coeff 0 / P.coeff k₁‖ ^ (1 / (k₁ : ℝ)) ∧
    ‖P.coeff 0 / P.coeff k₁‖ ^ (1 / (k₁ : ℝ)) ≤ ‖α₂‖ / (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) ∧
    ‖P.coeff 0 / P.coeff k₁‖ ^ (1 / (k₁ : ℝ)) ≤
      (9 / 4 : ℝ) * θ * ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) := by
  intro P T₁ T₂
  have hα₁_pos : 0 < ‖α₁‖ := norm_pos_iff.mpr hα₁
  have hα₂_pos : 0 < ‖α₂‖ := norm_pos_iff.mpr hα₂
  have hθ_pow_le : θ ^ k₁ ≤ θ := by simpa using pow_le_pow_of_le_one hθ0.le (by linarith) hk
  have h1θ_pos : 0 < 1 - θ ^ k₁ := by linarith
  have hpow_le : ‖α₂‖ ^ k₁ ≤ θ ^ k₁ * ‖α₁‖ ^ k₁ :=
    (pow_le_pow_left₀ hα₂_pos.le hsep k₁).trans_eq (mul_pow _ _ _)
  have hsum_lo : (1 - θ ^ k₁) * ‖α₁‖ ^ k₁ ≤ ‖α₁ ^ k₁ + α₂ ^ k₁‖ := by
    have h := norm_sub_le (α₁ ^ k₁ + α₂ ^ k₁) (α₂ ^ k₁)
    rw [add_sub_cancel_right, norm_pow, norm_pow] at h; linarith
  have hsum_hi : ‖α₁ ^ k₁ + α₂ ^ k₁‖ ≤ (1 + θ ^ k₁) * ‖α₁‖ ^ k₁ :=
    (norm_add_le _ _).trans (by rw [norm_pow, norm_pow]; linarith)
  have hsum_ne : α₁ ^ k₁ + α₂ ^ k₁ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hsum_lo; linarith [mul_pos h1θ_pos (pow_pos hα₁_pos k₁)]
  have hT₁_norm : ∀ w ∈ T₁, ‖w‖ = ‖α₁‖ := fun _ hw ↦ norm_eq_of_mem_roots_pow hk hw
  have hT₂_norm : ∀ w ∈ T₂, ‖w‖ = ‖α₂‖ := fun _ hw ↦ norm_eq_of_mem_roots_pow hk hw
  have hmid_lo : (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) * ‖α₁‖ ≤
      ‖P.coeff k₁ / P.coeff (2 * k₁)‖ ^ (1 / (k₁ : ℝ)) := by
    rw [coeff_mid_div_top hk hy, norm_neg]; exact le_rpow_inv_mul h1θ_pos.le hα₁_pos.le hk hsum_lo
  have h0_k1 : ‖P.coeff 0 / P.coeff k₁‖ = ‖α₁‖ ^ k₁ * ‖α₂‖ ^ k₁ / ‖α₁ ^ k₁ + α₂ ^ k₁‖ := by
    rw [modelPoly_coeff_zero hk, modelPoly_coeff_mid hk, mul_pow,
      show y₂ * (α₁ ^ k₁ * α₂ ^ k₁) / (-y₂ * (α₁ ^ k₁ + α₂ ^ k₁)) =
        -(α₁ ^ k₁ * α₂ ^ k₁ / (α₁ ^ k₁ + α₂ ^ k₁)) by field_simp [hy, hsum_ne],
      norm_neg, norm_div, norm_mul, norm_pow, norm_pow]
  have hrpow_div {c : ℝ} (hc : 0 < c) :
      (‖α₂‖ ^ k₁ / c) ^ (1 / (k₁ : ℝ)) = ‖α₂‖ / c ^ (1 / (k₁ : ℝ)) := by
    rw [Real.div_rpow (pow_nonneg hα₂_pos.le _) hc.le, rpow_cancel_nat hα₂_pos.le hk]
  have h0k₁_hi : ‖P.coeff 0 / P.coeff k₁‖ ^ (1 / (k₁ : ℝ)) ≤
      ‖α₂‖ / (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) := by
    rw [← hrpow_div h1θ_pos]; refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
    rw [h0_k1, div_le_div_iff₀ (norm_pos_iff.mpr hsum_ne) h1θ_pos]
    exact (by ring : ‖α₁‖ ^ k₁ * ‖α₂‖ ^ k₁ * (1 - θ ^ k₁) =
      ‖α₂‖ ^ k₁ * ((1 - θ ^ k₁) * ‖α₁‖ ^ k₁)) ▸ mul_le_mul_of_nonneg_left hsum_lo (by positivity)
  have h23_le : (2 / 3 : ℝ) ≤ (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge h1θ_pos (by linarith [pow_nonneg hθ0.le k₁])
      (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (by positivity))
    rw [Real.rpow_one] at hpow; linarith
  refine ⟨modelPoly_roots_eq hk hy α₁ α₂, card_roots_X_pow_sub_C_pow hk α₁,
    card_roots_X_pow_sub_C_pow hk α₂, hT₁_norm, hT₂_norm,
    fun w₁ hw₁ w₂ hw₂ ↦ by rw [hT₁_norm w₁ hw₁, hT₂_norm w₂ hw₂]; exact hsep,
    fun w hw {ε} hε hε_le ↦ ?_, ?_, hmid_lo, ?_, ?_, h0k₁_hi, ?_⟩
  · have hε_half : ε ≤ 1 / 2 := hε_le.trans (one_div_le_one_div_of_le (by positivity)
      (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k₁)] : (2 : ℝ) ≤ 2 * k₁))
    have hε_k : ε ≤ 1 / (k₁ : ℝ) :=
      hε_le.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk) (by linarith))
    rw [modelPoly_roots_eq hk hy] at hw ⊢
    refine filter_add_card_eq_one hk hα₁ hα₂ hw hε hε_k (fun hw1 z hz ↦ ?_) (fun hw2 z hz ↦ ?_)
    · have := norm_sub_norm_le w z
      rw [← dist_eq_norm, dist_comm, hT₁_norm w hw1, hT₂_norm z hz] at this
      rw [hT₁_norm w hw1]; nlinarith [hsep, hθ1, hα₁_pos, hε_half]
    · have := norm_sub_norm_le z w
      rw [← dist_eq_norm, hT₂_norm w hw2, hT₁_norm z hz] at this
      rw [hT₂_norm w hw2]; nlinarith [hsep, hθ1, hα₁_pos, hε_half]
  · rw [coeff_zero_div_top hk hy, norm_pow, norm_mul, rpow_half_of_pow (by positivity) hk]
    have hr := Real.rpow_le_rpow (by positivity) (by nlinarith : ‖α₁‖ * ‖α₂‖ ≤ θ * ‖α₁‖ ^ 2)
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ))
    rw [Real.mul_rpow hθ0.le (sq_nonneg _), rpow_sq_half hα₁_pos.le] at hr
    have hθ_half : θ ^ (1 / (2 : ℝ)) < 2 / 3 :=
      (Real.rpow_lt_rpow hθ0.le (by linarith : θ < (2 / 3 : ℝ) ^ 2)
        (by positivity : (0 : ℝ) < 1 / (2 : ℝ))).trans_eq (rpow_sq_half (by norm_num))
    exact hr.trans_lt ((mul_lt_mul_of_pos_right (hθ_half.trans_le h23_le) hα₁_pos).trans_le hmid_lo)
  · rw [coeff_mid_div_top hk hy, norm_neg]
    exact rpow_inv_mul_le (by positivity) hα₁_pos.le hk (norm_nonneg _) hsum_hi
  · rw [← hrpow_div (by positivity)]; refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [h0_k1, le_div_iff₀ (norm_pos_iff.mpr hsum_ne), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum_hi (pow_nonneg hα₂_pos.le _)).trans_eq (by ring)
  · have hr_pos := Real.rpow_pos_of_pos h1θ_pos (1 / (k₁ : ℝ))
    have h1 : ‖α₂‖ / (1 - θ ^ k₁) ^ (1 / (k₁ : ℝ)) ≤ (3 / 2 : ℝ) * (θ * ‖α₁‖) := by
      rw [div_le_iff₀ hr_pos]; nlinarith [mul_pos hθ0 hα₁_pos]
    exact h0k₁_hi.trans (h1.trans (by nlinarith [mul_pos hθ0 hα₁_pos, h23_le, hmid_lo]))

/-- Non-vacuity witness for `kowalskiWright_pellet_separation`: $(1 / 200) X^2 + X + 1$
with $k = 1$ and $\gamma = 1$ satisfies all hypotheses and has $1$ root inside $R_0 = 3$. -/
theorem kowalskiWright_nonvacuity_quadratic :
    let p : ℂ[X] := C (1 / 200 : ℂ) * X ^ 2 + X + 1
    p.natDegree = 2 ∧ (Finset.range 3).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 2)⟩
      (fun l ↦ ‖p.coeff l‖) = 1 ∧ 1 ≤ ‖p.coeff (2 - 1)‖ ∧
    (∀ j : Fin 1, ‖p.coeff (2 - (j : ℕ))‖ ≤ kowalskiWrightDeltaMax 2 1) ∧
    (p.roots.filter fun w ↦ ‖w‖ < kowalskiWrightUpperRadius 1).card = 1 := by
  intro p
  have hc (l : ℕ) : p.coeff l =
      (if l = 2 then 1 / 200 else 0) + (if 1 = l then 1 else 0) + (if l = 0 then 1 else 0) := by
    simp [p, coeff_X, coeff_one]
  have hp2 : p.coeff 2 = (1 / 200 : ℂ) := by simp [hc]
  have hn0 : ‖p.coeff 0‖ = 1 := by simp [hc]
  have hnd : p.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun l hl ↦ by
      simp [hc, show l ≠ 0 by omega, show (1 : ℕ) ≠ l by omega, show l ≠ 2 by omega])
    (by rw [hp2]; norm_num)
  have hmax : (Finset.range 3).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 2)⟩
      (fun l ↦ ‖p.coeff l‖) = 1 := le_antisymm (Finset.sup'_le _ _ fun l hl ↦ by
    have := Finset.mem_range.mp hl; interval_cases l <;> simp [hc]; norm_num)
    (hn0 ▸ Finset.le_sup' (fun l ↦ ‖p.coeff l‖) (Finset.mem_range.mpr (by decide)))
  have hδ : ∀ j : Fin 1, ‖p.coeff (2 - (j : ℕ))‖ ≤ kowalskiWrightDeltaMax 2 1 := fun j ↦ by
    fin_cases j; rw [kowalskiWrightDeltaMax_def, kowalskiWrightUpperRadius_def]; norm_num [hp2]
  exact ⟨hnd, hmax, by simp [hc], hδ, (kowalskiWright_pellet_separation (d := 2) (by decide) hnd
    hmax (k := 1) (by decide) one_pos (by simp [hc])
    (fun _ ↦ kowalskiWrightDeltaMax_pos (by decide) one_pos) hδ (fun _ ↦ le_rfl)).1⟩

end Papers.arxiv_2204_05046
