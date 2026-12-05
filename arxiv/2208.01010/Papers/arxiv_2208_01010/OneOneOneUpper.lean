module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.LinearOneOneOne

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity-`(1, 1, 1)` Upper Bound (Remark 3: `2^{O(n^r)}`)

This module formalizes Remark 3 (`main.tex:907`) of Jin and Tomon, *Ramsey numbers of
semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms inside
`namespace Papers.arxiv_2208_01010`:

- `thm_semiLinear_one_one_one_upper`: for every integer `r ≥ 1`, there exists `c = c(r) > 0`
  such that `semiAlgRamsey r 1 1 1 n n ≤ 2 ^ (c * n ^ r)` for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

section Remark3

private lemma exists_hom_of_one_one_one_threshold {r : ℕ} (hr : 1 ≤ r)
    {c₀ : ℝ} {N₀ M₁ n : ℕ} (hc₀ : 0 < c₀) (hN₀ : 2 ≤ N₀) (hn : 2 ≤ n)
    (hM₁_N₀ : N₀ ≤ M₁)
    (hM₁_poly : n + r * n ^ r ≤ M₁)
    (hM₁_exp : Real.exp (((n : ℝ) / c₀) ^ r) ≤ (M₁ : ℝ))
    (hne_hom : ∀ {N₁ : ℕ}, N₀ ≤ N₁ → ∀ (P : Fin N₁ → Fin 1 → ℝ)
      (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ), (f 0).totalDegree ≤ 1 →
      ∀ (Φ : (Fin 1 → SignType) → Bool),
        Function.Injective (fun u ↦ P u 0) →
        Φ (fun _ ↦ 1) ≠ Φ (fun _ ↦ -1) →
        (∃ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) ≠ 0) →
        ∃ C : Finset (Fin N₁),
          c₀ * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ (C.card : ℝ) ∧
          ((semiAlgHypergraph P f Φ).IsClique C ∨
            (semiAlgHypergraph P f Φ).IsStrongIndep C)) :
    IsSemiAlgRamsey r 1 1 1 n n (n * M₁) := by
  rw [isSemiAlgRamsey_iff]
  intro H ⟨σ, P, f, Φ, hdeg, hEq⟩
  have hnM₁_ge_n : n ≤ n * M₁ := Nat.le_mul_of_pos_right n (by omega)
  have hcard_fin : Fintype.card (Fin (n * M₁)) = n * M₁ := Fintype.card_fin _
  suffices hhom : ∃ C : Finset (Fin (Fintype.card (Fin (n * M₁)))), n ≤ C.card ∧
      ((semiAlgHypergraph P f Φ).IsClique C ∨ (semiAlgHypergraph P f Φ).IsStrongIndep C) by
    obtain ⟨C, hC_card, hcl | hind⟩ := hhom
    · left
      rw [← cliqueNum_mapEquiv σ H, hEq]
      exact hC_card.trans hcl.card_le_cliqueNum
    · right
      rw [← indepNum_mapEquiv σ H, hEq]
      exact hC_card.trans hind.card_le_indepNum
  have hf0 : (f 0).totalDegree ≤ 1 := hdeg 0
  let b : ℝ := (f 0).coeff 0
  let a : Fin r → ℝ := fun i ↦ (f 0).coeff (Finsupp.single (i, 0) 1)
  rcases fiber_or_injective_extraction n hn (fun u ↦ P u 0) with
    ⟨C, hC_card, y, hy⟩ | ⟨N₁, e₁, hN_le, hx_inj⟩
  · let s₀ : Fin 1 → SignType := fun _ ↦ SignType.sign (b + ∑ i : Fin r, a i * y)
    refine ⟨C, hC_card, isHom_of_signVec_const s₀ fun e he heC ↦ funext fun j ↦ ?_⟩
    rw [semiAlgSignVec_apply, Fin.eq_zero j, semiAlgEval_fin1_deg1 P hf0]
    have hsum : ∑ i : Fin r, a i * P (e.orderEmbOfFin he i) 0 = ∑ i : Fin r, a i * y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hy _ (heC (orderEmbOfFin_mem e he i))]
    rw [hsum]
  · rw [hcard_fin] at hN_le
    have hM₁_le_N₁ : M₁ ≤ N₁ := by
      have hmul : n * M₁ ≤ n * N₁ := hN_le.trans (Nat.mul_le_mul_right N₁ (by omega : n - 1 ≤ n))
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    by_cases hsupp : ∃ i : Fin r, a i ≠ 0
    · by_cases hΦ_eq : Φ (fun _ ↦ 1) = Φ (fun _ ↦ -1)
      · by_cases hΦ0 : Φ (fun _ ↦ 0) = Φ (fun _ ↦ 1)
        · refine ⟨univ, by simpa [hcard_fin] using hnM₁_ge_n,
            isHom_of_phi_const (Φ (fun _ ↦ 1)) fun e he _ ↦ ?_⟩
          have hs_const : ∀ s : Fin 1 → SignType, Φ s = Φ (fun _ ↦ 1) := by
            intro s
            have hseq : s = fun _ ↦ s 0 := funext fun j ↦ by rw [Fin.eq_zero j]
            rw [hseq]
            cases hs0 : s 0 with
            | zero => exact hΦ0
            | pos => rfl
            | neg => exact hΦ_eq.symm
          exact hs_const _
        · let supp : Finset (Fin r) := univ.filter fun i ↦ a i ≠ 0
          let r' : ℕ := #supp
          have hr'1 : 1 ≤ r' := by
            obtain ⟨i₀, hi₀⟩ := hsupp
            exact Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
          have hr'r : r' ≤ r := (card_filter_le _ _).trans_eq (card_fin r)
          let π : Fin r' ↪o Fin r := supp.orderEmbOfFin rfl
          let a' : Fin r' → ℝ := fun j ↦ a (π j)
          have ha' : ∀ j : Fin r', a' j ≠ 0 := fun j ↦
            (mem_filter.mp (orderEmbOfFin_mem supp rfl j)).2
          have hN₁_free : n + r' * n ^ r' ≤ N₁ := by
            have h1 : n + r' * n ^ r' ≤ n + r * n ^ r := by
              have hp1 : n ^ r' ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr'r
              have hmul : r' * n ^ r' ≤ r * n ^ r := Nat.mul_le_mul hr'r hp1
              omega
            exact h1.trans (hM₁_poly.trans hM₁_le_N₁)
          obtain ⟨C₁, hC₁_card, hC₁_free⟩ := exists_zeroFree_subset_of_linear_injective
            hr'1 hx_inj ha' b (by omega) hN₁_free
          have hC₁_hom : (semiAlgHypergraph (P ∘ e₁) f Φ).IsClique C₁ ∨
              (semiAlgHypergraph (P ∘ e₁) f Φ).IsStrongIndep C₁ := by
            refine isHom_of_phi_const (Φ (fun _ ↦ 1)) fun e he heC₁ ↦ ?_
            let w : Fin r ↪o Fin N₁ := e.orderEmbOfFin he
            have hnz : semiAlgEval (P ∘ e₁) (f 0) w ≠ 0 := by
              rw [semiAlgEval_fin1_deg1 (P ∘ e₁) hf0 w]
              have hsupp_sum : ∑ i : Fin r, a i * P (e₁ (w i)) 0 =
                  ∑ i ∈ supp, a i * P (e₁ (w i)) 0 := by
                rw [← Finset.sum_filter_add_sum_filter_not univ (fun i ↦ a i ≠ 0)]
                have hzero : ∑ i ∈ univ.filter (fun i ↦ ¬ a i ≠ 0),
                    a i * P (e₁ (w i)) 0 = 0 := by
                  refine Finset.sum_eq_zero fun i hi ↦ ?_
                  have hai : a i = 0 := not_not.mp (mem_filter.mp hi).2
                  simp [hai]
                rw [hzero, add_zero]
              have hpi_sum : ∑ i ∈ supp, a i * P (e₁ (w i)) 0 =
                  ∑ j : Fin r', a' j * P (e₁ (w (π j))) 0 := by
                have himg : univ.image π = supp := by
                  ext i
                  simp only [mem_image, mem_univ, true_and]
                  constructor
                  · rintro ⟨j, rfl⟩; exact orderEmbOfFin_mem supp rfl j
                  · intro hi
                    have hmem : i ∈ Set.range (supp.orderEmbOfFin rfl) := by
                      rw [Finset.range_orderEmbOfFin]; exact hi
                    rcases hmem with ⟨j, rfl⟩; exact ⟨j, rfl⟩
                rw [← himg, Finset.sum_image (fun x _ y _ hxy ↦ π.injective hxy)]
              change b + ∑ i : Fin r, a i * P (e₁ (w i)) 0 ≠ 0
              rw [hsupp_sum, hpi_sum]
              exact hC₁_free (w ∘ π) (w.strictMono.comp π.strictMono)
                fun j ↦ heC₁ (orderEmbOfFin_mem e he (π j))
            have heq_vec : semiAlgSignVec (P ∘ e₁) f w =
                fun _ ↦ SignType.sign (semiAlgEval (P ∘ e₁) (f 0) w) := by
              ext j; rw [semiAlgSignVec_apply, Fin.eq_zero j]
            rw [heq_vec]
            rcases lt_or_gt_of_ne hnz with hlt | hgt
            · rw [_root_.sign_neg hlt, hΦ_eq]
            · rw [_root_.sign_pos hgt]
          refine ⟨C₁.image ⇑e₁, by rw [card_image_of_injective _ e₁.injective, hC₁_card],
            isHom_of_image_strictMono rfl hC₁_hom⟩
      · obtain ⟨C₁, hC₁_card, hC₁_hom⟩ :=
          hne_hom (hM₁_N₀.trans hM₁_le_N₁) (P ∘ e₁) f hf0 Φ hx_inj hΦ_eq hsupp
        have hn_le_C₁ : n ≤ C₁.card := by
          have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
          have hlog_ge : ((n : ℝ) / c₀) ^ r ≤ Real.log (M₁ : ℝ) := by
            calc ((n : ℝ) / c₀) ^ r = Real.log (Real.exp (((n : ℝ) / c₀) ^ r)) :=
                  (Real.log_exp _).symm
              _ ≤ Real.log (M₁ : ℝ) := Real.log_le_log (Real.exp_pos _) hM₁_exp
          have hrpow_ge : (n : ℝ) / c₀ ≤ (Real.log (M₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
            have hpos : (0 : ℝ) ≤ (n : ℝ) / c₀ := by positivity
            calc (n : ℝ) / c₀ = (((n : ℝ) / c₀) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
                  rw [one_div]; exact (Real.pow_rpow_inv_natCast hpos (by omega)).symm
              _ ≤ (Real.log (M₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hlog_ge (by positivity)
          have hlog_M₁_N₁ : Real.log (M₁ : ℝ) ≤ Real.log (N₁ : ℝ) :=
            Real.log_le_log hM₁_pos (by exact_mod_cast hM₁_le_N₁)
          have hrpow_N₁ : (Real.log (M₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
              (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₁)))
              hlog_M₁_N₁ (by positivity)
          have hmul : (n : ℝ) ≤ c₀ * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
            have h := mul_le_mul_of_nonneg_left (hrpow_ge.trans hrpow_N₁) hc₀.le
            have heq : c₀ * ((n : ℝ) / c₀) = (n : ℝ) := by field_simp [hc₀.ne']
            linarith
          exact_mod_cast (hmul.trans hC₁_card)
        exact ⟨C₁.image ⇑e₁, by rw [card_image_of_injective _ e₁.injective]; exact hn_le_C₁,
          isHom_of_image_strictMono rfl hC₁_hom⟩
    · push Not at hsupp
      let s₀ : Fin 1 → SignType := fun _ ↦ SignType.sign b
      refine ⟨univ, by simpa [hcard_fin] using hnM₁_ge_n,
        isHom_of_signVec_const s₀ fun e he _ ↦ funext fun j ↦ ?_⟩
      rw [semiAlgSignVec_apply, Fin.eq_zero j, semiAlgEval_fin1_deg1 P hf0]
      have hzero : ∑ i : Fin r, a i * P (e.orderEmbOfFin he i) 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hsupp i]
      rw [hzero, add_zero]

/-- **Remark 3 (`main.tex:907`)**: for every integer `r ≥ 1`, there exists `c = c(r) > 0` such
that `R_r^{1,1,1}(n, n) ≤ 2 ^ (c * n ^ r)` for all `n : ℕ`. -/
theorem thm_semiLinear_one_one_one_upper (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (semiAlgRamsey r 1 1 1 n n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ r) := by
  obtain ⟨c₀, N₀, hc₀, hN₀2, hne_hom⟩ := exists_hom_of_one_poly_ne_signs hr
  let A : ℝ := (1 / c₀) ^ r
  let B : ℝ := max 1 A
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁_pos : 0 < (N₀ : ℝ) + (r : ℝ) + 3 := by positivity
  let K : ℝ := Real.log ((N₀ : ℝ) + (r : ℝ) + 4) + B + 1
  have hlogC : 0 < Real.log ((N₀ : ℝ) + (r : ℝ) + 4) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₀ + r + 4))
  have hK_pos : 0 < K := by positivity
  let c : ℝ := K / Real.log 2
  refine ⟨c, div_pos hK_pos hlog2_pos, fun n ↦ ?_⟩
  rcases lt_or_ge n 2 with hn2 | hn2
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [semiAlgRamsey_zero_left, Nat.cast_zero]
      positivity
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      have hle1 : semiAlgRamsey r 1 1 1 1 1 ≤ 1 := by
        rcases eq_or_lt_of_le hr with rfl | hr2
        · rw [semiAlgRamsey_self_left le_rfl le_rfl]
        · rw [semiAlgRamsey_eq_min_of_lt (Or.inl hr2)]; simp
      have hleR : (semiAlgRamsey r 1 1 1 1 1 : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hexp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) ^ r) := by
        rw [Nat.cast_one, one_pow, mul_one]
        exact Real.one_le_rpow (by norm_num) (div_pos hK_pos hlog2_pos).le
      exact hleR.trans hexp_ge1
  · let X : ℝ := max (max (N₀ : ℝ) ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r))
      (Real.exp (((n : ℝ) / c₀) ^ r))
    have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg N₀) ((le_max_left _ _).trans (le_max_left _ _))
    let M₁ : ℕ := ⌈X⌉₊
    have hM₁_N₀ : N₀ ≤ M₁ := by
      have h1 : (N₀ : ℝ) ≤ (M₁ : ℝ) :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil X)
      exact_mod_cast h1
    have hM₁_poly : n + r * n ^ r ≤ M₁ := by
      have h1 : ((n + r * n ^ r : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
        push_cast
        exact ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil X)
      exact_mod_cast h1
    have hM₁_exp : Real.exp (((n : ℝ) / c₀) ^ r) ≤ (M₁ : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil X)
    have hram : IsSemiAlgRamsey r 1 1 1 n n (n * M₁) :=
      exists_hom_of_one_one_one_threshold hr hc₀ hN₀2 hn2 hM₁_N₀ hM₁_poly hM₁_exp hne_hom
    have hram_le : (semiAlgRamsey r 1 1 1 n n : ℝ) ≤ ((n * M₁ : ℕ) : ℝ) := by
      exact_mod_cast (semiAlgRamsey_le_iff.mpr hram)
    have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have hn_le_nr : (n : ℝ) ≤ (n : ℝ) ^ r := by
      have hpow : (n : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) ^ r :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hr
      simpa using hpow
    have hnr_le_exp : (n : ℝ) ^ r ≤ Real.exp (B * (n : ℝ) ^ r) := by
      have h1 : (n : ℝ) ^ r ≤ Real.exp ((n : ℝ) ^ r) := by
        linarith [Real.add_one_le_exp ((n : ℝ) ^ r)]
      have h2 : Real.exp ((n : ℝ) ^ r) ≤ Real.exp (B * (n : ℝ) ^ r) :=
        Real.exp_le_exp.mpr (by nlinarith [le_max_left (1 : ℝ) A])
      exact h1.trans h2
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (B * (n : ℝ) ^ r) :=
      Real.one_le_exp (by positivity)
    have harg_eq : ((n : ℝ) / c₀) ^ r = A * (n : ℝ) ^ r := by
      dsimp only [A]; rw [div_eq_mul_inv, mul_pow, one_div, mul_comm]
    have hexp_A_le : Real.exp (((n : ℝ) / c₀) ^ r) ≤ Real.exp (B * (n : ℝ) ^ r) := by
      rw [harg_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hM₁_le : (M₁ : ℝ) ≤ ((N₀ : ℝ) + (r : ℝ) + 3) * Real.exp (B * (n : ℝ) ^ r) := by
      have hceil : (M₁ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
      have hpoly_nn : (0 : ℝ) ≤ (n : ℝ) + (r : ℝ) * (n : ℝ) ^ r := by positivity
      have hexp_nn : (0 : ℝ) ≤ Real.exp (((n : ℝ) / c₀) ^ r) := by positivity
      have hN₀_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      have hX_le : X ≤ (N₀ : ℝ) + ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r) +
          Real.exp (((n : ℝ) / c₀) ^ r) := by
        dsimp only [X]
        exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      have hN₀_le : (N₀ : ℝ) + 1 ≤ ((N₀ : ℝ) + 1) * Real.exp (B * (n : ℝ) ^ r) :=
        le_mul_of_one_le_right (by positivity) hexp_ge1
      have hpoly_le : (n : ℝ) + (r : ℝ) * (n : ℝ) ^ r ≤
          (1 + (r : ℝ)) * Real.exp (B * (n : ℝ) ^ r) := by
        calc (n : ℝ) + (r : ℝ) * (n : ℝ) ^ r
            ≤ (1 + (r : ℝ)) * (n : ℝ) ^ r := by nlinarith
          _ ≤ (1 + (r : ℝ)) * Real.exp (B * (n : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hnr_le_exp (by positivity)
      linarith
    have hprod_le : ((n * M₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ r) := by
      have hn_exp : (n : ℝ) ≤ Real.exp ((n : ℝ) ^ r) := hn_le_nr.trans (by
        linarith [Real.add_one_le_exp ((n : ℝ) ^ r)])
      have hC_exp : (N₀ : ℝ) + (r : ℝ) + 3 ≤
          Real.exp (Real.log ((N₀ : ℝ) + (r : ℝ) + 4) * (n : ℝ) ^ r) := by
        calc (N₀ : ℝ) + (r : ℝ) + 3 ≤ (N₀ : ℝ) + (r : ℝ) + 4 := by linarith
          _ = Real.exp (Real.log ((N₀ : ℝ) + (r : ℝ) + 4)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log ((N₀ : ℝ) + (r : ℝ) + 4) * (n : ℝ) ^ r) :=
              Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogC.le hnr_ge1)
      push_cast
      calc (n : ℝ) * (M₁ : ℝ)
          ≤ Real.exp ((n : ℝ) ^ r) *
              (((N₀ : ℝ) + (r : ℝ) + 3) * Real.exp (B * (n : ℝ) ^ r)) :=
              mul_le_mul hn_exp hM₁_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = ((N₀ : ℝ) + (r : ℝ) + 3) * (Real.exp ((n : ℝ) ^ r) * Real.exp (B * (n : ℝ) ^ r)) := by
              ring
        _ ≤ Real.exp (Real.log ((N₀ : ℝ) + (r : ℝ) + 4) * (n : ℝ) ^ r) *
              Real.exp ((B + 1) * (n : ℝ) ^ r) := by
              refine mul_le_mul hC_exp ?_ (by positivity) (by positivity)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (K * (n : ℝ) ^ r) := by
              rw [← Real.exp_add]
              congr 1
              dsimp only [K]
              ring
        _ = (2 : ℝ) ^ (c * (n : ℝ) ^ r) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1
              dsimp only [c]
              field_simp [hlog2_pos.ne']
    exact hram_le.trans hprod_le

end Remark3

end Papers.arxiv_2208_01010
