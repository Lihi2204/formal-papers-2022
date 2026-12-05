module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.MainLemma

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Robust Version of Galvin's Problem (`arXiv:2202.04982`, Section 4.3 and Appendix C)

Proves Hegedűs's set-balancing theorem `theorem_hegedus` (`thm:Hegedus`), the exact hypergeometric
decay estimate `claim_hypergeometric` (`clm:hypergeometric`, Appendix C), the robust Galvin lower
bound `theorem_robust_hegedus` (`thm:robustHegedus`), and `theorem_robust_hegedus_nonvacuous`.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
open scoped BigOperators

/-! ### Section 4.3 and Appendix C: A robust version of Galvin's problem -/

/-- **Theorem 4.12 (`thm:Hegedus`, `main.tex:1218–1221`, Hegedűs's solution to Galvin's
problem)**: for `n = 4 p` with `p` any odd prime, if `u^{(1)}, …, u^{(m)} ∈ {0, 1}^n_{n / 2}` are
such that for every `v ∈ {0, 1}^n_{n / 2}` there exists `i ∈ [m]` with `⟨u^{(i)}, v⟩ = p`, then
`m ≥ p`. -/
theorem theorem_hegedus {p m : ℕ} (hp : p.Prime) (_hodd : 3 ≤ p)
    {u : Fin m → BitString (4 * p)}
    (hu : ∀ i, u i ∈ weightLayer (4 * p) (2 * p))
    (hcov : ∀ v ∈ weightLayer (4 * p) (2 * p), ∃ i : Fin m, boolInner (u i) v = p) :
    p ≤ m :=
  PaperLib.BooleanCube.hegedus_galvin_balancing hp hu hcov

/-- **Claim 4.14 (`clm:hypergeometric`, `main.tex:1251–1257` and Appendix C `1381–1401`)**: for
any even integer `n`, any `m ≤ n / 2`, and any `0 ≤ ℓ ≤ k ≤ ⌊m / 2⌋`,
`(C(n/2, ⌊m/2⌋ - k) C(n/2, ⌈m/2⌉ + k)) / (C(n/2, ⌊m/2⌋ - ℓ) C(n/2, ⌈m/2⌉ + ℓ)) ≤
 exp (-(k² - ℓ²) / m)`. -/
theorem claim_hypergeometric {n m k ℓ : ℕ} (_hn : Even n) (hm : m ≤ n / 2)
    (hℓk : ℓ ≤ k) (hkm : k ≤ m / 2) :
    ((n / 2).choose (m / 2 - k) * (n / 2).choose ((m + 1) / 2 + k) : ℝ) /
      ((n / 2).choose (m / 2 - ℓ) * (n / 2).choose ((m + 1) / 2 + ℓ) : ℝ) ≤
      Real.exp (-((k : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / (m : ℝ)) := by
  set h := n / 2
  set a := m / 2
  set b := (m + 1) / 2
  have hab : a + b = m := by omega
  let F : ℕ → ℝ := fun j ↦ (h.choose (a - j) : ℝ) * (h.choose (b + j) : ℝ)
  have hF_pos : ∀ j ≤ a, 0 < F j := fun j hj ↦
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  -- Single-step decay `F (j + 1) ≤ exp (-(2 j + 1) / m) * F j` for `j + 1 ≤ a`
  have hstep : ∀ j, j + 1 ≤ a →
      F (j + 1) ≤ Real.exp (-(2 * (j : ℝ) + 1) / (m : ℝ)) * F j := by
    intro j hj
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : h.choose (a - (j + 1)) * (h - a + j + 1) = h.choose (a - j) * (a - j) := by
      have hsucc := (Nat.choose_succ_right_eq h (a - j - 1)).symm
      rwa [show a - j - 1 + 1 = a - j by omega, show h - (a - j - 1) = h - a + j + 1 by omega,
        show a - j - 1 = a - (j + 1) by omega] at hsucc
    have h2 : h.choose (b + (j + 1)) * (b + j + 1) = h.choose (b + j) * (h - b - j) := by
      simpa only [Nat.sub_sub, add_assoc] using Nat.choose_succ_right_eq h (b + j)
    have h1r : (h.choose (a - (j + 1)) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ) =
        (h.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) := by exact_mod_cast h1
    have h2r : (h.choose (b + (j + 1)) : ℝ) * ((b + j + 1 : ℕ) : ℝ) =
        (h.choose (b + j) : ℝ) * ((h - b - j : ℕ) : ℝ) := by exact_mod_cast h2
    have hprod : F (j + 1) * (((b + j + 1 : ℕ) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ)) =
        F j * (((a - j : ℕ) : ℝ) * ((h - b - j : ℕ) : ℝ)) := by
      dsimp only [F]
      calc (h.choose (a - (j + 1)) : ℝ) * (h.choose (b + (j + 1)) : ℝ) *
            (((b + j + 1 : ℕ) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ))
          = ((h.choose (a - (j + 1)) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ)) *
            ((h.choose (b + (j + 1)) : ℝ) * ((b + j + 1 : ℕ) : ℝ)) := by ring
        _ = ((h.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ)) *
            ((h.choose (b + j) : ℝ) * ((h - b - j : ℕ) : ℝ)) := by rw [h1r, h2r]
        _ = _ := by ring
    have hha : ((h - b - j : ℕ) : ℝ) ≤ ((h - a + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show h - b - j ≤ h - a + j + 1 by omega)
    have hha_pos : (0 : ℝ) < ((h - a + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbj_pos : (0 : ℝ) < ((b + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat1 : F (j + 1) ≤ (((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ)) * F j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbj_pos]
      have : F (j + 1) * ((b + j + 1 : ℕ) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ) ≤
          (((a - j : ℕ) : ℝ) * F j) * ((h - a + j + 1 : ℕ) : ℝ) := by
        calc
          F (j + 1) * ((b + j + 1 : ℕ) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ)
            = F j * (((a - j : ℕ) : ℝ) * ((h - b - j : ℕ) : ℝ)) := by linarith
          _ ≤ F j * (((a - j : ℕ) : ℝ) * ((h - a + j + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hha (Nat.cast_nonneg _))
                (hF_pos j (by omega)).le
          _ = (((a - j : ℕ) : ℝ) * F j) * ((h - a + j + 1 : ℕ) : ℝ) := by ring
      nlinarith
    have hrat2 : ((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) ≤
        Real.exp (-(2 * (j : ℝ) + 1) / (m : ℝ)) := by
      have hle1 : ((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) ≤
          1 - (2 * (j : ℝ) + 1) / (m : ℝ) := by
        have hsub : 1 - ((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) =
            (((b - a + 2 * j + 1 : ℕ) : ℝ)) / ((b + j + 1 : ℕ) : ℝ) := by
          rw [one_sub_div (ne_of_gt hbj_pos), ← Nat.cast_sub (by omega)]; congr 2; omega
        have hge : (2 * (j : ℝ) + 1) / (m : ℝ) ≤
            (((b - a + 2 * j + 1 : ℕ) : ℝ)) / ((b + j + 1 : ℕ) : ℝ) := by
          calc
            (2 * (j : ℝ) + 1) / (m : ℝ)
              ≤ (2 * (j : ℝ) + 1) / ((b + j + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hbj_pos
                  (by exact_mod_cast (show b + j + 1 ≤ m by omega))
            _ ≤ (((b - a + 2 * j + 1 : ℕ) : ℝ)) / ((b + j + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right
                  (by
                    have : 2 * j + 1 ≤ b - a + 2 * j + 1 := by omega
                    exact_mod_cast this) hbj_pos.le
        linarith
      have hexp : 1 - (2 * (j : ℝ) + 1) / (m : ℝ) ≤
          Real.exp (-(2 * (j : ℝ) + 1) / (m : ℝ)) := by
        have h0 := Real.add_one_le_exp (-((2 * (j : ℝ) + 1) / (m : ℝ)))
        rw [neg_div]; linarith
      exact hle1.trans hexp
    exact hrat1.trans (mul_le_mul_of_nonneg_right hrat2 (hF_pos j (by omega)).le)
  -- Induction on `d = k - ℓ`
  rw [show ((h.choose (a - k) * h.choose (b + k) : ℝ) /
      (h.choose (a - ℓ) * h.choose (b + ℓ) : ℝ)) = F k / F ℓ from rfl,
    div_le_iff₀ (hF_pos ℓ (hℓk.trans hkm))]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓk
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_add_right ℓ d) (by omega)
    calc
      F (ℓ + (d + 1)) = F (ℓ + d + 1) := by ring_nf
      _ ≤ Real.exp (-(2 * ((ℓ + d : ℕ) : ℝ) + 1) / (m : ℝ)) * F (ℓ + d) :=
          hstep (ℓ + d) (by omega)
      _ ≤ Real.exp (-(2 * ((ℓ + d : ℕ) : ℝ) + 1) / (m : ℝ)) *
            (Real.exp (-(((ℓ + d : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / (m : ℝ)) * F ℓ) :=
          mul_le_mul_of_nonneg_left ih' (Real.exp_nonneg _)
      _ = Real.exp (-(((ℓ + (d + 1) : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / (m : ℝ)) * F ℓ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Exact hypergeometric count: for `u ∈ {0, 1}^{2h}_h` and `b ≤ s`, the number of
`v ∈ {0, 1}^{2h}_s` with `⟨u, v⟩ = b` is `C(h, b) · C(h, s - b)`. -/
private lemma card_weightLayer_boolInner_eq {n h s b : ℕ} (hn : n = 2 * h)
    {u : BitString n} (hu : u ∈ weightLayer n h) (hbs : b ≤ s) :
    #((weightLayer n s).filter (fun v ↦ boolInner u v = b)) =
      h.choose b * h.choose (s - b) := by
  classical
  set S₁ := (univ : Finset (Fin n)).filter (fun i ↦ u i = true)
  set S₀ := (univ : Finset (Fin n)).filter (fun i ↦ u i = false)
  have hS₁ : #S₁ = h := mem_weightLayer.mp hu
  have hS₀ : #S₀ = h := by
    have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ u i = true)
    have hc : univ.filter (fun i : Fin n ↦ ¬(u i = true)) = S₀ := by ext i; cases u i <;> simp [S₀]
    rw [hc, card_univ, Fintype.card_fin] at hp
    change #S₁ + #S₀ = n at hp; omega
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; simp_all
  have hrhs : #(S₁.powersetCard b ×ˢ S₀.powersetCard (s - b)) = h.choose b * h.choose (s - b) := by
    rw [card_product, card_powersetCard, card_powersetCard, hS₁, hS₀]
  rw [← hrhs]
  refine card_bij (fun v _ ↦ (S₁.filter (fun i ↦ v i = true), S₀.filter (fun i ↦ v i = true)))
    ?_ ?_ ?_
  · intro v hv
    rw [mem_filter, mem_weightLayer] at hv
    have hc₁ : #(S₁.filter (fun i ↦ v i = true)) = b := by
      have heq : S₁.filter (fun i ↦ v i = true) =
          univ.filter (fun i ↦ u i = true ∧ v i = true) := by ext i; simp [S₁]
      rw [heq]; exact hv.2
    have hunion : univ.filter (fun i : Fin n ↦ v i = true) =
        S₁.filter (fun i ↦ v i = true) ∪ S₀.filter (fun i ↦ v i = true) := by
      ext i; simp only [S₁, S₀, mem_filter, mem_univ, true_and, mem_union]
      cases u i <;> simp
    have hdj : Disjoint (S₁.filter (fun i ↦ v i = true)) (S₀.filter (fun i ↦ v i = true)) :=
      hdisj.mono (filter_subset _ _) (filter_subset _ _)
    have htot : weight v = #(S₁.filter (fun i ↦ v i = true)) +
        #(S₀.filter (fun i ↦ v i = true)) := by
      change #(univ.filter (fun i ↦ v i = true)) = _
      rw [hunion, card_union_of_disjoint hdj]
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, hc₁⟩,
      mem_powersetCard.mpr ⟨filter_subset _ _, by dsimp only; rw [hv.1, hc₁] at htot; omega⟩⟩
  · intro v₁ _ v₂ _ hpair
    rw [Prod.mk.injEq] at hpair
    funext i
    by_cases hui : u i = true
    · have hmem := Finset.ext_iff.mp hpair.1 i
      simp only [S₁, mem_filter, mem_univ, true_and, hui] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · have hui0 : u i = false := Bool.eq_false_iff.mpr hui
      have hmem := Finset.ext_iff.mp hpair.2 i
      simp only [S₀, mem_filter, mem_univ, true_and, hui0] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  · rintro ⟨A, B⟩ hAB
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hAB
    let v : BitString n := fun i ↦ decide (i ∈ A ∪ B)
    have hdjAB : Disjoint A B := hdisj.mono hAB.1.1 hAB.2.1
    have hA : S₁.filter (fun i ↦ v i = true) = A := by
      ext i; simp only [v, S₁, mem_filter, mem_univ, true_and, mem_union, decide_eq_true_iff]
      constructor
      · rintro ⟨hu1, hiA | hiB⟩
        · exact hiA
        · exact (Finset.disjoint_left.mp hdisj (mem_filter.mpr ⟨mem_univ i, hu1⟩)
            (hAB.2.1 hiB)).elim
      · intro hiA; exact ⟨(mem_filter.mp (hAB.1.1 hiA)).2, Or.inl hiA⟩
    have hB : S₀.filter (fun i ↦ v i = true) = B := by
      ext i; simp only [v, S₀, mem_filter, mem_univ, true_and, mem_union, decide_eq_true_iff]
      constructor
      · rintro ⟨hu0, hiA | hiB⟩
        · exact (Finset.disjoint_right.mp hdisj (mem_filter.mpr ⟨mem_univ i, hu0⟩)
            (hAB.1.1 hiA)).elim
        · exact hiB
      · intro hiB; exact ⟨(mem_filter.mp (hAB.2.1 hiB)).2, Or.inr hiB⟩
    have hv_wt : weight v = s := by
      have : univ.filter (fun i : Fin n ↦ v i = true) = A ∪ B := by ext i; simp [v]
      change #(univ.filter (fun i ↦ v i = true)) = s
      rw [this, card_union_of_disjoint hdjAB, hAB.1.2, hAB.2.2]; omega
    have hv_in : boolInner u v = b := by
      have : univ.filter (fun i : Fin n ↦ u i = true ∧ v i = true) =
          S₁.filter (fun i ↦ v i = true) := by ext i; simp [S₁]
      change #(univ.filter (fun i ↦ u i = true ∧ v i = true)) = b
      rw [this, hA, hAB.1.2]
    exact ⟨v, mem_filter.mpr ⟨mem_weightLayer.mpr hv_wt, hv_in⟩, Prod.ext hA hB⟩

/-- Elementary anti-concentration of the central hypergeometric term: for every `1 ≤ s ≤ h`,
`C(h, ⌊s/2⌋) C(h, ⌈s/2⌉) ≤ (20 / √s) C(2h, s)`. -/
private lemma choose_hypergeometric_peak_le {h s : ℕ} (hs1 : 1 ≤ s) (hsh : s ≤ h) :
    (h.choose (s / 2) * h.choose ((s + 1) / 2) : ℝ) ≤
      (20 / Real.sqrt (s : ℝ)) * ((2 * h).choose s : ℝ) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hss_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  set a := s / 2
  set b := (s + 1) / 2
  let F : ℕ → ℝ := fun j ↦ (h.choose (a - j) : ℝ) * (h.choose (b + j) : ℝ)
  -- Vandermonde sum: `∑_{w ≤ s} C(h, w) C(h, s - w) = C(2h, s)`
  have hvand : ∑ w ∈ range (s + 1), (h.choose w * h.choose (s - w) : ℝ) =
      ((2 * h).choose s : ℝ) := by
    let u₀ := canonicalWeightVec (2 * h) h
    have hu₀ : u₀ ∈ weightLayer (2 * h) h :=
      mem_weightLayer.mpr (weight_canonicalWeightVec (by omega))
    have hpart : #(weightLayer (2 * h) s) =
        ∑ w ∈ range (s + 1), #((weightLayer (2 * h) s).filter (fun v ↦ boolInner u₀ v = w)) := by
      rw [← card_biUnion]
      · congr 1; ext v
        simp only [mem_biUnion, mem_range, mem_filter]
        refine ⟨fun hv ↦ ⟨boolInner u₀ v, ?_, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
        have hle : boolInner u₀ v ≤ weight v := card_le_card fun i hi ↦ by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.2
        rw [mem_weightLayer.mp hv] at hle; omega
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun v h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans
          (mem_filter.mp h₂).2)
    rw [card_weightLayer] at hpart
    have hcast : ((2 * h).choose s : ℝ) =
        ∑ w ∈ range (s + 1), (h.choose w * h.choose (s - w) : ℝ) := by
      rw [hpart, Nat.cast_sum]
      exact sum_congr rfl fun w hw ↦ by
        rw [card_weightLayer_boolInner_eq rfl hu₀ (by have := mem_range.mp hw; omega), Nat.cast_mul]
    exact hcast.symm
  by_cases hs_small : s < 400
  · have h20 : 1 ≤ 20 / Real.sqrt (s : ℝ) := by
      rw [one_le_div hss_pos, show (20 : ℝ) = Real.sqrt 400 by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hs_small.le)
    have hsingle : F 0 ≤ ((2 * h).choose s : ℝ) := by
      rw [← hvand]
      have ha_mem : a ∈ range (s + 1) := mem_range.mpr (by omega)
      have := single_le_sum (f := fun w ↦ (h.choose w * h.choose (s - w) : ℝ))
        (fun w _ ↦ by positivity) ha_mem
      simpa [F, show s - a = b by omega] using this
    exact hsingle.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h20)
  have hs_ge : 400 ≤ s := not_lt.mp hs_small
  have hss_ge : 20 ≤ Real.sqrt (s : ℝ) := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hs_ge)
  set r := Nat.floor (Real.sqrt (s : ℝ) / 10)
  have hr_le_r : (r : ℝ) ≤ Real.sqrt (s : ℝ) / 10 := Nat.floor_le (by positivity)
  have hr1_ge : Real.sqrt (s : ℝ) / 10 ≤ (r : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hr_lt_a : r < a := by
    have : (r : ℝ) < (a : ℝ) := by
      have hs_sq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
      have ha_ge : (s : ℝ) / 2 - 1 ≤ (a : ℝ) := by
        have : s ≤ 2 * a + 1 := by omega
        have : (s : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast this
        linarith
      nlinarith
    exact_mod_cast this
  -- Single-step lower bound `F (j + 1) ≥ (1 - 5 / √s) * F j` for `j < r`
  have hstep_lo : ∀ j < r, (1 - 5 / Real.sqrt (s : ℝ)) * F j ≤ F (j + 1) := by
    intro j hj
    have hc1 : h.choose (a - (j + 1)) * (h - a + j + 1) = h.choose (a - j) * (a - j) := by
      have hsucc := (Nat.choose_succ_right_eq h (a - j - 1)).symm
      rwa [show a - j - 1 + 1 = a - j by omega,
        show h - (a - j - 1) = h - a + j + 1 by omega,
        show a - j - 1 = a - (j + 1) by omega] at hsucc
    have h2 : h.choose (b + (j + 1)) * (b + j + 1) = h.choose (b + j) * (h - b - j) := by
      simpa only [Nat.sub_sub, add_assoc] using Nat.choose_succ_right_eq h (b + j)
    have hha_ne : ((h - a + j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ne : ((b + j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc1_div : (h.choose (a - (j + 1)) : ℝ) =
        (h.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hha_ne (by exact_mod_cast hc1)
    have h2_div : (h.choose (b + (j + 1)) : ℝ) =
        (h.choose (b + j) : ℝ) * ((h - b - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hb_ne (by exact_mod_cast h2)
    have hFeq : F (j + 1) = F j *
        ((((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ)) *
          (((h - b - j : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ))) := by
      dsimp only [F]; rw [hc1_div, h2_div]; field_simp
    have hj_lt : (j : ℝ) < Real.sqrt (s : ℝ) / 10 := lt_of_lt_of_le (by exact_mod_cast hj) hr_le_r
    have hs_sq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
    have hdiff_le : ((b - a + 2 * j + 1 : ℕ) : ℝ) ≤ Real.sqrt (s : ℝ) := by
      have hba_r : ((b - a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show b - a ≤ 1 by omega)
      have hnat : ((b - a + 2 * j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) + 2 := by push_cast; linarith
      linarith
    have hf1 : 1 - 2 / Real.sqrt (s : ℝ) ≤ ((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) := by
      have hbj_pos : (0 : ℝ) < ((b + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbj_ge : (s : ℝ) / 2 ≤ ((b + j + 1 : ℕ) : ℝ) := by
        have : (s : ℝ) ≤ 2 * ((b + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show s ≤ 2 * (b + j + 1) by omega)
        linarith
      have hsub : 1 - ((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) =
          ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) := by
        rw [one_sub_div (ne_of_gt hbj_pos), ← Nat.cast_sub (by omega)]; congr 2; omega
      have hle : ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ) ≤
          2 / Real.sqrt (s : ℝ) := by
        calc
          ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (s : ℝ) / ((s : ℝ) / 2) :=
              div_le_div₀ hss_pos.le hdiff_le (by positivity) hbj_ge
          _ = 2 / Real.sqrt (s : ℝ) := by
              rw [eq_div_iff (ne_of_gt hss_pos), div_mul_eq_mul_div, hs_sq]; field_simp
      linarith
    have hf2 : 1 - 2 / Real.sqrt (s : ℝ) ≤
        ((h - b - j : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ) := by
      have hha_pos : (0 : ℝ) < ((h - a + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hha_ge : (s : ℝ) / 2 ≤ ((h - a + j + 1 : ℕ) : ℝ) := by
        have : (s : ℝ) ≤ 2 * ((h - a + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show s ≤ 2 * (h - a + j + 1) by omega)
        linarith
      have hsub : 1 - ((h - b - j : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ) =
          ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ) := by
        rw [one_sub_div (ne_of_gt hha_pos), ← Nat.cast_sub (by omega)]; congr 2; omega
      have hle : ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ) ≤
          2 / Real.sqrt (s : ℝ) := by
        calc
          ((b - a + 2 * j + 1 : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (s : ℝ) / ((s : ℝ) / 2) :=
              div_le_div₀ hss_pos.le hdiff_le (by positivity) hha_ge
          _ = 2 / Real.sqrt (s : ℝ) := by
              rw [eq_div_iff (ne_of_gt hss_pos), div_mul_eq_mul_div, hs_sq]; field_simp
      linarith
    have hnn : 0 ≤ 1 - 2 / Real.sqrt (s : ℝ) := by
      have : 2 / Real.sqrt (s : ℝ) ≤ 1 := (div_le_one hss_pos).mpr (by linarith)
      linarith
    have hprod : 1 - 5 / Real.sqrt (s : ℝ) ≤
        (((a - j : ℕ) : ℝ) / ((b + j + 1 : ℕ) : ℝ)) *
          (((h - b - j : ℕ) : ℝ) / ((h - a + j + 1 : ℕ) : ℝ)) := by
      have hsq : 1 - 5 / Real.sqrt (s : ℝ) ≤ (1 - 2 / Real.sqrt (s : ℝ)) ^ 2 := by
        have h1s : 0 ≤ 1 / Real.sqrt (s : ℝ) := by positivity
        have h4s : 0 ≤ (2 / Real.sqrt (s : ℝ)) ^ 2 := sq_nonneg _
        linarith [show (1 - 2 / Real.sqrt (s : ℝ)) ^ 2 - (1 - 5 / Real.sqrt (s : ℝ)) =
          1 / Real.sqrt (s : ℝ) + (2 / Real.sqrt (s : ℝ)) ^ 2 by ring]
      exact hsq.trans (by rw [sq]; exact mul_le_mul hf1 hf2 hnn (hnn.trans hf1))
    rw [hFeq, mul_comm _ (F j)]
    exact mul_le_mul_of_nonneg_left hprod (by dsimp [F]; positivity)
  have hFj_ge : ∀ j ≤ r, (1 / 2 : ℝ) * F 0 ≤ F j := by
    intro j hj
    have hpow : (1 - 5 / Real.sqrt (s : ℝ)) ^ j * F 0 ≤ F j := by
      induction j with
      | zero => simp
      | succ j ih =>
        calc
          (1 - 5 / Real.sqrt (s : ℝ)) ^ (j + 1) * F 0
            = (1 - 5 / Real.sqrt (s : ℝ)) * ((1 - 5 / Real.sqrt (s : ℝ)) ^ j * F 0) := by ring
          _ ≤ (1 - 5 / Real.sqrt (s : ℝ)) * F j :=
              mul_le_mul_of_nonneg_left (ih (by omega))
                (sub_nonneg.mpr ((div_le_one hss_pos).mpr (by linarith)))
          _ ≤ F (j + 1) := hstep_lo j (by omega)
    have hbern : (1 / 2 : ℝ) ≤ (1 - 5 / Real.sqrt (s : ℝ)) ^ j := by
      have h1 := one_add_mul_le_pow (a := -(5 / Real.sqrt (s : ℝ)))
        (by
          have : 5 / Real.sqrt (s : ℝ) ≤ 1 := (div_le_one hss_pos).mpr (by linarith)
          linarith) j
      have hj5 : (j : ℝ) * (5 / Real.sqrt (s : ℝ)) ≤ 1 / 2 := by
        have hj_r : (j : ℝ) ≤ Real.sqrt (s : ℝ) / 10 :=
          (show (j : ℝ) ≤ (r : ℝ) from by exact_mod_cast hj).trans hr_le_r
        calc
          (j : ℝ) * (5 / Real.sqrt (s : ℝ))
            ≤ (Real.sqrt (s : ℝ) / 10) * (5 / Real.sqrt (s : ℝ)) :=
              mul_le_mul_of_nonneg_right hj_r (by positivity)
          _ = 1 / 2 := by field_simp; ring
      have : 1 + (j : ℝ) * -(5 / Real.sqrt (s : ℝ)) = 1 - (j : ℝ) * (5 / Real.sqrt (s : ℝ)) := by
        ring
      rw [show 1 - 5 / Real.sqrt (s : ℝ) = 1 + -(5 / Real.sqrt (s : ℝ)) by ring]
      linarith
    exact (mul_le_mul_of_nonneg_right hbern (by dsimp [F]; positivity)).trans hpow
  -- Sum `F j` over `j ∈ range (r + 1)` inside the Vandermonde sum
  have hsum_le : (Real.sqrt (s : ℝ) / 20) * F 0 ≤ ((2 * h).choose s : ℝ) := by
    have hinj : ∀ j₁ ∈ range (r + 1), ∀ j₂ ∈ range (r + 1), a - j₁ = a - j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
    have hsub : (range (r + 1)).image (fun j ↦ a - j) ⊆ range (s + 1) := by
      intro w hw; obtain ⟨j, _, rfl⟩ := mem_image.mp hw; exact mem_range.mpr (by omega)
    calc
      (Real.sqrt (s : ℝ) / 20) * F 0
        ≤ (((r : ℝ) + 1) * (1 / 2)) * F 0 :=
          mul_le_mul_of_nonneg_right (by linarith) (by dsimp [F]; positivity)
      _ = ∑ _j ∈ range (r + 1), (1 / 2 : ℝ) * F 0 := by simp [mul_assoc]
      _ ≤ ∑ j ∈ range (r + 1), F j :=
          sum_le_sum fun j hj ↦ hFj_ge j (by have := mem_range.mp hj; omega)
      _ = ∑ j ∈ range (r + 1), (h.choose (a - j) * h.choose (s - (a - j)) : ℝ) :=
          sum_congr rfl fun j hj ↦ by
            have := mem_range.mp hj
            dsimp [F]; rw [show s - (a - j) = b + j by omega]
      _ = ∑ w ∈ (range (r + 1)).image (fun j ↦ a - j), (h.choose w * h.choose (s - w) : ℝ) :=
          (sum_image (f := fun w ↦ (h.choose w * h.choose (s - w) : ℝ))
            (g := fun j ↦ a - j) hinj).symm
      _ ≤ ((2 * h).choose s : ℝ) := by
          rw [← hvand]
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [show (h.choose a * h.choose b : ℝ) = F 0 from rfl, div_mul_eq_mul_div, le_div_iff₀ hss_pos]
  linarith

/-- Symmetric unimodality + tail of `C(h, w) C(h, s - w)` around `s / 2`: for any `s ≤ h`,
`w ≤ s`, and `d : ℕ` with `(d : ℝ) ≤ |(w : ℝ) - (s : ℝ) / 2| - 1`,
`C(h, w) C(h, s - w) ≤ exp (-d² / s) · C(h, ⌊s/2⌋) C(h, ⌈s/2⌉)`. -/
private lemma choose_hypergeometric_tail_le {h s w d : ℕ} (hsh : s ≤ h) (hws : w ≤ s)
    (hd : (d : ℝ) ≤ |(w : ℝ) - (s : ℝ) / 2| - 1) :
    (h.choose w * h.choose (s - w) : ℝ) ≤
      Real.exp (-(d : ℝ) ^ 2 / (s : ℝ)) *
        (h.choose (s / 2) * h.choose ((s + 1) / 2) : ℝ) := by
  set v := min w (s - w)
  have hprod_eq : (h.choose w * h.choose (s - w) : ℝ) = (h.choose v * h.choose (s - v) : ℝ) := by
    by_cases hw : w ≤ s - w
    · rw [show v = w from min_eq_left hw]
    · rw [show v = s - w from min_eq_right (by omega), Nat.sub_sub_self hws, mul_comm]
  have hv_le : v ≤ s / 2 := by dsimp [v]; omega
  set k := s / 2 - v
  have hk_le : k ≤ s / 2 := Nat.sub_le _ _
  have hd_le_k : d ≤ k := by
    have hdr : (d : ℝ) ≤ (k : ℝ) := by
      have hv_eq : |(w : ℝ) - (s : ℝ) / 2| = (s : ℝ) / 2 - (v : ℝ) := by
        by_cases hw : w ≤ s - w
        · have hv1 : v = w := min_eq_left hw
          have h2 : (w : ℝ) ≤ (s : ℝ) / 2 := by
            have : (2 : ℝ) * (w : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 * w ≤ s by omega)
            linarith
          rw [hv1, abs_of_nonpos (by linarith)]; ring
        · have hv1 : v = s - w := min_eq_right (by omega)
          have h2 : (s : ℝ) / 2 ≤ (w : ℝ) := by
            have : (s : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast (show s ≤ 2 * w by omega)
            linarith
          rw [hv1, Nat.cast_sub hws, abs_of_nonneg (by linarith)]; ring
      have hkr : (k : ℝ) = ((s / 2 : ℕ) : ℝ) - (v : ℝ) := Nat.cast_sub hv_le
      have hs2 : (s : ℝ) / 2 - 1 ≤ ((s / 2 : ℕ) : ℝ) := by
        have : s ≤ 2 * (s / 2) + 1 := by omega
        have : (s : ℝ) ≤ 2 * ((s / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      linarith
    exact_mod_cast hdr
  have hclm := claim_hypergeometric (n := 2 * h) (m := s) (k := k) (ℓ := 0) ⟨h, by omega⟩
    (by rwa [Nat.mul_div_cancel_left _ (by omega)]) (Nat.zero_le k) hk_le
  simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.sub_zero, add_zero,
    Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hclm
  have hpeak_pos : (0 : ℝ) < (h.choose (s / 2) * h.choose ((s + 1) / 2) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [div_le_iff₀ hpeak_pos] at hclm
  rw [hprod_eq, show v = s / 2 - k by omega, show s - (s / 2 - k) = (s + 1) / 2 + k by omega]
  refine hclm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpeak_pos.le)
  have hsq : (d : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hd_le_k) 2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg s)

/-- Modular inner-product tail bound for a balanced vector (`|b₀ - n / 4| ≤ t`) on layer
`s = n / 2 - p` with prime `p ∈ (10 t, 20 t]`. -/
private lemma balanced_mod_inner_prob_le {n h t p s b₀ : ℕ} {ε L S : ℝ}
    (hp : p.Prime) (hn_eq : n = 2 * h) (_hn_ge : 1000000000000 ≤ n)
    (hL_ge : 100 ≤ L) (_hL_le : L ≤ (n : ℝ) / 10000000000)
    (hε_exp : Real.exp (-L) = ε) (hS_def : S = Real.sqrt ((n : ℝ) * L))
    (_hS_ge_n : 10 * Real.sqrt (n : ℝ) ≤ S)
    (ht_ge : 10 * S ≤ (t : ℝ)) (ht_pos : 100000000 ≤ t)
    (hp_lo : 10 * t < p) (hp_lt_n : 202 * p < n) (hs_def : s = h - p)
    {u₀ : BitString n} (hu₀ : u₀ ∈ weightLayer n h)
    (hbi : |(b₀ : ℝ) - (n : ℝ) / 4| ≤ (t : ℝ)) :
    (#((weightLayer n s).filter (fun v ↦ (boolInner u₀ v : ZMod p) = (b₀ : ZMod p))) : ℝ) /
      (n.choose s : ℝ) ≤ ε ^ 2 / Real.sqrt (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_r : (h : ℝ) = (n : ℝ) / 2 := by
    have : (n : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn_eq
    linarith
  have hs_le_h : s ≤ h := hs_def ▸ Nat.sub_le h p
  have hs_ge : (9 / 20 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
    rw [hs_def, Nat.cast_sub (by omega), hh_r]
    have : 202 * (p : ℝ) < (n : ℝ) := by exact_mod_cast hp_lt_n
    linarith
  have hch : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  set W : Finset ℕ := (range (s + 1)).filter (fun w : ℕ ↦ (w : ZMod p) = (b₀ : ZMod p))
  have hbiu : (weightLayer n s).filter (fun v ↦ (boolInner u₀ v : ZMod p) = (b₀ : ZMod p)) =
      W.biUnion (fun w ↦ (weightLayer n s).filter (fun v ↦ boolInner u₀ v = w)) := by
    ext v; simp only [W, mem_biUnion, mem_filter]
    refine ⟨fun ⟨hvs, hmod⟩ ↦ ?_, fun ⟨w, ⟨_, hmod⟩, hvs, hw⟩ ↦ ⟨hvs, hw ▸ hmod⟩⟩
    have hle : boolInner u₀ v ≤ s :=
      mem_weightLayer.mp hvs ▸ card_le_card fun j hj ↦
        mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.2⟩
    exact ⟨boolInner u₀ v, ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩, hvs, rfl⟩
  set r := Real.exp (-1800 * L)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_half : r ≤ 1 / 2 := by
    dsimp only [r]; rw [show -1800 * L = -(1800 * L) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (1800 * L)])
  have hpr : 10 * (t : ℝ) < (p : ℝ) := by exact_mod_cast hp_lo
  have hS_nn : 0 ≤ S := hS_def ▸ Real.sqrt_nonneg _
  have hs2 : (s : ℝ) / 2 = (n : ℝ) / 4 - (p : ℝ) / 2 := by
    rw [hs_def, Nat.cast_sub (by omega), hh_r]; ring
  have htr : (100000000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
  have habs := abs_le.mp hbi
  have hsqs : 20 / Real.sqrt (s : ℝ) ≤ 40 / Real.sqrt (n : ℝ) := by
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ (s : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith
    have h1 : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (s : ℝ) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.sqrt (n : ℝ))] using
        Real.sqrt_le_sqrt hsq
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hn_pos)]; linarith
  have hpeak_n : (h.choose (s / 2) * h.choose ((s + 1) / 2) : ℝ) ≤
      (40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ) :=
    (hn_eq ▸ choose_hypergeometric_peak_le (h := h) (s := s) (by omega) hs_le_h).trans
      (mul_le_mul_of_nonneg_right hsqs hch.le)
  have hw_step : ∀ w ∈ W, ∀ k : ℕ, (3 * t * (k + 1) : ℝ) ≤ |(w : ℝ) - (s : ℝ) / 2| - 1 →
      (h.choose w * h.choose (s - w) : ℝ) ≤
        r ^ (k + 1) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) := by
    intro w hw k hdev
    have hws : w ≤ s := by have := mem_range.mp (mem_filter.mp hw).1; omega
    have hdev' : ((3 * t * (k + 1) : ℕ) : ℝ) ≤ |(w : ℝ) - (s : ℝ) / 2| - 1 := by
      push_cast; exact hdev
    have htail := choose_hypergeometric_tail_le hs_le_h hws hdev'
    have hds : ((k + 1 : ℕ) : ℝ) * (1800 * L) ≤ ((3 * t * (k + 1) : ℕ) : ℝ) ^ 2 / (s : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hs_hi : (s : ℝ) ≤ (n : ℝ) / 2 := by rw [← hh_r]; exact_mod_cast hs_le_h
      have hS2 : S ^ 2 = (n : ℝ) * L := by rw [hS_def]; exact Real.sq_sqrt (by positivity)
      have ht2 : (10 * S) ^ 2 ≤ (t : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) hS_nn) ht_ge 2
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hk1]
      have hd_eq : ((3 * t * (k + 1) : ℕ) : ℝ) ^ 2 = 9 * (t : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; ring
      rw [hd_eq]
      have ht2_nL : 100 * (n : ℝ) * L ≤ (t : ℝ) ^ 2 := by linarith only [ht2, hS2]
      have h1 : 900 * (n : ℝ) * L * ((k + 1 : ℕ) : ℝ) ≤
          9 * (t : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        calc 900 * (n : ℝ) * L * ((k + 1 : ℕ) : ℝ)
            ≤ 900 * (n : ℝ) * L * ((k + 1 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hk_sq (by positivity)
          _ ≤ 9 * (t : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [ht2_nL]) (sq_nonneg _)
      have h2 : ((k + 1 : ℕ) : ℝ) * (1800 * L) * (s : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (1800 * L) * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hs_hi (by positivity)
      linarith only [h1, h2]
    have hexp_le : Real.exp (-((3 * t * (k + 1) : ℕ) : ℝ) ^ 2 / (s : ℝ)) ≤ r ^ (k + 1) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hds])
    exact htail.trans (mul_le_mul hexp_le hpeak_n (by positivity) (pow_nonneg hr_pos.le _))
  have hgeom : ∀ (A : Finset ℕ) (g : ℕ → ℕ) (M : ℕ),
      Set.InjOn g (A : Set ℕ) → (∀ w ∈ A, g w < M) →
      ∑ w ∈ A, r ^ (g w + 1) ≤ 2 * r := by
    intro A g M hinj hlt
    have hsub : A.image g ⊆ range M := fun k hk ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (hlt w hw)
    calc ∑ w ∈ A, r ^ (g w + 1)
        = ∑ k ∈ A.image g, r ^ (k + 1) :=
          (sum_image (f := fun k ↦ r ^ (k + 1)) hinj).symm
      _ ≤ ∑ k ∈ range M, r ^ (k + 1) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_pos.le _
      _ = r * ∑ k ∈ range M, r ^ k := by
          rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [pow_succ']
      _ = r * ((1 - r ^ M) / (1 - r)) := by
          rw [geom_sum_eq (by linarith only [hr_half] : r ≠ 1),
            ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (by linarith only [hr_half])).mpr
            (by linarith only [hr_half, pow_nonneg hr_pos.le M])) hr_pos.le
      _ = 2 * r := mul_comm r 2
  set Wp := W.filter (fun w ↦ b₀ ≤ w)
  set Wm := W.filter (fun w ↦ w < b₀)
  have hWp_eq : ∀ w ∈ Wp, w = b₀ + p * ((w - b₀) / p) := fun w hw ↦ by
    obtain ⟨hwW, hbw⟩ := mem_filter.mp hw
    have hmod : (w : ZMod p) = (b₀ : ZMod p) := (mem_filter.mp hwW).2
    have hdvd_z : (p : ℤ) ∣ ((w - b₀ : ℕ) : ℤ) := by
      rw [Nat.cast_sub hbw, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hmod
    have hdvd : p ∣ w - b₀ := Int.natCast_dvd_natCast.mp hdvd_z
    have hmul := Nat.mul_div_cancel' hdvd
    omega
  have hWm_eq : ∀ w ∈ Wm, b₀ = w + p * ((b₀ - w - 1) / p + 1) := fun w hw ↦ by
    obtain ⟨hwW, hwb⟩ := mem_filter.mp hw
    have hmod : (b₀ : ZMod p) = (w : ZMod p) := (mem_filter.mp hwW).2.symm
    have hdvd_z : (p : ℤ) ∣ ((b₀ - w : ℕ) : ℤ) := by
      rw [Nat.cast_sub hwb.le, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hmod
    obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.mp hdvd_z
    have hq1 : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq; omega
      · omega
    have hdiv : (b₀ - w - 1) / p = q - 1 := by
      rw [show b₀ - w - 1 = p * (q - 1) + (p - 1) by
        have := hp.pos
        have : p * q = p * (q - 1) + p := by rw [← mul_add_one]; congr 1; omega
        omega, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
    rw [hdiv, Nat.sub_add_cancel hq1]; omega
  have hsum_Wp : ∑ w ∈ Wp, r ^ ((w - b₀) / p + 1) ≤ 2 * r :=
    hgeom Wp (fun w ↦ (w - b₀) / p) (s + 1)
      (fun w₁ h₁ w₂ h₂ heq ↦ by
        dsimp only at heq
        have e₁ := hWp_eq w₁ (mem_coe.mp h₁)
        have e₂ := hWp_eq w₂ (mem_coe.mp h₂)
        rw [heq] at e₁; omega)
      (fun w hw ↦ Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hw).1).1)))))
  have hsum_Wm : ∑ w ∈ Wm, r ^ ((b₀ - w - 1) / p + 1) ≤ 2 * r :=
    hgeom Wm (fun w ↦ (b₀ - w - 1) / p) (b₀ + 1)
      (fun w₁ h₁ w₂ h₂ heq ↦ by
        dsimp only at heq
        have e₁ := hWm_eq w₁ (mem_coe.mp h₁)
        have e₂ := hWm_eq w₂ (mem_coe.mp h₂)
        rw [heq] at e₁; omega)
      (fun w _ ↦ Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _ |>.trans
        (Nat.sub_le _ _))))
  have hsum_W : ∑ w ∈ W, (h.choose w * h.choose (s - w) : ℝ) ≤
      (4 * r) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) := by
    have hsplit_W : ∑ w ∈ W, (h.choose w * h.choose (s - w) : ℝ) =
        (∑ w ∈ Wp, (h.choose w * h.choose (s - w) : ℝ)) +
          (∑ w ∈ Wm, (h.choose w * h.choose (s - w) : ℝ)) := by
      have hnot : Wm = W.filter (fun w ↦ ¬(b₀ ≤ w)) := by
        ext w; simp only [Wm, mem_filter, not_le]
      rw [hnot]; exact (sum_filter_add_sum_filter_not W (fun w ↦ b₀ ≤ w) _).symm
    have hle_p : ∑ w ∈ Wp, (h.choose w * h.choose (s - w) : ℝ) ≤
        (2 * r) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) := by
      refine (sum_le_sum fun w hw ↦ hw_step w (mem_filter.mp hw).1 ((w - b₀) / p) ?_).trans ?_
      · set k := (w - b₀) / p
        have hwr : (w : ℝ) = (b₀ : ℝ) + (p : ℝ) * (k : ℝ) := by exact_mod_cast hWp_eq w hw
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have htk : 0 ≤ (t : ℝ) * (k : ℝ) := mul_nonneg (by positivity) hk_nn
        have hpk : 10 * (t : ℝ) * ((k : ℝ) + 1 / 2) ≤ (p : ℝ) * ((k : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right hpr.le (by positivity)
        have hge : 3 * (t : ℝ) * ((k : ℝ) + 1) + 1 ≤ (w : ℝ) - (s : ℝ) / 2 := by
          linarith only [hwr, hs2, habs.1, hpk, htr, htk]
        rw [abs_of_nonneg (by linarith only [hge, htr, htk])]; linarith only [hge]
      · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsum_Wp (by positivity)
    have hle_m : ∑ w ∈ Wm, (h.choose w * h.choose (s - w) : ℝ) ≤
        (2 * r) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) := by
      refine (sum_le_sum fun w hw ↦ hw_step w (mem_filter.mp hw).1 ((b₀ - w - 1) / p) ?_).trans ?_
      · set k := (b₀ - w - 1) / p
        have hwr : (b₀ : ℝ) = (w : ℝ) + (p : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hWm_eq w hw
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have htk : 0 ≤ (t : ℝ) * (k : ℝ) := mul_nonneg (by positivity) hk_nn
        have hpk : 10 * (t : ℝ) * ((k : ℝ) + 1 / 2) ≤ (p : ℝ) * ((k : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right hpr.le (by positivity)
        have hge : (w : ℝ) - (s : ℝ) / 2 ≤ -(3 * (t : ℝ) * ((k : ℝ) + 1) + 1) := by
          linarith only [hwr, hs2, habs.2, hpk, htr, htk]
        rw [abs_of_nonpos (by linarith only [hge, htr, htk])]; linarith only [hge]
      · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsum_Wm (by positivity)
    linarith only [hsplit_W, hle_p, hle_m]
  have hcard_le : (#((weightLayer n s).filter
      (fun v ↦ (boolInner u₀ v : ZMod p) = (b₀ : ZMod p))) : ℝ) ≤
      (4 * r) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) :=
    calc (#((weightLayer n s).filter
          (fun v ↦ (boolInner u₀ v : ZMod p) = (b₀ : ZMod p))) : ℝ)
        ≤ ∑ w ∈ W, (#((weightLayer n s).filter (fun v ↦ boolInner u₀ v = w)) : ℝ) := by
          rw [hbiu]; exact_mod_cast card_biUnion_le
      _ = ∑ w ∈ W, (h.choose w * h.choose (s - w) : ℝ) := sum_congr rfl fun w hw ↦ by
          rw [card_weightLayer_boolInner_eq hn_eq hu₀
            (by have := mem_range.mp (mem_filter.mp hw).1; omega), Nat.cast_mul]
      _ ≤ _ := hsum_W
  rw [div_le_iff₀ hch]
  have h160 : 160 * Real.exp (-1798 * L) ≤ 1 := by
    rw [show -1798 * L = -(1798 * L) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr
      (by linarith [Real.add_one_le_exp (1798 * L)])
  have hsplit : 160 * r = (160 * Real.exp (-1798 * L)) * ε ^ 2 := by
    dsimp only [r]
    rw [← hε_exp, ← Real.exp_nat_mul, mul_assoc 160, ← Real.exp_add]
    congr 2; push_cast; ring
  refine hcard_le.trans ?_
  calc (4 * r) * ((40 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ))
      = (160 * r) * ((n.choose s : ℝ) / Real.sqrt (n : ℝ)) := by ring
    _ = (160 * Real.exp (-1798 * L)) * ((ε ^ 2 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) := by
        rw [hsplit]; ring
    _ ≤ 1 * ((ε ^ 2 / Real.sqrt (n : ℝ)) * (n.choose s : ℝ)) :=
        mul_le_mul_of_nonneg_right h160 (by positivity)
    _ = _ := one_mul _

/-- Repetition + `lemma_main` degree step for Theorem 4.13 (`thm:robustHegedus`). -/
private lemma galvin_apply_main_lemma {n h m p : ℕ} {ε L S : ℝ}
    (hp : p.Prime) [Fact p.Prime] (hn_eq : n = 2 * h) (hn_pos : 1 ≤ n)
    (hL_ge : 100 ≤ L) (hε_exp : Real.exp (-L) = ε) (hε_hi : ε ≤ Real.exp (-100))
    (hS_def : S = Real.sqrt ((n : ℝ) * L)) (hS_ge_n : 10 * Real.sqrt (n : ℝ) ≤ S)
    (hp_lo : 100 * S ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 210 * S) (hp_lt_n : 202 * p < n)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP_deg : P.totalDegree ≤ m)
    (hP_h : layerNonzeroProb h P ≤ 2 * ε) (hP_s : 1 - ε ≤ layerNonzeroProb (h - p) P) :
    (1 / 300000000 : ℝ) * S ≤ (m : ℝ) := by
  have hh_r : (h : ℝ) = (n : ℝ) / 2 := by
    have : (n : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn_eq
    linarith
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε_pos : 0 < ε := hε_exp ▸ Real.exp_pos (-L)
  set s := h - p
  set r : ℕ := 10000000
  obtain ⟨Pr, hPr_deg, _, hPr_avg⟩ := lemma_repetition P (r := r) (by omega)
  have havg_h : Pr.expect (layerNonzeroProb h) ≤ (2 * ε) ^ r := by
    rw [hPr_avg h (by omega)]
    exact pow_le_pow_left₀ (layerNonzeroProb_nonneg h P) hP_h r
  have hε_le1 : ε ≤ 1 := hε_hi.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have havg_s : Pr.expect (fun R ↦ 1 - layerNonzeroProb s R) ≤ 1 / 10 := by
    have hexp_sub : Pr.expect (fun R ↦ 1 - layerNonzeroProb s R) =
        1 - Pr.expect (layerNonzeroProb s) := by
      have hadd := Pr.expect_add (fun R ↦ 1 - layerNonzeroProb s R) (layerNonzeroProb s)
      have h1 : (fun R : MvPolynomial (Fin n) (ZMod p) ↦
          (1 - layerNonzeroProb s R) + layerNonzeroProb s R) = fun _ ↦ (1 : ℝ) :=
        funext fun _ ↦ sub_add_cancel _ _
      rw [h1, Pr.expect_const (1 : ℝ)] at hadd; linarith only [hadd]
    rw [hexp_sub, hPr_avg s (by omega)]
    have hbern : 1 - (r : ℝ) * ε ≤ (1 - ε) ^ r := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) r
    have hpow : (1 - ε) ^ r ≤ layerNonzeroProb s P ^ r :=
      pow_le_pow_left₀ (by linarith) hP_s r
    have hrε : (r : ℝ) * ε ≤ 1 / 10 := by
      have he100 : (100000000 : ℝ) ≤ Real.exp 100 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp30 : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
        rw [← Real.exp_nat_mul] at hp30
        have he30 : Real.exp 30 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
        norm_num at hp30 ⊢; linarith
      have : ε ≤ 1 / 100000000 := hε_hi.trans (by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he100)
      dsimp [r]; linarith
    exact (sub_le_sub_left (hbern.trans hpow) 1).trans (by rw [sub_sub_cancel]; exact hrε)
  obtain ⟨P', hP'_d0, hi₀_h, hi₀_s⟩ := exists_probPoly_le_two Pr
    (fun R ↦ layerNonzeroProb_nonneg h R)
    (fun R ↦ sub_nonneg.mpr (layerNonzeroProb_le_one (by omega) R))
    havg_h havg_s
  have hα_eq : min ((h : ℝ) / n) (1 - (h : ℝ) / n) = 1 / 2 := by
    have : (h : ℝ) / n = 1 / 2 := by rw [hh_r]; field_simp
    rw [this]; norm_num
  have hP'_h : layerNonzeroProb h P' ≤
      min (Real.exp (-100 * ((p : ℝ) / n) ^ 2 * n / min ((h : ℝ) / n) (1 - (h : ℝ) / n)))
        (1 / 1000) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2ε : 2 * ε ≤ Real.exp (-99 * L / 100) := by
      rw [← hε_exp]
      calc 2 * Real.exp (-L) ≤ Real.exp 1 * Real.exp (-L) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
        _ = Real.exp (1 - L) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-99 * L / 100) := Real.exp_le_exp.mpr (by linarith)
    have hpow : 2 * (2 * ε) ^ r ≤ Real.exp (1 - 9900000 * L) :=
      calc 2 * (2 * ε) ^ r ≤ Real.exp 1 * (Real.exp (-99 * L / 100)) ^ r :=
            mul_le_mul h2e (pow_le_pow_left₀ (by positivity) h2ε r) (by positivity)
              (Real.exp_nonneg _)
        _ = Real.exp (1 - 9900000 * L) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [r]; ring
    have hp2_bound : 200 * (p : ℝ) ^ 2 / (n : ℝ) ≤ 8830000 * L := by
      rw [div_le_iff₀ hn_r_pos]
      have hS2 : S ^ 2 = (n : ℝ) * L := by rw [hS_def]; exact Real.sq_sqrt (by positivity)
      have : (p : ℝ) ^ 2 ≤ (210 * S) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi 2
      nlinarith
    refine hi₀_h.trans (hpow.trans (le_min ?_ ?_))
    · rw [hα_eq, show -100 * ((p : ℝ) / n) ^ 2 * n / (1 / 2) = -(200 * (p : ℝ) ^ 2 / n) by
        field_simp; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    · have h1000 : (1000 : ℝ) ≤ Real.exp 100 := by
        have hp10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
        rw [← Real.exp_nat_mul] at hp10
        have := Real.exp_le_exp.mpr (show (10 : ℝ) ≤ 100 by norm_num)
        norm_num at hp10 ⊢; linarith
      exact (Real.exp_le_exp.mpr (by linarith : 1 - 9900000 * L ≤ -100)).trans
        (by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h1000)
  have hP'_s : Real.exp (-((p : ℝ) / n) ^ 2 * n /
      (100 * min ((h : ℝ) / n) (1 - (h : ℝ) / n))) ≤ layerNonzeroProb s P' := by
    have h1 : Real.exp (-((p : ℝ) / n) ^ 2 * n /
        (100 * min ((h : ℝ) / n) (1 - (h : ℝ) / n))) ≤ 1 / 2 := by
      rw [hα_eq, show -((p : ℝ) / n) ^ 2 * n / (100 * (1 / 2)) = -((p : ℝ) ^ 2 / (50 * n)) by
        field_simp; ring]
      have hpn : 50 * (n : ℝ) ≤ (p : ℝ) ^ 2 := by
        have hpr : 1000 * Real.sqrt (n : ℝ) ≤ (p : ℝ) := by linarith
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_r_pos.le
        have : (1000 * Real.sqrt (n : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpr 2
        nlinarith
      have he1 : Real.exp (-((p : ℝ) ^ 2 / (50 * n))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by rw [neg_le_neg_iff, one_le_div (by positivity)]; exact hpn)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he1.trans (by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2)
    linarith
  have hmain := lemma_main (F := ZMod p) hp (a := 1) (by simp) (show 100 * p < h by omega)
    (show h + 100 * p < n by omega) (Or.inr (rfl : s = h - p)) hP'_h hP'_s
  have hP'_deg : (P'.totalDegree : ℝ) ≤ 10000000 * (m : ℝ) := by
    have hnat : P'.totalDegree ≤ r * m :=
      hP'_d0.trans (hPr_deg.trans (Nat.mul_le_mul_left r hP_deg))
    have hr' : (P'.totalDegree : ℝ) ≤ (r : ℝ) * (m : ℝ) := by exact_mod_cast hnat
    dsimp only [r] at hr'; norm_num at hr'; exact hr'
  linarith

/-- Main small-error core of Theorem 4.13 (`thm:robustHegedus`): handles the central regime
`ε ∈ [exp (-n / 10^{10}), exp (-100)]`. -/
private lemma robust_hegedus_core {n m : ℕ} (hn_even : Even n) {ε : ℝ}
    (hε_lo : Real.exp (-(n : ℝ) / 10000000000) ≤ ε) (hε_hi : ε ≤ Real.exp (-100))
    {u : Fin m → BitString n} (hu : ∀ i, u i ∈ weightLayer n (n / 2))
    {b : Fin m → ℕ}
    (hcov : 1 - ε ≤
      (#((weightLayer n (n / 2)).filter (fun v ↦ ∃ i : Fin m, boolInner (u i) v = b i)) : ℝ) /
        (n.choose (n / 2) : ℝ)) :
    (1 / 300000000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (m : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  set L := Real.log (1 / ε)
  have hL_ge : 100 ≤ L := by
    dsimp [L]; rw [one_div, Real.log_inv]
    have := Real.log_le_log hε_pos hε_hi; rw [Real.log_exp] at this; linarith
  have hL_le : L ≤ (n : ℝ) / 10000000000 := by
    dsimp [L]; rw [one_div, Real.log_inv]
    have hl := Real.log_le_log (Real.exp_pos _) hε_lo
    rw [Real.log_exp, neg_div] at hl; linarith
  have hn_ge_r : (1000000000000 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_ge : 1000000000000 ≤ n := by exact_mod_cast hn_ge_r
  set h := n / 2
  have hn_eq : n = 2 * h := by obtain ⟨k, rfl⟩ := hn_even; omega
  have hh_r : (h : ℝ) = (n : ℝ) / 2 := by
    have : (n : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn_eq
    linarith
  set S := Real.sqrt ((n : ℝ) * L)
  have hS_ge_n : 10 * Real.sqrt (n : ℝ) ≤ S := by
    dsimp [S]; rw [Real.sqrt_mul (by positivity)]
    have : (10 : ℝ) ≤ Real.sqrt L := by
      rw [show (10 : ℝ) = Real.sqrt 100 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      exact Real.sqrt_le_sqrt hL_ge
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hS_le_n : S ≤ (n : ℝ) / 100000 := by
    have hsq : S ^ 2 ≤ ((n : ℝ) / 100000) ^ 2 := by
      dsimp only [S]; rw [Real.sq_sqrt (by positivity)]; nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hS_ge : (10000000 : ℝ) ≤ S := by
    have : (1000000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (1000000 : ℝ) = Real.sqrt 1000000000000 by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      exact Real.sqrt_le_sqrt hn_ge_r
    linarith
  by_cases hm_big : S ≤ (m : ℝ)
  · calc
      (1 / 300000000 : ℝ) * S ≤ 1 * S :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      _ ≤ (m : ℝ) := by linarith
  have hm_lt : (m : ℝ) < S := not_le.mp hm_big
  set t := Nat.ceil (10 * S)
  have ht_ge : 10 * S ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < 10 * S + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht_pos : 100000000 ≤ t := by exact_mod_cast (show (100000000 : ℝ) ≤ (t : ℝ) by linarith)
  have hε_exp : Real.exp (-L) = ε := by
    dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε_pos]
  have hsqrtL_ε : Real.sqrt L * ε ≤ 1 := by
    have h1 : Real.sqrt L ≤ L := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by positivity)
      have : 1 ≤ Real.sqrt L := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have h2 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [← hε_exp, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos L)).mpr (by linarith)
  -- Step 1: Restrict to balanced indices `B = {i | |b_i - n / 4| ≤ t}`
  set B : Finset (Fin m) := univ.filter (fun i ↦ |(b i : ℝ) - (n : ℝ) / 4| ≤ (t : ℝ))
  have hunbal_prob : ∀ i ∈ univ \ B,
      (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ) /
        (n.choose h : ℝ) ≤ ε ^ 2 / Real.sqrt (n : ℝ) := by
    intro i hi
    have hnot : (t : ℝ) < |(b i : ℝ) - (h : ℝ) / 2| := by
      rw [hh_r, show (n : ℝ) / 2 / 2 = (n : ℝ) / 4 by ring]
      exact not_le.mp fun hle ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hle⟩)
    by_cases hbh : b i ≤ h
    · have hch : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [card_weightLayer_boolInner_eq hn_eq (hu i) hbh, Nat.cast_mul, div_le_iff₀ hch]
      set d := t - 1
      have htail := choose_hypergeometric_tail_le (h := h) (s := h) (w := b i) (d := d)
        le_rfl hbh (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
      have hpeak := choose_hypergeometric_peak_le (h := h) (s := h) (by omega) le_rfl
      rw [← hn_eq] at hpeak
      have hd_sq : 190 * L ≤ (d : ℝ) ^ 2 / (h : ℝ) := by
        rw [le_div_iff₀ (by rw [hh_r]; positivity), hh_r]
        have hdr : (99 / 10 : ℝ) * S ≤ (d : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        have hS2 : S ^ 2 = (n : ℝ) * L := Real.sq_sqrt (by positivity)
        have : ((99 / 10 : ℝ) * S) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hcoef : Real.exp (-190 * L) * (20 / Real.sqrt (h : ℝ)) ≤ ε ^ 2 / Real.sqrt (n : ℝ) := by
        have hsqh : 20 / Real.sqrt (h : ℝ) ≤ 40 / Real.sqrt (n : ℝ) := by
          rw [hh_r, Real.sqrt_div (by positivity), div_div_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have : Real.sqrt 2 ≤ 2 := by
            rw [show (2 : ℝ) = Real.sqrt 4 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have he188 : 40 * Real.exp (-188 * L) ≤ 1 := by
          have : (40 : ℝ) ≤ Real.exp (188 * L) := by linarith [Real.add_one_le_exp (188 * L)]
          rw [show -188 * L = -(188 * L) by ring, Real.exp_neg]
          exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
        have hsplit : Real.exp (-190 * L) = Real.exp (-188 * L) * ε ^ 2 := by
          rw [← hε_exp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        calc
          Real.exp (-190 * L) * (20 / Real.sqrt (h : ℝ))
            ≤ (Real.exp (-188 * L) * ε ^ 2) * (40 / Real.sqrt (n : ℝ)) := by
              rw [← hsplit]; exact mul_le_mul_of_nonneg_left hsqh (Real.exp_nonneg _)
          _ = (40 * Real.exp (-188 * L)) * (ε ^ 2 / Real.sqrt (n : ℝ)) := by ring
          _ ≤ 1 * (ε ^ 2 / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_right he188 (by positivity)
          _ = ε ^ 2 / Real.sqrt (n : ℝ) := one_mul _
      calc
        (h.choose (b i) : ℝ) * (h.choose (h - b i) : ℝ)
          ≤ Real.exp (-190 * L) * ((20 / Real.sqrt (h : ℝ)) * (n.choose h : ℝ)) :=
            htail.trans (mul_le_mul (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hpeak
              (by positivity) (Real.exp_nonneg _))
        _ = (Real.exp (-190 * L) * (20 / Real.sqrt (h : ℝ))) * (n.choose h : ℝ) := by ring
        _ ≤ (ε ^ 2 / Real.sqrt (n : ℝ)) * (n.choose h : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hch.le
    · have hemp : (weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hv heq
        have hle : boolInner (u i) v ≤ weight v := card_le_card fun j hj ↦ by
          simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2
        rw [mem_weightLayer.mp hv, heq] at hle; omega
      rw [hemp, card_empty, Nat.cast_zero, zero_div]; positivity
  have hB_cov : 1 - 2 * ε ≤
      (#((weightLayer n h).filter (fun v ↦ ∃ i ∈ B, boolInner (u i) v = b i)) : ℝ) /
        (n.choose h : ℝ) := by
    have hch : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsub : (weightLayer n h).filter (fun v ↦ ∃ i : Fin m, boolInner (u i) v = b i) ⊆
        (weightLayer n h).filter (fun v ↦ ∃ i ∈ B, boolInner (u i) v = b i) ∪
          (univ \ B).biUnion (fun i ↦ (weightLayer n h).filter (fun v ↦ boolInner (u i) v =
            b i)) := by
      intro v hv; rw [mem_filter] at hv
      obtain ⟨hv_wt, i, hi⟩ := hv
      by_cases hiB : i ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hv_wt, i, hiB, hi⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiB⟩,
          mem_filter.mpr ⟨hv_wt, hi⟩⟩)
    have hcard : (#((weightLayer n h).filter (fun v ↦ ∃ i, boolInner (u i) v = b i)) : ℝ) ≤
        (#((weightLayer n h).filter (fun v ↦ ∃ i ∈ B, boolInner (u i) v = b i)) : ℝ) +
          ∑ i ∈ univ \ B,
            (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_biUnion_le) _))
    have hbad : (∑ i ∈ univ \ B,
        (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ)) / (n.choose h : ℝ) ≤
        ε := by
      rw [Finset.sum_div]
      calc
        ∑ i ∈ univ \ B, (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ) /
            (n.choose h : ℝ)
          ≤ ∑ _i ∈ univ \ B, ε ^ 2 / Real.sqrt (n : ℝ) := sum_le_sum hunbal_prob
        _ = (#(univ \ B) : ℝ) * (ε ^ 2 / Real.sqrt (n : ℝ)) := by simp
        _ ≤ S * (ε ^ 2 / Real.sqrt (n : ℝ)) := by
            have : (#(univ \ B) : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (card_le_card (subset_univ _)).trans (by simp)
            exact mul_le_mul_of_nonneg_right (this.trans hm_lt.le) (by positivity)
        _ = (Real.sqrt L * ε) * ε := by
            dsimp [S]; rw [Real.sqrt_mul (by positivity)]
            have : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            field_simp
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsqrtL_ε hε_pos.le
        _ = ε := one_mul _
    have hdiv := (div_le_div_iff_of_pos_right hch).mpr hcard
    rw [add_div] at hdiv; linarith
  -- Step 2: Choose a prime `p ∈ (10 t, 20 t]` by Bertrand's postulate and construct `P ∈ F_p[x]`
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (10 * t) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hp_lt_n : 202 * p < n := by
    have : 202 * (p : ℝ) < (n : ℝ) := by
      have hpr : (p : ℝ) ≤ 20 * (t : ℝ) := by exact_mod_cast (show p ≤ 20 * t by omega)
      linarith
    exact_mod_cast this
  set s := h - p
  have hs_le_h : s ≤ h := Nat.sub_le h p
  have hs_ge : (9 / 20 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
    rw [Nat.cast_sub (by omega), hh_r]
    have : 202 * (p : ℝ) < (n : ℝ) := by exact_mod_cast hp_lt_n
    linarith
  let P : MvPolynomial (Fin n) (ZMod p) :=
    ∏ i ∈ B, ((∑ j : Fin n, if u i j then (X j : MvPolynomial (Fin n) (ZMod p)) else 0) -
      C (b i : ZMod p))
  have hP_eval : ∀ v : BitString n,
      evalBitString P v = ∏ i ∈ B, ((boolInner (u i) v : ZMod p) - (b i : ZMod p)) := by
    intro v
    simp only [P, evalBitString_prod, evalBitString_sub, evalBitString_sum, evalBitString_C]
    refine prod_congr rfl fun i _ ↦ ?_
    congr 1
    have hsum : (∑ j : Fin n, evalBitString (if u i j then (X j : MvPolynomial (Fin n) (ZMod p))
        else 0) v) = ∑ j ∈ univ.filter (fun j : Fin n ↦ u i j = true ∧
          v j = true), (1 : ZMod p) := by
      rw [sum_filter]
      exact sum_congr rfl fun j _ ↦ by
        cases u i j
        · simp
        · cases h2 : v j <;> simp [h2, bitVal]
    rw [hsum, sum_const, nsmul_one]; rfl
  have hP_deg : P.totalDegree ≤ m := by
    let fac : Fin m → MvPolynomial (Fin n) (ZMod p) := fun i ↦
      (∑ j : Fin n, if u i j then (X j : MvPolynomial (Fin n) (ZMod p)) else 0) -
        C (b i : ZMod p)
    have hfac : ∀ i ∈ B, (fac i).totalDegree ≤ 1 := fun i _ ↦ by
      dsimp only [fac]; rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans
        (max_le ?_ (by rw [totalDegree_neg, totalDegree_C]; exact Nat.zero_le 1))
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      split_ifs
      · exact MvPolynomial.totalDegree_X_le j
      · simp
    exact (totalDegree_finsetProd B fac).trans ((sum_le_sum hfac).trans (by
      simp only [sum_const, smul_eq_mul, mul_one]
      exact (card_le_card (subset_univ B)).trans (by simp)))
  have hP_h : layerNonzeroProb h P ≤ 2 * ε := by
    have hch : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    set Nz := (weightLayer n h).filter (fun v ↦ evalBitString P v ≠ 0)
    have hdisj : Disjoint Nz ((weightLayer n h).filter (fun v ↦ ∃ i ∈ B, boolInner (u i) v =
      b i)) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        obtain ⟨i, hiB, heq⟩ := (mem_filter.mp hv₂).2
        exact (mem_filter.mp hv₁).2 (by rw [hP_eval]; exact prod_eq_zero hiB (by rw [heq,
          sub_self]))
    have hsum : (#Nz : ℝ) +
        (#((weightLayer n h).filter (fun v ↦ ∃ i ∈ B, boolInner (u i) v = b i)) : ℝ) ≤
        (n.choose h : ℝ) := by
      rw [← card_weightLayer n h]
      exact_mod_cast (card_union_of_disjoint hdisj).symm.le.trans
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    rw [layerNonzeroProb_eq_card_div]
    have := (div_le_div_iff_of_pos_right hch).mpr hsum
    rw [add_div, div_self (ne_of_gt hch)] at this; linarith
  have hbal_mod : ∀ i ∈ B,
      (#((weightLayer n s).filter (fun v ↦ (boolInner (u i) v : ZMod p) = (b i : ZMod p))) : ℝ) /
        (n.choose s : ℝ) ≤ ε ^ 2 / Real.sqrt (n : ℝ) := fun i hiB ↦
    balanced_mod_inner_prob_le hp hn_eq hn_ge hL_ge hL_le hε_exp rfl hS_ge_n ht_ge ht_pos
      hp_lo hp_lt_n rfl (hu i) (mem_filter.mp hiB).2
  have hP_s : 1 - ε ≤ layerNonzeroProb s P := by
    have hch : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsub : (weightLayer n s).filter (fun v ↦ evalBitString P v = 0) ⊆
        B.biUnion (fun i ↦ (weightLayer n s).filter
          (fun v ↦ (boolInner (u i) v : ZMod p) = (b i : ZMod p))) := by
      intro v hv; rw [mem_filter] at hv
      have hprod0 := hv.2; rw [hP_eval, prod_eq_zero_iff] at hprod0
      obtain ⟨i, hiB, hi0⟩ := hprod0
      exact mem_biUnion.mpr ⟨i, hiB, mem_filter.mpr ⟨hv.1, sub_eq_zero.mp hi0⟩⟩
    have hzero_le : (#((weightLayer n s).filter (fun v ↦ evalBitString P v = 0)) : ℝ) /
        (n.choose s : ℝ) ≤ ε := by
      calc
        (#((weightLayer n s).filter (fun v ↦ evalBitString P v = 0)) : ℝ) / (n.choose s : ℝ)
          ≤ (∑ i ∈ B, (#((weightLayer n s).filter
              (fun v ↦ (boolInner (u i) v : ZMod p) = (b i : ZMod p))) : ℝ)) / (n.choose s : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le)
              hch.le
        _ ≤ ∑ _i ∈ B, ε ^ 2 / Real.sqrt (n : ℝ) := by
            rw [Finset.sum_div]; exact sum_le_sum hbal_mod
        _ ≤ S * (ε ^ 2 / Real.sqrt (n : ℝ)) := by
            simp only [sum_const, nsmul_eq_mul]
            have hBm : (#B : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (card_le_card (subset_univ B)).trans (by simp)
            exact mul_le_mul_of_nonneg_right (hBm.trans hm_lt.le) (by positivity)
        _ = (Real.sqrt L * ε) * ε := by
            dsimp [S]; rw [Real.sqrt_mul (by positivity)]
            have : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            field_simp
        _ ≤ ε := by nlinarith
    have h1sub := one_sub_layerNonzeroProb_eq_sum (show s ≤ n by omega) P
    have hsc : (∑ v ∈ weightLayer n s, if evalBitString P v = 0 then (1 : ℝ) else 0) =
        (#((weightLayer n s).filter (fun v ↦ evalBitString P v = 0)) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsc] at h1sub
    linarith
  have hp_lo_S : 100 * S ≤ (p : ℝ) := by
    have : 10 * (t : ℝ) < (p : ℝ) := by exact_mod_cast hp_lo
    linarith
  have hp_hi_S : (p : ℝ) ≤ 210 * S := by
    have : (p : ℝ) ≤ 20 * (t : ℝ) := by exact_mod_cast (show p ≤ 20 * t by omega)
    linarith
  exact galvin_apply_main_lemma hp hn_eq (by omega) hL_ge hε_exp hε_hi rfl hS_ge_n
    hp_lo_S hp_hi_S hp_lt_n hP_deg hP_h hP_s

/-- **Theorem 4.13 (`thm:robustHegedus`, `main.tex:1238–1245`, robust version of Galvin's
problem)**: for every even integer `n ≥ 2`, every `ε ∈ [2^{-n}, 1 / 2]`, and any
`u^{(1)}, …, u^{(m)} ∈ {0, 1}^n_{n / 2}` and `b₁, …, b_m ≤ n` satisfying
`Pr_{v ~ {0, 1}^n_{n / 2}}[∃ i ∈ [m], ⟨u^{(i)}, v⟩ = bᵢ] ≥ 1 - ε`, we have
`m ≥ (1 / 10^{14}) √(n ln (1 / ε))` (i.e. `m = Ω(√(n log(1 / ε)))` with an absolute constant). -/
theorem theorem_robust_hegedus {n m : ℕ} (hn_even : Even n) (hn_pos : 2 ≤ n) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 2)
    {u : Fin m → BitString n} (hu : ∀ i, u i ∈ weightLayer n (n / 2))
    {b : Fin m → ℕ} (_hb : ∀ i, b i ≤ n)
    (hcov : 1 - ε ≤
      (#((weightLayer n (n / 2)).filter (fun v ↦ ∃ i : Fin m, boolInner (u i) v = b i)) : ℝ) /
        (n.choose (n / 2) : ℝ)) :
    (1 / 100000000000000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (m : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  set h := n / 2
  have hn_eq : n = 2 * h := by obtain ⟨k, rfl⟩ := hn_even; omega
  have hh_pos : 1 ≤ h := by omega
  -- Universal anti-concentration bound `m ≥ √n / 60` valid for all `ε ≤ 1 / 2`
  have hm_sqrtn : Real.sqrt (n : ℝ) / 60 ≤ (m : ℝ) := by
    have hch : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpeak := choose_hypergeometric_peak_le hh_pos le_rfl
    rw [← hn_eq] at hpeak
    have hsingle : ∀ i : Fin m,
        (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ) ≤
          (20 / Real.sqrt (h : ℝ)) * (n.choose h : ℝ) := by
      intro i
      by_cases hbh : b i ≤ h
      · rw [card_weightLayer_boolInner_eq hn_eq (hu i) hbh, Nat.cast_mul]
        have huni : (h.choose (b i) * h.choose (h - b i) : ℝ) ≤
            (h.choose (h / 2) * h.choose ((h + 1) / 2) : ℝ) := by
          set v := min (b i) (h - b i)
          have hpeq : (h.choose (b i) * h.choose (h - b i) : ℝ) =
              (h.choose v * h.choose (h - v) : ℝ) := by
            by_cases hw : b i ≤ h - b i
            · rw [show v = b i from min_eq_left hw]
            · rw [show v = h - b i from min_eq_right (by omega), Nat.sub_sub_self hbh, mul_comm]
          have hv : v ≤ h / 2 := by dsimp [v]; omega
          set k := h / 2 - v
          have hc := claim_hypergeometric (n := 2 * h) (m := h) (k := k) (ℓ := 0) ⟨h, by omega⟩
            (by rw [Nat.mul_div_cancel_left _ (by omega)]) (Nat.zero_le k) (Nat.sub_le _ _)
          simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.sub_zero, add_zero,
            Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            sub_zero] at hc
          have hp_pos : (0 : ℝ) < (h.choose (h / 2) * h.choose ((h + 1) / 2) : ℝ) :=
            mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
              (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
          rw [hpeq, show v = h / 2 - k by omega, show h - (h / 2 - k) = (h + 1) / 2 + k by omega]
          exact ((div_le_iff₀ hp_pos).mp hc).trans (mul_le_of_le_one_left hp_pos.le
            (Real.exp_le_one_iff.mpr (by
              have hk_nn : 0 ≤ (k : ℝ) ^ 2 / h := by positivity
              rw [neg_div]; linarith)))
        exact huni.trans hpeak
      · have hemp : (weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv heq
          have : boolInner (u i) v ≤ weight v := card_le_card fun j hj ↦ by simp_all
          rw [mem_weightLayer.mp hv, heq] at this; omega
        rw [hemp, card_empty, Nat.cast_zero]; positivity
    have hsub : (weightLayer n h).filter (fun v ↦ ∃ i : Fin m, boolInner (u i) v = b i) ⊆
        univ.biUnion (fun i : Fin m ↦ (weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) :=
      fun v hv ↦ by
        obtain ⟨hvw, i, hi⟩ := mem_filter.mp hv
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hvw, hi⟩⟩
    have hhalf : (1 / 2 : ℝ) * (n.choose h : ℝ) ≤
        (m : ℝ) * ((20 / Real.sqrt (h : ℝ)) * (n.choose h : ℝ)) := by
      calc
        (1 / 2 : ℝ) * (n.choose h : ℝ)
          ≤ (1 - ε) * (n.choose h : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hch.le
        _ ≤ (#((weightLayer n h).filter (fun v ↦ ∃ i, boolInner (u i) v = b i)) : ℝ) :=
            (le_div_iff₀ hch).mp hcov
        _ ≤ ∑ i : Fin m, (#((weightLayer n h).filter (fun v ↦ boolInner (u i) v = b i)) : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _i : Fin m, (20 / Real.sqrt (h : ℝ)) * (n.choose h : ℝ) :=
            sum_le_sum fun i _ ↦ hsingle i
        _ = (m : ℝ) * ((20 / Real.sqrt (h : ℝ)) * (n.choose h : ℝ)) := by simp
    have hm_h : Real.sqrt (h : ℝ) / 40 ≤ (m : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ (m : ℝ) * (20 / Real.sqrt (h : ℝ)) := by nlinarith
      rw [div_le_iff₀ (by norm_num)]
      have hsh : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hh_pos)
      have := mul_le_mul_of_nonneg_right h1 hsh.le
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hsh)] at this; linarith
    have hsn_sh : Real.sqrt (n : ℝ) / 60 ≤ Real.sqrt (h : ℝ) / 40 := by
      have : (n : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn_eq
      rw [this, Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (h : ℝ)]
    exact hsn_sh.trans hm_h
  have hlog_le_n : Real.log (1 / ε) ≤ (n : ℝ) := by
    rw [one_div, Real.log_inv]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at hl
    have hlog2 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      simpa using Real.log_lt_log (by norm_num) h2e
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  by_cases hε_big : Real.exp (-100) < ε
  · have hlog_lt : Real.log (1 / ε) < 100 := by
      rw [one_div, Real.log_inv]
      have := Real.log_lt_log (Real.exp_pos _) hε_big; rw [Real.log_exp] at this; linarith
    have hS_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ 10 * Real.sqrt (n : ℝ) := by
      rw [show 10 * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * 100) by
        rw [Real.sqrt_mul (by positivity),
          show Real.sqrt 100 = 10 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, mul_comm]]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_lt.le (Nat.cast_nonneg n))
    linarith [Real.sqrt_nonneg (n : ℝ)]
  by_cases hε_mid : Real.exp (-(n : ℝ) / 10000000000) ≤ ε
  · refine le_trans ?_ (robust_hegedus_core hn_even hε_mid (not_lt.mp hε_big) hu hcov)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · -- Very small `ε < exp (-n / 10^{10})`: monotonicity at `ε₀ = exp (-n / 10^{10})`
    set ε₀ := Real.exp (-(n : ℝ) / 10000000000)
    by_cases hn_big : (1000000000000 : ℝ) ≤ (n : ℝ)
    · have hε₀_hi : ε₀ ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      have hcore := robust_hegedus_core hn_even (ε := ε₀) le_rfl hε₀_hi hu
        (le_trans (by linarith [not_le.mp hε_mid]) hcov)
      have hlog_ε₀ : Real.log (1 / ε₀) = (n : ℝ) / 10000000000 := by
        dsimp [ε₀]; rw [one_div, Real.log_inv, Real.log_exp]; ring
      rw [hlog_ε₀, show (n : ℝ) * ((n : ℝ) / 10000000000) = ((n : ℝ) / 100000) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at hcore
      have hS_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (n : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        conv_rhs => rw [← Real.sqrt_sq hn0]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    · have hS_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ 1000000 * Real.sqrt (n : ℝ) := by
        rw [show 1000000 * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * 1000000000000) by
          rw [Real.sqrt_mul (by positivity),
            show Real.sqrt 1000000000000 = 1000000 by
              rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, mul_comm]]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
      linarith [Real.sqrt_nonneg (n : ℝ)]

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_robust_hegedus` on every
even `n = 2 h ≥ 2`: taking `m = h + 1`, `u^{(i)} = 1^h 0^h ∈ {0, 1}^n_{n / 2}`, and `bᵢ = i ≤ n`
covers 100% of `{0, 1}^n_{n / 2}` (hence `≥ 1 - ε` for every `ε ∈ [2^{-n}, 1 / 2]`). -/
theorem theorem_robust_hegedus_nonvacuous (h : ℕ) (hh : 1 ≤ h) :
    let n := 2 * h
    let ε : ℝ := (2 : ℝ) ^ (-(n : ℝ))
    let m := h + 1
    Even n ∧ 2 ≤ n ∧ (2 : ℝ) ^ (-(n : ℝ)) ≤ ε ∧ ε ≤ 1 / 2 ∧
    ∃ (u : Fin m → BitString n) (b : Fin m → ℕ),
      (∀ i, u i ∈ weightLayer n (n / 2)) ∧
      (∀ i, b i ≤ n) ∧
      1 - ε ≤
        (#((weightLayer n (n / 2)).filter (fun v ↦ ∃ i : Fin m, boolInner (u i) v = b i)) : ℝ) /
          (n.choose (n / 2) : ℝ) := by
  intro n ε m
  have hε_hi : ε ≤ 1 / 2 := by
    dsimp [ε]
    calc
      (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          linarith)
      _ = 1 / 2 := by norm_num
  have hu_mem : canonicalWeightVec n h ∈ weightLayer n (n / 2) :=
    mem_weightLayer.mpr (by
      rw [show n / 2 = h by dsimp [n]; omega]
      exact weight_canonicalWeightVec (by dsimp [n]; omega))
  refine ⟨⟨h, by dsimp [n]; omega⟩, by dsimp [n]; omega, le_rfl, hε_hi,
    fun _ ↦ canonicalWeightVec n h, fun i ↦ i.1, fun _ ↦ hu_mem,
    fun i ↦ by have hi := i.2; dsimp only [n, m] at hi ⊢; omega, ?_⟩
  have hall : (weightLayer n (n / 2)).filter
      (fun v ↦ ∃ i : Fin m, boolInner (canonicalWeightVec n h) v = i.1) =
        weightLayer n (n / 2) := by
    ext v; simp only [mem_filter, and_iff_left_iff_imp]
    intro hv
    have hle : boolInner (canonicalWeightVec n h) v ≤ h := by
      calc
        boolInner (canonicalWeightVec n h) v ≤ weight v := card_le_card fun j hj ↦ by simp_all
        _ = h := by have := mem_weightLayer.mp hv; omega
    exact ⟨⟨boolInner (canonicalWeightVec n h) v, by omega⟩, rfl⟩
  have hch : (0 : ℝ) < (n.choose (n / 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [hall, card_weightLayer, div_self (ne_of_gt hch)]
  linarith [show 0 < ε from Real.rpow_pos_of_pos (by norm_num) _]

end Papers.arxiv_2202_04982
