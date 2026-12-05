module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11901.PivotDecomposition
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Hook-Length Ratio and Pochhammer Conversions for Pivot Decomposition

This module derives the Frobenius / hook-length ratio for the pivot-cell decomposition of
rectangular battery shapes `[(m^n), a, k]` (`k = p + 1`, `p < m`, `1 ≤ n`, `1 ≤ a`), together
with binomial-to-Pochhammer conversion lemmas used in Sections 4 and 5 of Amir Shoan,
*Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`), under standard Lean axioms:

1. **Hook-length / Frobenius determinant ratio**: `standardCount_bulletDiagram_mul_prod`,
   `pivot_summand_ratio`, and `pivot_summand_eq_prod`.
2. **Binomial-to-Pochhammer conversions**: `choose_add_sub_one_eq_ascPochhammer`,
   `choose_nat_eq_neg_ascPochhammer`, `choose_add_eq_ascPochhammer`,
   `ascPochhammer_neg_natCast_add`, `ascPochhammer_add_natCast_add`, and
   `sub_add_div_eq_neg_ascPochhammer`.

## Main declarations

- `standardCount_bulletDiagram_mul_prod`, `pivot_summand_ratio`, `pivot_summand_eq_prod`,
  `sum_filter_lt_eq_fin`, `prod_filter_lt_eq_fin`, `termMultipleHypergeom_eq_sum_subtype`.
- `choose_add_sub_one_eq_ascPochhammer`, `choose_nat_eq_neg_ascPochhammer`,
  `choose_add_eq_ascPochhammer`, `ascPochhammer_neg_natCast_add`, `ascPochhammer_add_natCast_add`,
  `sub_add_div_eq_neg_ascPochhammer`.

## Source correspondence

- `main.tex:1064-1190` (Section 4, `k = 2`), `main.tex:1942-2126` (Section 5, `k = 3`),
  `main.tex:2200-2496` (`k = 4`), `main.tex:2586-2982` (`k = 5`), `main.tex:3070-3745` (`k = 6`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

/-! ### 1. Hook-Length / Frobenius Determinant Formula for Bullet and Circle Tableaux -/

section HookLengthRatio

private lemma factorial_mul_prod_range_add (u d : ℕ) :
    u ! * ∏ j ∈ range d, (u + 1 + j) = (u + d)! := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show u + (d + 1) = u + d + 1 by omega,
      Nat.factorial_succ, mul_comm (u + d + 1)]; congr 1; omega

private lemma factorial_mul_prod_range_sub (m p i a : ℕ) (hp : p < m) (hi : i < p) :
    (a + (p - 1 - i))! * ∏ k ∈ range (m - p), (m - 1 - k - i + a) = (m - 1 - i + a)! := by
  have hprod : (∏ k ∈ range (m - p), (m - 1 - k - i + a)) =
      ∏ j ∈ range (m - p), (a + (p - 1 - i) + 1 + j) := by
    refine Finset.prod_bij (fun k _ ↦ m - p - 1 - k)
      (fun k hk ↦ mem_range.mpr (by rw [mem_range] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_range] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨m - p - 1 - j, mem_range.mpr (by rw [mem_range] at hj; omega),
        by rw [mem_range] at hj; omega⟩)
      (fun k hk ↦ by rw [mem_range] at hk; omega)
  rw [hprod, factorial_mul_prod_range_add,
    show a + (p - 1 - i) + (m - p) = m - 1 - i + a by omega]

private lemma prod_Ico_sub_eq_fin {m p : ℕ} (hp : p ≤ m) (f : ℕ → ℕ) :
    (∏ k ∈ Ico (m - p) m, f k) = ∏ i : Fin p, f (m - 1 - i.1) :=
  Finset.prod_bij (fun k hk ↦ ⟨m - 1 - k, by rw [mem_Ico] at hk; omega⟩) (fun _ _ ↦ mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [mem_Ico] at hk₁ hk₂; have := congrArg Fin.val h; dsimp at this; omega)
    (fun i _ ↦ ⟨m - 1 - i.1, mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by rw [mem_Ico] at hk; dsimp; congr 1; omega)

private lemma prod_range_Ico_split (m p : ℕ) (g : ℕ → ℕ → ℕ) :
    (∏ k ∈ range m, ∏ l ∈ Ico (k + 1) m, g k l) =
      (∏ k ∈ range (m - p), ∏ l ∈ Ico (k + 1) (m - p), g k l) *
        (∏ l ∈ Ico (m - p) m, ∏ k ∈ range (m - p), g k l) *
        (∏ k ∈ Ico (m - p) m, ∏ l ∈ Ico (k + 1) m, g k l) := by
  rw [range_eq_Ico, ← Finset.prod_Ico_consecutive (fun k ↦ ∏ l ∈ Ico (k + 1) m, g k l)
    (Nat.zero_le (m - p)) (Nat.sub_le m p), ← range_eq_Ico]
  have hsplit : (∏ k ∈ range (m - p), ∏ l ∈ Ico (k + 1) m, g k l) =
      (∏ k ∈ range (m - p), ∏ l ∈ Ico (k + 1) (m - p), g k l) *
        (∏ k ∈ range (m - p), ∏ l ∈ Ico (m - p) m, g k l) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk ↦ (Finset.prod_Ico_consecutive (fun l ↦ g k l)
      (by rw [mem_range] at hk; omega) (Nat.sub_le m p)).symm
  rw [hsplit, Finset.prod_comm (s := range (m - p)) (t := Ico (m - p) m)]

private lemma prod_Ico_Ico_eq_fin_pair {m p : ℕ} (hp : p ≤ m) (g : ℕ → ℕ → ℕ) :
    (∏ k ∈ Ico (m - p) m, ∏ l ∈ Ico (k + 1) m, g k l) =
      ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), g (m - 1 - j.1) (m - 1 - i.1) := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij
    (fun x hx ↦
      have h1 := mem_Ico.mp (mem_sigma.mp hx).1
      have h2 := mem_Ico.mp (mem_sigma.mp hx).2
      ⟨⟨m - 1 - x.2, by omega⟩, ⟨m - 1 - x.1, by omega⟩⟩)
    (fun x hx ↦ by
      have h1 := mem_Ico.mp (mem_sigma.mp hx).1
      have h2 := mem_Ico.mp (mem_sigma.mp hx).2
      simp only [mem_sigma, mem_univ, true_and, mem_filter]
      exact Fin.lt_def.mpr (by dsimp; omega))
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1a := mem_Ico.mp (mem_sigma.mp hx₁).1
      have h1b := mem_Ico.mp (mem_sigma.mp hx₁).2
      have h2a := mem_Ico.mp (mem_sigma.mp hx₂).1
      have h2b := mem_Ico.mp (mem_sigma.mp hx₂).2
      have h1 := congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.1.1) heq
      have h2 := congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.2.1) heq
      dsimp at h1 h2; exact Sigma.ext (by omega) (heq_of_eq (by omega)))
    (fun ⟨i, j⟩ hij ↦ by
      simp only [mem_sigma, mem_univ, true_and, mem_filter] at hij
      have hij' : i.1 < j.1 := Fin.lt_def.mp hij
      refine ⟨⟨m - 1 - j.1, m - 1 - i.1⟩, mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp only; omega,
        by dsimp only; omega⟩, mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩,
        Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))⟩)
    (fun x hx ↦ by
      have h1 := mem_Ico.mp (mem_sigma.mp hx).1
      have h2 := mem_Ico.mp (mem_sigma.mp hx).2
      dsimp; rw [show m - 1 - (m - 1 - x.1) = x.1 by omega,
        show m - 1 - (m - 1 - x.2) = x.2 by omega])

/-- **Hook-length / Frobenius determinant product formula** for a bullet diagram:
`f^bullet * ∏ i, (c_i + p - 1 - i)! = (∑ i, c_i)! * ∏_{i < j} (c_i - c_j + j - i)`. -/
theorem standardCount_bulletDiagram_mul_prod {n p : ℕ} (c : Fin p → ℕ)
    (hc : IsBulletCols n p c) :
    TauCeti.standardCount (bulletDiagram c hc) * ∏ i : Fin p, (c i + (p - 1 - i.1))! =
      (∑ i : Fin p, c i)! *
        ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), (c i - c j + j.1 - i.1) := by
  let μ := (bulletDiagram c hc).transpose
  have hspec := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (colLen_zero_transpose_bulletDiagram_le c hc)
  rw [TauCeti.standardCount_transpose, YoungDiagram.card_transpose, card_bulletDiagram] at hspec
  have hbeta : ∀ (i : ℕ) (hi : i < p), μ.betaNumber p i = c ⟨i, hi⟩ + (p - 1 - i) := fun i hi ↦ by
    rw [YoungDiagram.betaNumber_def, rowLen_transpose_bulletDiagram c hc i]; split_ifs; rfl
  have hfac : (∏ i ∈ range p, (μ.betaNumber p i) !) = ∏ i : Fin p, (c i + (p - 1 - i.1))! :=
    Finset.prod_bij (fun k hk ↦ ⟨k, mem_range.mp hk⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun i _ ↦ ⟨i.1, mem_range.mpr i.2, Fin.ext rfl⟩)
      (fun k hk ↦ by rw [hbeta k (mem_range.mp hk)])
  have hvan : (∏ k ∈ range p, ∏ l ∈ Ico (k + 1) p, (μ.betaNumber p k - μ.betaNumber p l)) =
      ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), (c i - c j + j.1 - i.1) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij
      (fun x hx ↦
        have h1 := mem_range.mp (mem_sigma.mp hx).1
        have h2 := mem_Ico.mp (mem_sigma.mp hx).2
        ⟨⟨x.1, by omega⟩, ⟨x.2, by omega⟩⟩)
      (fun x hx ↦ by
        have h2 := mem_Ico.mp (mem_sigma.mp hx).2
        simp only [mem_sigma, mem_univ, true_and, mem_filter]
        exact Fin.lt_def.mpr h2.1)
      (fun _ _ _ _ heq ↦ Sigma.ext (congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.1.1) heq)
        (heq_of_eq (congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.2.1) heq)))
      (fun ⟨i, j⟩ hij ↦ by
        simp only [mem_sigma, mem_univ, true_and, mem_filter] at hij
        exact ⟨⟨i.1, j.1⟩, mem_sigma.mpr ⟨mem_range.mpr i.2, mem_Ico.mpr ⟨hij, j.2⟩⟩,
          Sigma.ext rfl (heq_of_eq rfl)⟩)
      (fun x hx ↦ by
        have h1 := mem_range.mp (mem_sigma.mp hx).1
        have h2 := mem_Ico.mp (mem_sigma.mp hx).2
        have hanti : c ⟨x.2, h2.2⟩ ≤ c ⟨x.1, by omega⟩ :=
          hc.antitone (Fin.mk_le_mk.mpr (by omega))
        rw [hbeta x.1 (by omega), hbeta x.2 h2.2]; dsimp only; omega)
  rwa [hfac, hvan] at hspec

private lemma pivot_summand_nat {m n p : ℕ} (hp : p < m) {c : Fin p → ℕ}
    (hc : IsBulletCols n p c) :
    let S := ∑ i, c i
    let D := ∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)!)
    let V := ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), (c i - c j + j.1 - i.1)
    let C := ∏ i : Fin p, (m - 1 - i.1 + c i).choose (c i) * (n + i.1).choose (c i)
    TauCeti.standardCount (bulletDiagram c hc) * TauCeti.standardCount (circleDiagram m n c hc) *
        (m * n).choose S * D ^ 2 =
      TauCeti.standardCount (YoungDiagram.rectangle n m) * C * V ^ 2 := by
  intro S D V C
  let ν := (circleDiagram m n c hc).transpose
  let R := (YoungDiagram.rectangle n m).transpose
  have hS_le : S ≤ m * n := hc.sum_le.trans (Nat.mul_le_mul_right n hp.le)
  have hR_le : R.colLen 0 ≤ m := by
    rw [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_rectangle]; split_ifs <;> omega
  have hfb := standardCount_bulletDiagram_mul_prod c hc
  have hfc := TauCeti.standardCount_mul_prod_factorial_betaNumber ν
    (colLen_zero_transpose_circleDiagram_le m n c hc)
  have hfR := TauCeti.standardCount_mul_prod_factorial_betaNumber R hR_le
  rw [TauCeti.standardCount_transpose, YoungDiagram.card_transpose,
    card_circleDiagram m n hp.le c hc] at hfc
  rw [TauCeti.standardCount_transpose, YoungDiagram.card_transpose,
    YoungDiagram.card_rectangle, mul_comm n m] at hfR
  have hb_nu_hi : ∀ k < m - p, ν.betaNumber m k = n + m - 1 - k := fun k hk ↦ by
    rw [YoungDiagram.betaNumber_def, rowLen_transpose_circleDiagram]
    split_ifs <;> omega
  have hb_nu_lo : ∀ i : Fin p, ν.betaNumber m (m - 1 - i.1) = n - c i + i.1 := fun i ↦ by
    rw [YoungDiagram.betaNumber_def, rowLen_transpose_circleDiagram]
    split_ifs with hm hlt
    · have hce : c ⟨m - 1 - (m - 1 - i.1), hlt⟩ = c i :=
        congrArg c (Fin.ext (by have := i.2; dsimp only; omega))
      rw [hce]; have := hc.le i; omega
    · omega
    · omega
  have hb_R : ∀ k < m, R.betaNumber m k = n + m - 1 - k := fun k hk ↦ by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_transpose,
      YoungDiagram.colLen_rectangle n m k, YoungDiagram.detColProfile_of_lt hk]; omega
  let B_hi := ∏ k ∈ range (m - p), (n + m - 1 - k)!
  let F_c := ∏ i : Fin p, (c i)!; let F_p := ∏ i : Fin p, (p - 1 - i.1)!
  let F_m := ∏ i : Fin p, (m - 1 - i.1)!; let F_mc := ∏ i : Fin p, (m - 1 - i.1 + c i)!
  let F_ni := ∏ i : Fin p, (n + i.1)!; let F_nc := ∏ i : Fin p, (n - c i + i.1)!
  let V_hi := ∏ k ∈ range (m - p), ∏ l ∈ Ico (k + 1) (m - p),
    (R.betaNumber m k - R.betaNumber m l)
  have hB_nu : (∏ k ∈ range m, (ν.betaNumber m k) !) = B_hi * F_nc := by
    rw [range_eq_Ico, ← Finset.prod_Ico_consecutive (fun k ↦ (ν.betaNumber m k)!)
      (Nat.zero_le (m - p)) (Nat.sub_le m p), ← range_eq_Ico, prod_Ico_sub_eq_fin hp.le]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun k hk ↦ by rw [hb_nu_hi k (mem_range.mp hk)])
      (Finset.prod_congr rfl fun i _ ↦ by rw [hb_nu_lo i])
  have hB_R : (∏ k ∈ range m, (R.betaNumber m k) !) = B_hi * F_ni := by
    rw [range_eq_Ico, ← Finset.prod_Ico_consecutive (fun k ↦ (R.betaNumber m k)!)
      (Nat.zero_le (m - p)) (Nat.sub_le m p), ← range_eq_Ico, prod_Ico_sub_eq_fin hp.le]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun k hk ↦ by rw [hb_R k (by rw [mem_range] at hk; omega)])
      (Finset.prod_congr rfl fun i _ ↦ by rw [hb_R (m - 1 - i.1) (by omega)]; congr 1; omega)
  have hV_R : (∏ k ∈ range m, ∏ l ∈ Ico (k + 1) m, (R.betaNumber m k - R.betaNumber m l)) =
      V_hi * F_m := by
    rw [prod_range_Ico_split m p, prod_Ico_Ico_eq_fin_pair hp.le, prod_Ico_sub_eq_fin hp.le
      (fun l ↦ ∏ k ∈ range (m - p), (R.betaNumber m k - R.betaNumber m l))]
    have hcr : (∏ i : Fin p, ∏ k ∈ range (m - p),
        (R.betaNumber m k - R.betaNumber m (m - 1 - i.1))) =
        ∏ i : Fin p, ∏ k ∈ range (m - p), (m - 1 - k - i.1) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k hk ↦ by
        rw [mem_range] at hk; rw [hb_R k (by omega), hb_R (m - 1 - i.1) (by omega)]; omega
    have hlo : (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
        (R.betaNumber m (m - 1 - j.1) - R.betaNumber m (m - 1 - i.1))) = F_p := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hfac : (p - 1 - i.1)! = ∏ j ∈ range (p - 1 - i.1), (0 + 1 + j) := by
        simpa using (factorial_mul_prod_range_add 0 (p - 1 - i.1)).symm
      rw [hfac]
      refine Finset.prod_bij (fun j _ ↦ j.1 - i.1 - 1)
        (fun j hj ↦ mem_range.mpr (by have hij := Fin.lt_def.mp (mem_filter.mp hj).2; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := Fin.lt_def.mp (mem_filter.mp hj₁).2
          have h2 := Fin.lt_def.mp (mem_filter.mp hj₂).2
          exact Fin.ext (by omega))
        (fun u hu ↦ ⟨⟨i.1 + 1 + u, by rw [mem_range] at hu; omega⟩,
          mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by dsimp only; omega)⟩,
          by dsimp only; omega⟩)
        (fun j hj ↦ by
          have hij := Fin.lt_def.mp (mem_filter.mp hj).2
          rw [hb_R (m - 1 - j.1) (by omega), hb_R (m - 1 - i.1) (by omega)]; omega)
    rw [hcr, hlo, mul_assoc]; congr 1; rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa using factorial_mul_prod_range_sub m p i.1 0 hp i.2
  have hV_nu : (∏ k ∈ range m, ∏ l ∈ Ico (k + 1) m, (ν.betaNumber m k - ν.betaNumber m l)) *
      (∏ i : Fin p, (c i + (p - 1 - i.1))!) = V_hi * F_mc * V := by
    rw [prod_range_Ico_split m p, prod_Ico_Ico_eq_fin_pair hp.le, prod_Ico_sub_eq_fin hp.le
      (fun l ↦ ∏ k ∈ range (m - p), (ν.betaNumber m k - ν.betaNumber m l))]
    have hhi : (∏ k ∈ range (m - p), ∏ l ∈ Ico (k + 1) (m - p),
        (ν.betaNumber m k - ν.betaNumber m l)) = V_hi :=
      Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr rfl fun l hl ↦ by
        have hk' := mem_range.mp hk; have hl' := mem_Ico.mp hl
        rw [hb_nu_hi k hk', hb_nu_hi l hl'.2, hb_R k (by omega), hb_R l (by omega)]
    have hcr : (∏ i : Fin p, ∏ k ∈ range (m - p),
        (ν.betaNumber m k - ν.betaNumber m (m - 1 - i.1))) =
        ∏ i : Fin p, ∏ k ∈ range (m - p), (m - 1 - k - i.1 + c i) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k hk ↦ by
        rw [mem_range] at hk; rw [hb_nu_hi k hk, hb_nu_lo i]; have := hc.le i; omega
    have hlo : (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
        (ν.betaNumber m (m - 1 - j.1) - ν.betaNumber m (m - 1 - i.1))) = V :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
        have hij := Fin.lt_def.mp (mem_filter.mp hj).2
        have hanti := hc.antitone (Fin.le_def.mpr hij.le); have := hc.le i; have := hc.le j
        rw [hb_nu_lo j, hb_nu_lo i]; omega
    have hswap : V_hi * (∏ i : Fin p, ∏ k ∈ range (m - p), (m - 1 - k - i.1 + c i)) * V *
        (∏ i : Fin p, (c i + (p - 1 - i.1))!) =
        V_hi * ((∏ i : Fin p, (c i + (p - 1 - i.1))!) *
          (∏ i : Fin p, ∏ k ∈ range (m - p), (m - 1 - k - i.1 + c i))) * V := by ring
    rw [hhi, hcr, hlo, hswap, ← Finset.prod_mul_distrib]; dsimp only [F_mc]
    rw [Finset.prod_congr rfl fun i _ ↦ factorial_mul_prod_range_sub m p i.1 (c i) hp i.2]
  have hD_eq : ∏ i : Fin p, (c i + (p - 1 - i.1))! = D * F_c := by
    dsimp [D, F_c]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))).symm
  have hCm_eq : F_mc = (∏ i : Fin p, (m - 1 - i.1 + c i).choose (c i)) * F_c * F_m := by
    dsimp [F_mc, F_c, F_m]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hch := Nat.choose_mul_factorial_mul_factorial (show c i ≤ m - 1 - i.1 + c i by omega)
    rw [show m - 1 - i.1 + c i - c i = m - 1 - i.1 by omega] at hch; exact hch.symm
  have hCn_eq : F_ni = (∏ i : Fin p, (n + i.1).choose (c i)) * F_c * F_nc := by
    dsimp [F_ni, F_c, F_nc]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hch :=
      Nat.choose_mul_factorial_mul_factorial (le_trans (hc.le i) (Nat.le_add_right n i.1))
    rw [show n + i.1 - c i = n - c i + i.1 by have := hc.le i; omega] at hch; exact hch.symm
  have hCmCn : C = (∏ i : Fin p, (m - 1 - i.1 + c i).choose (c i)) *
      (∏ i : Fin p, (n + i.1).choose (c i)) := by dsimp [C]; exact Finset.prod_mul_distrib
  have hmn_ch : (m * n).choose S * S ! * (m * n - S)! = (m * n)! :=
    Nat.choose_mul_factorial_mul_factorial hS_le
  apply Nat.mul_right_cancel (by positivity : 0 < B_hi * F_nc * F_c ^ 2 * F_m)
  calc
    TauCeti.standardCount (bulletDiagram c hc) * TauCeti.standardCount (circleDiagram m n c hc) *
        (m * n).choose S * D ^ 2 * (B_hi * F_nc * F_c ^ 2 * F_m)
      = (TauCeti.standardCount (bulletDiagram c hc) * (D * F_c)) *
          (TauCeti.standardCount (circleDiagram m n c hc) * (B_hi * F_nc)) *
          (m * n).choose S * (D * F_c) * F_m := by ring
    _ = ((m * n).choose S * S ! * (m * n - S)!) * V *
          ((∏ k ∈ range m, ∏ l ∈ Ico (k + 1) m, (ν.betaNumber m k - ν.betaNumber m l)) *
            (∏ i : Fin p, (c i + (p - 1 - i.1))!)) * F_m := by
        rw [← hD_eq, hfb, ← hB_nu, hfc]; ring
    _ = ((m * n)! * (V_hi * F_m)) *
          ((∏ i : Fin p, (m - 1 - i.1 + c i).choose (c i)) * F_c * V ^ 2) * F_m := by
        rw [hmn_ch, hV_nu, hCm_eq]; ring
    _ = TauCeti.standardCount (YoungDiagram.rectangle n m) * C * V ^ 2 *
          (B_hi * F_nc * F_c ^ 2 * F_m) := by
        rw [← hV_R, ← hfR, hB_R, hCn_eq, hCmCn]; ring

/-- **Unified hook-length ratio** for a bullet profile `c : Fin p → ℕ` inside `(m^n)` over any
characteristic-zero field `K`. -/
theorem pivot_summand_ratio {K : Type*} [Field K] [CharZero K] {m n a p : ℕ}
    (hp : p < m) (_hn : 1 ≤ n) (_ha : 1 ≤ a) {c : Fin p → ℕ} (hc : IsBulletCols n p c) :
    let S := ∑ i, c i
    ((a + S - 1).choose S : K) * (TauCeti.standardCount (bulletDiagram c hc) : K) *
      (TauCeti.standardCount (circleDiagram m n c hc) : K) /
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) =
        ((a + S - 1).choose S : K) / ((m * n).choose S : K) *
          (∏ i : Fin p, ((m - 1 - i.1 + c i).choose (c i) : K) * ((n + i.1).choose (c i) : K)) *
          ((∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
            ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) /
            (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K))) ^ 2 := by
  intro S
  have hS_le : S ≤ m * n := hc.sum_le.trans (Nat.mul_le_mul_right n hp.le)
  have hfR_ne : (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero _)
  have hch_ne : ((m * n).choose S : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hS_le))
  have hD_ne : (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hD_cast : (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K)) =
      ((∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)!) : ℕ) : K) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_right (c i) (p - 1 - i.1)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c i)))).symm
  have hV_cast : (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
      ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) =
      ((∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), (c i - c j + j.1 - i.1) : ℕ) : K) := by
    push_cast; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    rw [mem_filter] at hj
    have hanti : c j ≤ c i := hc.antitone hj.2.le
    have hij : i.1 ≤ c i - c j + j.1 := le_trans hj.2.le (Nat.le_add_left _ _)
    rw [Nat.cast_sub hij, Nat.cast_add, Nat.cast_sub hanti]
  have hcast : (TauCeti.standardCount (bulletDiagram c hc) : K) *
      (TauCeti.standardCount (circleDiagram m n c hc) : K) * ((m * n).choose S : K) *
      (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K)) ^ 2 =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
      (∏ i : Fin p, ((m - 1 - i.1 + c i).choose (c i) : K) * ((n + i.1).choose (c i) : K)) *
      (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
        ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) ^ 2 := by
    rw [hD_cast, hV_cast]; exact_mod_cast pivot_summand_nat hp hc
  field_simp [hfR_ne, hch_ne, hD_ne]
  linear_combination ((a + S - 1).choose S : K) * hcast

end HookLengthRatio

/-! ### 2. Binomial-to-Pochhammer Conversion Lemmas -/

section PochhammerConversions

/-- For `1 ≤ a`, `binom(t + a - 1, t) = (a)_t / t!` over any characteristic-zero field `K`. -/
theorem choose_add_sub_one_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    ((t + a - 1).choose t : K) = (ascPochhammer K t).eval (a : K) / (t ! : K) := by
  rw [pochhammer_eq_choose_mul_factorial ha t, show a + t - 1 = t + a - 1 by omega]
  have ht : (t ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  field_simp [ht]

/-- `binom(N, t) = (-1)^t * (-N)_t / t!` over any characteristic-zero field `K`. -/
theorem choose_nat_eq_neg_ascPochhammer {K : Type*} [Field K] [CharZero K] (N t : ℕ) :
    (N.choose t : K) = (-1 : K) ^ t * (ascPochhammer K t).eval (-(N : K)) / (t ! : K) := by
  have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) N t
  have hsq : (-1 : K) ^ t * (-1 : K) ^ t = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (N.choose t : K) = (-1 : K) ^ t * ((-1 : K) ^ t * (N.choose t : K)) := by
      rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : K) ^ t * ((ascPochhammer K t).eval (-(N : K)) / (t ! : K)) := by rw [← h]
    _ = (-1 : K) ^ t * (ascPochhammer K t).eval (-(N : K)) / (t ! : K) := by ring

/-- `binom(N + t, t) = (N + 1)_t / t!` over any characteristic-zero field `K`. -/
theorem choose_add_eq_ascPochhammer {K : Type*} [Field K] [CharZero K] (N t : ℕ) :
    ((N + t).choose t : K) = (ascPochhammer K t).eval ((N + 1 : ℕ) : K) / (t ! : K) := by
  simpa [show t + (N + 1) - 1 = N + t by omega] using
    choose_add_sub_one_eq_ascPochhammer (K := K) (a := N + 1) (by omega) t

/-- Additive splitting of `(-N)_{t + v}` when `t + v ≤ N`. -/
theorem ascPochhammer_neg_natCast_add {K : Type*} [CommRing K] {N t v : ℕ} (htv : t + v ≤ N) :
    (ascPochhammer K (t + v)).eval (-(N : K)) =
      (ascPochhammer K t).eval (-(N : K)) *
        (ascPochhammer K v).eval (-((N - t : ℕ) : K)) := by
  rw [Hypergeometric.ascPochhammer_eval_add, Nat.cast_sub (by omega)]; congr 2; ring

/-- Additive splitting of `(a)_{t + v}` for `a : ℕ`. -/
theorem ascPochhammer_add_natCast_add {K : Type*} [CommSemiring K] (a t v : ℕ) :
    (ascPochhammer K (t + v)).eval (a : K) =
      (ascPochhammer K t).eval (a : K) * (ascPochhammer K v).eval ((a + t : ℕ) : K) := by
  rw [Hypergeometric.ascPochhammer_eval_add, Nat.cast_add]

/-- Ratio `(t - w + r) / (t + r) = (-t - r + 1)_w / (-t - r)_w` for `w ≤ t` and `1 ≤ r`. -/
theorem sub_add_div_eq_neg_ascPochhammer {K : Type*} [Field K] [CharZero K]
    {t w r : ℕ} (hw : w ≤ t) (hr : 1 ≤ r) :
    ((t - w + r : ℕ) : K) / ((t + r : ℕ) : K) =
      (ascPochhammer K w).eval (-(t : K) - (r : K) + 1) /
        (ascPochhammer K w).eval (-(t : K) - (r : K)) := by
  have htr : ((t + r : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : (ascPochhammer K w).eval (-(t : K) - (r : K)) ≠ 0 := by
    have hdiv := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) (t + r) w
    have hneg : -((t + r : ℕ) : K) = -(t : K) - (r : K) := by rw [Nat.cast_add]; ring
    rw [hneg] at hdiv
    have hrhs : (-1 : K) ^ w * ((t + r).choose w : K) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))
    intro h0; rw [h0, zero_div] at hdiv; exact hrhs hdiv.symm
  have hleft := Hypergeometric.ascPochhammer_eval_succ_left (R := K) w (-(t : K) - (r : K))
  have hright : (ascPochhammer K (w + 1)).eval (-(t : K) - (r : K)) =
      (ascPochhammer K w).eval (-(t : K) - (r : K)) * (-(t : K) - (r : K) + w) := by
    rw [ascPochhammer_succ_eval]
  have heq : (-(t : K) - (r : K)) * (ascPochhammer K w).eval (-(t : K) - (r : K) + 1) =
      (ascPochhammer K w).eval (-(t : K) - (r : K)) * (-(t : K) - (r : K) + w) :=
    hleft.symm.trans hright
  have hnum : ((t - w + r : ℕ) : K) = -(-(t : K) - (r : K) + w) := by
    rw [Nat.cast_add, Nat.cast_sub hw]; ring
  have hden : ((t + r : ℕ) : K) = -(-(t : K) - (r : K)) := by rw [Nat.cast_add]; ring
  have hneg_ne : -(t : K) - (r : K) ≠ 0 := by
    intro h0; apply htr; rw [hden, h0, neg_zero]
  rw [hnum, hden]; field_simp [hneg_ne, hne]; linear_combination -heq

end PochhammerConversions

/-! ### 3. Unified Pochhammer-Product Form of the Pivot Summand -/

section UnifiedPochhammerProduct

private lemma sum_filter_lt_castSucc {p : ℕ} (f : Fin (p + 1) → ℕ) (i : Fin p) :
    ∑ j ∈ Finset.univ.filter (· < i.castSucc), f j =
      ∑ j ∈ Finset.univ.filter (· < i), f j.castSucc :=
  Finset.sum_bij (fun j hj ↦ ⟨j.1, lt_trans (Fin.lt_def.mp (mem_filter.mp hj).2) i.2⟩)
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (Fin.lt_def.mp (mem_filter.mp hj).2)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j hj ↦ ⟨j.castSucc, mem_filter.mpr ⟨mem_univ _,
      Fin.lt_def.mpr (Fin.lt_def.mp (mem_filter.mp hj).2)⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_filter_lt_last {p : ℕ} (f : Fin (p + 1) → ℕ) :
    ∑ j ∈ Finset.univ.filter (· < Fin.last p), f j = ∑ j : Fin p, f j.castSucc :=
  Finset.sum_bij (fun j hj ↦ ⟨j.1, Fin.lt_def.mp (mem_filter.mp hj).2⟩)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j _ ↦ ⟨j.castSucc, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr j.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma ascPochhammer_eval_add_sum {K : Type*} [CommSemiring K] :
    ∀ {p : ℕ} (a : ℕ) (f : Fin p → ℕ),
      (ascPochhammer K (∑ i : Fin p, f i)).eval (a : K) =
        ∏ i : Fin p, (ascPochhammer K (f i)).eval
          ((a + ∑ j ∈ Finset.univ.filter (· < i), f j : ℕ) : K)
  | 0, a, f => by simp
  | p + 1, a, f => by
    rw [Fin.sum_univ_castSucc, ascPochhammer_add_natCast_add,
      ascPochhammer_eval_add_sum a (fun i ↦ f i.castSucc), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [sum_filter_lt_castSucc]
    · rw [sum_filter_lt_last]

private lemma ascPochhammer_eval_neg_natCast_sum {K : Type*} [CommRing K] :
    ∀ {p N : ℕ} (f : Fin p → ℕ), ∑ i : Fin p, f i ≤ N →
      (ascPochhammer K (∑ i : Fin p, f i)).eval (-(N : K)) =
        ∏ i : Fin p, (ascPochhammer K (f i)).eval
          (-((N - ∑ j ∈ Finset.univ.filter (· < i), f j : ℕ) : K))
  | 0, N, f, _ => by simp
  | p + 1, N, f, hN => by
    have hN' : ∑ i : Fin p, f i.castSucc + f (Fin.last p) ≤ N := by
      simpa [Fin.sum_univ_castSucc] using hN
    rw [Fin.sum_univ_castSucc, ascPochhammer_neg_natCast_add hN',
      ascPochhammer_eval_neg_natCast_sum (fun i ↦ f i.castSucc)
        (le_trans (Nat.le_add_right _ _) hN'), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [sum_filter_lt_castSucc]
    · rw [sum_filter_lt_last]

private lemma factorial_div_factorial_eq_prod_lt {p : ℕ} (c : Fin p → ℕ) :
    (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)!)) =
      ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), (c i + (j.1 - i.1)) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmul : (c i)! * ∏ j ∈ Finset.univ.filter (i < ·), (c i + (j.1 - i.1)) =
      (c i + (p - 1 - i.1))! := by
    have hprod : (∏ j ∈ Finset.univ.filter (i < ·), (c i + (j.1 - i.1))) =
        ∏ r ∈ range (p - 1 - i.1), (c i + 1 + r) :=
      Finset.prod_bij (fun j _ ↦ j.1 - i.1 - 1)
        (fun j hj ↦ mem_range.mpr (by have hij := Fin.lt_def.mp (mem_filter.mp hj).2; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := Fin.lt_def.mp (mem_filter.mp hj₁).2
          have h2 := Fin.lt_def.mp (mem_filter.mp hj₂).2
          exact Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨i.1 + 1 + r, by rw [mem_range] at hr; omega⟩,
          mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, by dsimp; omega⟩)
        (fun j hj ↦ by have hij := Fin.lt_def.mp (mem_filter.mp hj).2; omega)
    rw [hprod, factorial_mul_prod_range_add]
  exact Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _) hmul.symm

private lemma prod_lt_swap {p : ℕ} {M : Type*} [CommMonoid M] (g : Fin p → Fin p → M) :
    (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), g i j) =
      ∏ j : Fin p, ∏ i ∈ Finset.univ.filter (· < j), g i j := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  exact Finset.prod_bij (fun x _ ↦ ⟨x.2, x.1⟩)
    (fun x hx ↦ mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hx).2).2⟩⟩)
    (fun x₁ _ x₂ _ h ↦ by
      have h1 := congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.1) h
      have h2 := congrArg (fun z : Σ _ : Fin p, Fin p ↦ z.2) h
      exact Sigma.ext h2 (heq_of_eq h1))
    (fun y hy ↦ ⟨⟨y.2, y.1⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hy).2).2⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma neg_ascPochhammer_mul_ne_zero {K : Type*} [Field K] [CharZero K]
    {N k : ℕ} (hk : k ≤ N) : (ascPochhammer K k).eval (-(N : K)) ≠ 0 := by
  have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) N k
  have hrhs : (-1 : K) ^ k * (N.choose k : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  intro h0; rw [h0, zero_div] at h; exact hrhs h.symm

/-- **Unified Pochhammer-product decomposition** of the pivot-cell summand for any bullet
profile `c : Fin p → ℕ` inside `(m^n)` (`p < m`, `1 ≤ n`, `1 ≤ a`) over any characteristic-zero
field `K`. -/
theorem pivot_summand_eq_prod {K : Type*} [Field K] [CharZero K] {m n a p : ℕ}
    (hp : p < m) (hn : 1 ≤ n) (ha : 1 ≤ a) {c : Fin p → ℕ} (hc : IsBulletCols n p c) :
    let S := ∑ i, c i
    ((a + S - 1).choose S : K) * (TauCeti.standardCount (bulletDiagram c hc) : K) *
      (TauCeti.standardCount (circleDiagram m n c hc) : K) /
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) =
        ∏ i : Fin p,
          (((ascPochhammer K (c i)).eval
              ((a + ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K) *
            (ascPochhammer K (c i)).eval ((m - i.1 : ℕ) : K) *
            (ascPochhammer K (c i)).eval (-((n + i.1 : ℕ) : K)) *
            ∏ j ∈ Finset.univ.filter (· < i),
              ((ascPochhammer K (c i)).eval (-(c j : K) - ((i.1 - j.1 - 1 : ℕ) : K))) ^ 2) /
          (((c i)! : K) ^ 2 *
            (ascPochhammer K (c i)).eval
              (-((m * n - ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K)) *
            ∏ j ∈ Finset.univ.filter (· < i),
              ((ascPochhammer K (c i)).eval (-(c j : K) - ((i.1 - j.1 : ℕ) : K))) ^ 2)) := by
  intro S
  have hS_le : S ≤ m * n := hc.sum_le.trans (Nat.mul_le_mul_right n hp.le)
  have hpref_le : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), c j + c i ≤ S := fun i ↦ by
    have hnot : i ∉ Finset.univ.filter (· < i) := by simp
    have hle := Finset.sum_le_univ_sum_of_nonneg (f := c)
      (s := insert i (Finset.univ.filter (· < i))) (fun _ ↦ Nat.zero_le _)
    rw [Finset.sum_insert hnot] at hle; exact le_trans (by omega) hle
  have hSf_ne : (S ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero S)
  have hsign_S : (-1 : K) ^ S = ∏ i : Fin p, (-1 : K) ^ (c i) := by
    change (-1 : K) ^ (∑ i : Fin p, c i) = _; rw [Finset.prod_pow_eq_pow_sum]
  have hpref_choose : ((a + S - 1).choose S : K) / ((m * n).choose S : K) =
      ∏ i : Fin p,
        ((ascPochhammer K (c i)).eval ((a + ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K) /
          ((-1 : K) ^ (c i) * (ascPochhammer K (c i)).eval
            (-((m * n - ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K)))) := by
    rw [show a + S - 1 = S + a - 1 by omega, choose_add_sub_one_eq_ascPochhammer ha S,
      choose_nat_eq_neg_ascPochhammer (m * n) S, div_div_div_cancel_right₀ hSf_ne,
      ascPochhammer_eval_add_sum a c, ascPochhammer_eval_neg_natCast_sum c hS_le, hsign_S,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  have hC_poch : (∏ i : Fin p,
        ((m - 1 - i.1 + c i).choose (c i) : K) * ((n + i.1).choose (c i) : K)) =
      ∏ i : Fin p,
        ((ascPochhammer K (c i)).eval ((m - i.1 : ℕ) : K) *
          ((-1 : K) ^ (c i) * (ascPochhammer K (c i)).eval (-((n + i.1 : ℕ) : K))) /
          ((c i)! : K) ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [choose_add_eq_ascPochhammer (m - 1 - i.1) (c i),
      choose_nat_eq_neg_ascPochhammer (n + i.1) (c i), show m - 1 - i.1 + 1 = m - i.1 by omega]
    ring
  have hVD : ((∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
        ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) /
      (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K))) =
      ∏ j : Fin p, ∏ i ∈ Finset.univ.filter (· < j),
        ((ascPochhammer K (c j)).eval (-(c i : K) - ((j.1 - i.1 - 1 : ℕ) : K)) /
          (ascPochhammer K (c j)).eval (-(c i : K) - ((j.1 - i.1 : ℕ) : K))) := by
    have hD_nat : (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K)) =
        ∏ j : Fin p, ∏ i ∈ Finset.univ.filter (· < j), ((c i + (j.1 - i.1) : ℕ) : K) := by
      have hcast : (∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)! : K)) =
          ((∏ i : Fin p, ((c i + (p - 1 - i.1))! / (c i)!) : ℕ) : K) := by
        rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
      rw [hcast, factorial_div_factorial_eq_prod_lt c, prod_lt_swap]; push_cast; rfl
    have hV_nat : (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
          ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) =
        ∏ j : Fin p, ∏ i ∈ Finset.univ.filter (· < j), ((c i - c j + (j.1 - i.1) : ℕ) : K) := by
      have h1 : (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·),
            ((c i : K) - (c j : K) + (j.1 : K) - (i.1 : K))) =
          ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (i < ·), ((c i - c j + (j.1 - i.1) : ℕ) : K) := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
        have hij := Fin.lt_def.mp (mem_filter.mp hj).2
        have hanti := hc.antitone hij.le
        rw [Nat.cast_add, Nat.cast_sub hanti, Nat.cast_sub hij.le]; ring
      rw [h1, prod_lt_swap]
    rw [hV_nat, hD_nat, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij := Fin.lt_def.mp (mem_filter.mp hi).2
    have hsub := sub_add_div_eq_neg_ascPochhammer (K := K)
      (hc.antitone hij.le) (show 1 ≤ j.1 - i.1 by omega)
    have hrew : -(c i : K) - ((j.1 - i.1 : ℕ) : K) + 1 =
        -(c i : K) - ((j.1 - i.1 - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (show 1 ≤ j.1 - i.1 by omega)]; ring
    rw [hsub, hrew]
  rw [pivot_summand_ratio hp hn ha hc, hpref_choose, hC_poch, hVD, ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hden1 : ((-1 : K) ^ (c i) * (ascPochhammer K (c i)).eval
      (-((m * n - ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (neg_ascPochhammer_mul_ne_zero (by have := hpref_le i; omega))
  have hden2 : ((c i)! : K) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hden3 : (∏ j ∈ Finset.univ.filter (· < i),
      ((ascPochhammer K (c i)).eval (-(c j : K) - ((i.1 - j.1 : ℕ) : K))) ^ 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj
    have hij := Fin.lt_def.mp (mem_filter.mp hj).2
    have hne := neg_ascPochhammer_mul_ne_zero (K := K)
      (N := c j + (i.1 - j.1)) (k := c i) (le_trans (hc.antitone hij.le) (Nat.le_add_right _ _))
    rw [Nat.cast_add] at hne
    have hneg : -((c j : K) + ((i.1 - j.1 : ℕ) : K)) = -(c j : K) - ((i.1 - j.1 : ℕ) : K) := by
      ring
    exact pow_ne_zero _ (hneg ▸ hne)
  have hsign : (-1 : K) ^ (c i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden4 : (ascPochhammer K (c i)).eval
      (-((m * n - ∑ j ∈ Finset.univ.filter (· < i), c j : ℕ) : K)) ≠ 0 :=
    right_ne_zero_of_mul hden1
  simp only [div_pow, Finset.prod_div_distrib]
  field_simp [hden1, hden2, hden3, hsign, hden4]

/-- Reindexing a sum over `{j : Fin p // j < i}` to `Fin i.1`. -/
theorem sum_filter_lt_eq_fin {p : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin p)
    (f : Fin p → M) :
    ∑ j ∈ Finset.univ.filter (· < i), f j =
      ∑ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩ :=
  Finset.sum_bij (fun j hj ↦ ⟨j.1, Fin.lt_def.mp (mem_filter.mp hj).2⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 i.2⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr j.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Reindexing a product over `{j : Fin p // j < i}` to `Fin i.1`. -/
theorem prod_filter_lt_eq_fin {p : ℕ} {M : Type*} [CommMonoid M] (i : Fin p)
    (f : Fin p → M) :
    ∏ j ∈ Finset.univ.filter (· < i), f j =
      ∏ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩ :=
  Finset.prod_bij (fun j hj ↦ ⟨j.1, Fin.lt_def.mp (mem_filter.mp hj).2⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 i.2⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr j.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma isBulletCols_cons {M p : ℕ} (m₀ : Fin (M + 1))
    {c' : Fin p → ℕ} (hc' : IsBulletCols m₀.1 p c') :
    IsBulletCols M (p + 1) (Fin.cons m₀.1 c') := by
  refine (isBulletCols_iff _ _ _).mpr ⟨?_, ?_⟩
  · intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ b' => exact hc'.le b'
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd (Fin.le_def.mp hab) (by dsimp; omega)
      | succ b' => exact hc'.antitone (Fin.succ_le_succ_iff.mp hab)
  · intro i
    cases i using Fin.cases with
    | zero => exact Nat.lt_succ_iff.mp m₀.2
    | succ j => exact (hc'.le j).trans (Nat.lt_succ_iff.mp m₀.2)

private def bulletColsSigmaEquiv (M p : ℕ) :
    {c : Fin (p + 1) → ℕ // IsBulletCols M (p + 1) c} ≃
      Σ m₀ : Fin (M + 1), {c' : Fin p → ℕ // IsBulletCols m₀.1 p c'} where
  toFun c :=
    ⟨⟨c.1 0, Nat.lt_succ_of_le (c.2.le 0)⟩,
      ⟨Fin.tail c.1, (isBulletCols_iff _ _ _).mpr
        ⟨fun _ _ hab ↦ c.2.antitone (Fin.succ_le_succ_iff.mpr hab),
         fun j ↦ c.2.antitone (Fin.zero_le j.succ)⟩⟩⟩
  invFun x := ⟨Fin.cons x.1.1 x.2.1, isBulletCols_cons x.1 x.2.2⟩
  left_inv c := Subtype.ext (Fin.cons_self_tail c.1)
  right_inv x := by
    rcases x with ⟨⟨m₀, hm₀⟩, ⟨c', hc'⟩⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp)]
    simp

/-- Nested terminating multiple hypergeometric sum expressed directly as a sum over all
bullet column-height profiles `c : {c : Fin p → ℕ // IsBulletCols M p c}`. -/
theorem termMultipleHypergeom_eq_sum_subtype {K : Type*} [Field K] :
    ∀ {p : ℕ} (M : ℕ) (x y : Fin p → ℕ)
      (a : (i : Fin p) → (Fin i → ℕ) → Fin (x i) → K)
      (b : (i : Fin p) → (Fin i → ℕ) → Fin (y i) → K)
      (z : Fin p → K),
      termMultipleHypergeom M x y a b z =
        ∑ c : {c : Fin p → ℕ // IsBulletCols M p c},
          ∏ i : Fin p,
            Hypergeometric.generalizedCoeff
              (a i fun j ↦ c.1 ⟨j.1, lt_trans j.2 i.2⟩)
              (b i fun j ↦ c.1 ⟨j.1, lt_trans j.2 i.2⟩)
              (z i) (c.1 i)
  | 0, M, x, y, a, b, z => by
    have : Unique {c : Fin 0 → ℕ // IsBulletCols M 0 c} :=
      { default := ⟨Fin.elim0, (isBulletCols_iff _ _ _).mpr
          ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩
        uniq c := Subtype.ext (funext fun j ↦ Fin.elim0 j) }
    rw [termMultipleHypergeom_zero, Fintype.sum_unique, Fin.prod_univ_zero]
  | p + 1, M, x, y, a, b, z => by
    rw [termMultipleHypergeom_succ]
    have hih : ∀ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          termMultipleHypergeom m₀ (Fin.tail x) (Fin.tail y)
            (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
            (fun j ms ↦ b j.succ (Fin.cons m₀ ms)) (Fin.tail z) =
        ∑ c' : {c' : Fin p → ℕ // IsBulletCols m₀ p c'},
          Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
            ∏ j : Fin p,
              Hypergeometric.generalizedCoeff
                (a j.succ (Fin.cons m₀ fun k ↦ c'.1 ⟨k.1, lt_trans k.2 j.2⟩))
                (b j.succ (Fin.cons m₀ fun k ↦ c'.1 ⟨k.1, lt_trans k.2 j.2⟩))
                (z j.succ) (c'.1 j) := fun m₀ _ ↦ by
      have hrec := termMultipleHypergeom_eq_sum_subtype m₀ (Fin.tail x) (Fin.tail y)
        (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
        (fun j ms ↦ b j.succ (Fin.cons m₀ ms)) (Fin.tail z)
      rw [hrec, Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl hih, ← Fin.sum_univ_eq_sum_range
      (fun m₀ ↦ ∑ c' : {c' : Fin p → ℕ // IsBulletCols m₀ p c'}, _)]
    symm
    refine (Fintype.sum_equiv (bulletColsSigmaEquiv M p) _
      (fun q ↦ Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) q.1.1 *
        ∏ j : Fin p,
          Hypergeometric.generalizedCoeff
            (a j.succ (Fin.cons q.1.1 fun k ↦ q.2.1 ⟨k.1, lt_trans k.2 j.2⟩))
            (b j.succ (Fin.cons q.1.1 fun k ↦ q.2.1 ⟨k.1, lt_trans k.2 j.2⟩))
            (z j.succ) (q.2.1 j)) fun c ↦ ?_).trans (Fintype.sum_sigma _)
    dsimp only [bulletColsSigmaEquiv]
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
    · have ha0 : (a 0 fun k ↦ c.1 ⟨k.1, lt_trans k.2 (0 : Fin (p + 1)).2⟩) = a 0 Fin.elim0 := by
        congr 1; exact funext fun k ↦ absurd k.2 (by simp)
      have hb0 : (b 0 fun k ↦ c.1 ⟨k.1, lt_trans k.2 (0 : Fin (p + 1)).2⟩) = b 0 Fin.elim0 := by
        congr 1; exact funext fun k ↦ absurd k.2 (by simp)
      rw [ha0, hb0]; rfl
    · have hms : (fun k : Fin j.succ.1 ↦ c.1 ⟨k.1, lt_trans k.2 j.succ.2⟩) =
          Fin.cons (c.1 0) (fun k : Fin j.1 ↦ (Fin.tail c.1) ⟨k.1, lt_trans k.2 j.2⟩) := by
        ext k
        cases k using Fin.cases with
        | zero => rfl
        | succ k' => rfl
      rw [hms]
      rfl

end UnifiedPochhammerProduct

end Papers.arxiv_2206_11901
