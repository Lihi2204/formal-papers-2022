module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04444.Defs
public import Papers.arxiv_2212_04444.CaseTwoAngles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Main Theorem: Optimality and Uniqueness of $X_N^\perp$ for Odd $N$ and $p \le \log 3 / \log 2$

This module formalizes Theorem 1.1 (`thm:main`) of `arXiv:2212.04444v1`, proved under standard
Lean axioms: the two-point inductive potential decomposition, Case II geometric normalization,
the orthogonal-pair binary classification, the sharp lower bound $(N - 1)^2 / 2$ for odd $N$ and
$0 < p \le p_{\mathrm{crit}} = \log 3 / \log 2$, uniqueness of $X_N^\perp$ for odd $N \ge 5$
(all $0 < p \le p_{\mathrm{crit}}$) and for odd $N \ge 3$ ($0 < p < p_{\mathrm{crit}}$), the
sharp boundary classification and non-uniqueness erratum at $(N, p) = (3, \log 3 / \log 2)$,
and the resulting lower bound $p_{\mathrm{crit}} \le p(N)$ with $p(3) = p_{\mathrm{crit}}$.

## Main declarations

* `Papers.arxiv_2212_04444.fp_ge_of_odd`: universal lower bound $(N - 1)^2 / 2 \le \mathrm{FP}_p$
  for odd $N$ and $0 < p \le p_{\mathrm{crit}}$.
* `Papers.arxiv_2212_04444.thm_main_minFp`: exact minimum value $(N - 1)^2 / 2$ and optimality
  of $X_N^\perp$ for odd $N \ge 1$ (in particular odd $N \ge 3$) and $0 < p \le p_{\mathrm{crit}}$.
* `Papers.arxiv_2212_04444.thm_main_unique_of_ge_five`: uniqueness of $X_N^\perp$ for odd
  $N \ge 5$ and $0 < p \le p_{\mathrm{crit}}$.
* `Papers.arxiv_2212_04444.thm_main_unique_of_lt_pCrit`: uniqueness of $X_N^\perp$ for odd
  $N \ge 3$ and $0 < p < p_{\mathrm{crit}}$.
* `Papers.arxiv_2212_04444.not_configEquiv_configHarmonic_three_configPerp_three`:
  inequivalence of $X_3^{(h)}$ and $X_3^\perp$.
* `Papers.arxiv_2212_04444.thm_main_N3_pCrit_classification`: exact minimizer classification
  at $(N, p) = (3, p_{\mathrm{crit}})$.
* `Papers.arxiv_2212_04444.errata_thm_main_N3_pCrit_nonunique`: refutation of literal
  uniqueness at $(N, p) = (3, \log 3 / \log 2)$.
* `Papers.arxiv_2212_04444.pCrit_le_pThreshold`,
  `Papers.arxiv_2212_04444.pThreshold_three_eq_pCrit`: threshold exponent lower bound
  $p_{\mathrm{crit}} \le p(N)$ and exact value $p(3) = p_{\mathrm{crit}}$.

## Source correspondence

* Theorem `\label{thm:main}` and its proof in Section 2: `fp_ge_of_odd`, `thm_main_minFp`,
  `thm_main_unique_of_ge_five`, `thm_main_unique_of_lt_pCrit`,
  `thm_main_N3_pCrit_classification`, `errata_thm_main_N3_pCrit_nonunique`.
* Odd-point threshold consequences: `pCrit_le_pThreshold`, `pThreshold_three_eq_pCrit`.

## Formalization Notes

* `errata_thm_main_N3_pCrit_nonunique`: literal uniqueness in Theorem `\label{thm:main}` at
  $(N, p) = (3, \log 3 / \log 2)$ fails because `configHarmonic 3` ($X_3^{(h)}$) is
  inequivalent to `configPerp 3` ($X_3^\perp$) yet also achieves the minimal potential $2$; the
  sharp boundary classification is `thm_main_N3_pCrit_classification`.
-/

public section

namespace Papers.arxiv_2212_04444

/-! ### Elementary `modPi`, trigonometric, and permutation helpers -/

private lemma modPi_neg (α : ℝ) :
    modPi (-α) = if modPi α = 0 then 0 else Real.pi - modPi α := by
  have hα := eq_modPi_add_floor_mul_pi α
  have hmem := modPi_mem_Ico α
  split_ifs with h0
  · have hneg : -α = 0 + ((-(⌊α / Real.pi⌋) : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    rw [hneg, modPi_add_int_mul_pi, modPi_zero]
  · have hpos : 0 < modPi α := lt_of_le_of_ne hmem.1 (Ne.symm h0)
    have hneg : -α = (Real.pi - modPi α) + ((-(⌊α / Real.pi⌋ + 1) : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    rw [hneg, modPi_add_int_mul_pi, modPi_eq_self ⟨by linarith [hmem.2], by linarith⟩]

private lemma abs_modPi_neg_sub_pi_div_two (α : ℝ) :
    |modPi (-α) - Real.pi / 2| = |modPi α - Real.pi / 2| := by
  rw [modPi_neg]
  split_ifs with h0
  · rw [h0]
  · rw [show Real.pi - modPi α - Real.pi / 2 = -(modPi α - Real.pi / 2) by ring, abs_neg]

private lemma modPi_sub_modPi (x y : ℝ) : modPi (modPi x - modPi y) = modPi (x - y) := by
  have hx := eq_modPi_add_floor_mul_pi x
  have hy := eq_modPi_add_floor_mul_pi y
  have h : modPi x - modPi y =
      (x - y) + ((⌊y / Real.pi⌋ - ⌊x / Real.pi⌋ : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith
  rw [h, modPi_add_int_mul_pi]

private lemma modPi_add_left (x y : ℝ) : modPi (modPi x + y) = modPi (x + y) := by
  have hx := eq_modPi_add_floor_mul_pi x
  have h : modPi x + y = (x + y) + ((-(⌊x / Real.pi⌋) : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith
  rw [h, modPi_add_int_mul_pi]

private lemma cos_eq_zero_iff_modPi_eq_pi_div_two (α : ℝ) :
    Real.cos α = 0 ↔ modPi α = Real.pi / 2 := by
  have hcos : |Real.cos α| = |Real.cos (modPi α)| := by
    conv_lhs => rw [eq_modPi_add_floor_mul_pi α]
    simp [Real.cos_add_int_mul_pi, abs_mul]
  have hmem := modPi_mem_Ico α
  constructor
  · intro h0
    have h0' : Real.cos (modPi α) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]
      have : |Real.cos (modPi α)| = 0 := by rw [← hcos, h0, abs_zero]
      exact abs_eq_zero.mp this
    exact Real.strictAntiOn_cos.injOn ⟨hmem.1, hmem.2.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h0'
  · intro hpi2
    have : |Real.cos α| = 0 := by rw [hcos, hpi2, Real.cos_pi_div_two, abs_zero]
    exact abs_eq_zero.mp this

private lemma abs_cos_eq_one_iff_modPi_eq_zero (α : ℝ) :
    |Real.cos α| = 1 ↔ modPi α = 0 := by
  have hcos : |Real.cos α| = |Real.cos (modPi α)| := by
    conv_lhs => rw [eq_modPi_add_floor_mul_pi α]
    simp [Real.cos_add_int_mul_pi, abs_mul]
  have hmem := modPi_mem_Ico α
  constructor
  · intro h1
    rw [hcos, abs_eq (by positivity : (0 : ℝ) ≤ 1)] at h1
    rcases h1 with hpos | hneg
    · exact Real.strictAntiOn_cos.injOn ⟨hmem.1, hmem.2.le⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (by rwa [Real.cos_zero])
    · have hpi : modPi α = Real.pi :=
        Real.strictAntiOn_cos.injOn ⟨hmem.1, hmem.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩
          (by rwa [Real.cos_pi])
      exact absurd hpi hmem.2.ne
  · intro h0
    rw [hcos, h0, Real.cos_zero, abs_one]

private lemma sq_le_rpow_of_le_one {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp0 : 0 < p) (hp2 : p ≤ 2) : x ^ (2 : ℕ) ≤ x ^ p := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · rw [Real.zero_rpow hp0.ne']; norm_num
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 hp2

private lemma one_le_abs_cos_rpow_add_abs_sin_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (α : ℝ) :
    1 ≤ |Real.cos α| ^ p + |Real.sin α| ^ p := by
  have h1 : |Real.cos α| ^ (2 : ℕ) ≤ |Real.cos α| ^ p :=
    sq_le_rpow_of_le_one (abs_nonneg _) (Real.abs_cos_le_one α) hp0 hp2
  have h2 : |Real.sin α| ^ (2 : ℕ) ≤ |Real.sin α| ^ p :=
    sq_le_rpow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one α) hp0 hp2
  have hpyth : |Real.cos α| ^ (2 : ℕ) + |Real.sin α| ^ (2 : ℕ) = 1 := by
    rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  linarith

private lemma modPi_eq_zero_or_pi_div_two_of_rpow_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {α : ℝ} (heq : |Real.cos α| ^ p + |Real.sin α| ^ p = 1) :
    modPi α = 0 ∨ modPi α = Real.pi / 2 := by
  have h1 : |Real.cos α| ^ (2 : ℕ) ≤ |Real.cos α| ^ p :=
    sq_le_rpow_of_le_one (abs_nonneg _) (Real.abs_cos_le_one α) hp0 hp2.le
  have h2 : |Real.sin α| ^ (2 : ℕ) ≤ |Real.sin α| ^ p :=
    sq_le_rpow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one α) hp0 hp2.le
  have hpyth : |Real.cos α| ^ (2 : ℕ) + |Real.sin α| ^ (2 : ℕ) = 1 := by
    rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hceq : |Real.cos α| ^ (2 : ℕ) = |Real.cos α| ^ p := by linarith
  rcases eq_or_lt_of_le (abs_nonneg (Real.cos α)) with h0 | hpos
  · right
    exact (cos_eq_zero_iff_modPi_eq_pi_div_two α).mp (abs_eq_zero.mp h0.symm)
  · rcases eq_or_lt_of_le (Real.abs_cos_le_one α) with h1' | hlt
    · left
      exact (abs_cos_eq_one_iff_modPi_eq_zero α).mp h1'
    · have hstrict : |Real.cos α| ^ (2 : ℝ) < |Real.cos α| ^ p :=
        Real.rpow_lt_rpow_of_exponent_gt hpos hlt hp2
      rw [Real.rpow_two] at hstrict
      linarith

private lemma abs_cos_sub_eq_abs_sin_of_ortho {α β γ : ℝ} (h : modPi (β - γ) = Real.pi / 2) :
    |Real.cos (α - γ)| = |Real.sin (α - β)| := by
  have hbg := eq_modPi_add_floor_mul_pi (β - γ)
  rw [h] at hbg
  have hsplit : α - γ = ((α - β) + Real.pi / 2) + (⌊(β - γ) / Real.pi⌋ : ℝ) * Real.pi := by
    linarith
  rw [hsplit, Real.cos_add_int_mul_pi, abs_mul]
  have hpow : |(-1 : ℝ) ^ ⌊(β - γ) / Real.pi⌋| = 1 := by
    rcases Int.even_or_odd ⌊(β - γ) / Real.pi⌋ with hev | hodd
    · rw [hev.neg_one_zpow, abs_one]
    · rw [hodd.neg_one_zpow, abs_neg, abs_one]
  rw [hpow, one_mul, Real.cos_add_pi_div_two, abs_neg]

/-! ### Section 1: Two-point deletion / inductive potential decomposition -/

private lemma fp_angleConfig_delete_two (p : ℝ) {m : ℕ} (θ : Fin (m + 2) → ℝ)
    {i₀ j₀ : Fin (m + 2)} (hij : i₀ ≠ j₀) :
    let S : Finset (Fin (m + 2)) := (Finset.univ.erase i₀).erase j₀
    ∃ e : Fin m ≃ S,
      fp p (angleConfig θ) =
        fp p (angleConfig (fun k : Fin m ↦ θ (e k))) +
          2 * (∑ i ∈ S, (|Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p)) +
          2 * |Real.cos (θ i₀ - θ j₀)| ^ p := by
  intro S
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hcard : S.card = m := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin m ≃ S := (S.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  let f : Fin (m + 2) → Fin (m + 2) → ℝ := fun a b ↦ |Real.cos (θ a - θ b)| ^ p
  have hsymm : ∀ a b, f a b = f b a := fun a b ↦ by
    dsimp only [f]
    rw [← neg_sub (θ b) (θ a), Real.cos_neg]
  have hS_sub :
      fp p (angleConfig (fun k : Fin m ↦ θ (e k))) =
        ∑ a ∈ S, ∑ b ∈ S.erase a, f a b := by
    rw [fp_angleConfig]
    refine Finset.sum_bij (fun k _ ↦ (e k : Fin (m + 2)))
      (fun k _ ↦ (e k).2)
      (fun k₁ _ k₂ _ h ↦ e.injective (Subtype.ext h))
      (fun a ha ↦ ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
      (fun k _ ↦ ?_)
    refine Finset.sum_bij (fun l _ ↦ (e l : Fin (m + 2))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro l hl
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.ne_of_mem_erase hl (e.injective (Subtype.ext h)), (e l).2⟩
    · intro l₁ _ l₂ _ h
      exact e.injective (Subtype.ext h)
    · intro b hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      refine ⟨e.symm ⟨b, hbS⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.ne_of_mem_erase hb (by
          have := congrArg (fun x ↦ (e x : Fin (m + 2))) h
          simpa using this), Finset.mem_univ _⟩, by simp⟩
  have houter :
      fp p (angleConfig θ) =
        (∑ b ∈ Finset.univ.erase i₀, f i₀ b) +
          (∑ b ∈ Finset.univ.erase j₀, f j₀ b) +
          ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, f a b := by
    rw [fp_angleConfig]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun a : Fin (m + 2) ↦ ∑ b ∈ Finset.univ.erase a, f a b) (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i₀)
      (fun a : Fin (m + 2) ↦ ∑ b ∈ Finset.univ.erase a, f a b) hj₀_mem
    dsimp only [S, f] at h1 h2 ⊢
    linarith
  have hi₀_row :
      ∑ b ∈ Finset.univ.erase i₀, f i₀ b = f i₀ j₀ + ∑ b ∈ S, f b i₀ := by
    rw [← Finset.add_sum_erase _ _ hj₀_mem]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ hsymm i₀ b
  have hj₀_row :
      ∑ b ∈ Finset.univ.erase j₀, f j₀ b = f i₀ j₀ + ∑ b ∈ S, f b j₀ := by
    have hi₀_mem : i₀ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    have herase : (Finset.univ.erase j₀).erase i₀ = S := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [← Finset.add_sum_erase _ _ hi₀_mem, herase, hsymm j₀ i₀]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ hsymm j₀ b
  have hS_row : ∀ a ∈ S,
      ∑ b ∈ Finset.univ.erase a, f a b = f a i₀ + f a j₀ + ∑ b ∈ S.erase a, f a b := by
    intro a ha
    have ha_ne_j₀ : a ≠ j₀ := (Finset.mem_erase.mp ha).1
    have ha_ne_i₀ : a ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have hi₀_a : i₀ ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨ha_ne_i₀.symm, Finset.mem_univ _⟩
    have hj₀_a : j₀ ∈ (Finset.univ.erase a).erase i₀ :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨ha_ne_j₀.symm, Finset.mem_univ _⟩⟩
    have herase : ((Finset.univ.erase a).erase i₀).erase j₀ = S.erase a := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [← Finset.add_sum_erase _ _ hi₀_a, ← Finset.add_sum_erase _ _ hj₀_a, herase]
    ring
  have hS_total :
      ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, f a b =
        (∑ a ∈ S, (f a i₀ + f a j₀)) + ∑ a ∈ S, ∑ b ∈ S.erase a, f a b := by
    rw [Finset.sum_congr rfl hS_row, Finset.sum_add_distrib]
  rw [houter, hi₀_row, hj₀_row, hS_total, hS_sub, Finset.sum_add_distrib]
  dsimp only [f]
  ring

/-! ### Section 2: Case II geometric normalization (`0 < ρ < π / 6`) -/

private lemma caseTwo_normalize {m : ℕ} {θ : Fin (m + 2) → ℝ}
    (hnot1 : ¬ IsCaseOneAngles θ)
    (hno_ortho : ∀ i j : Fin (m + 2), i ≠ j → modPi (θ i - θ j) ≠ Real.pi / 2) :
    ∃ (ρ : ℝ) (ψ : Fin (m + 2) → ℝ),
      ρ ∈ Set.Ioo 0 (Real.pi / 6) ∧
      ConfigEquiv (angleConfig θ) (angleConfig ψ) ∧
      ψ 0 = 0 ∧
      ψ 1 = Real.pi / 2 + ρ ∧
      ∀ k : Fin m, ψ k.succ.succ ∈ typeOneSet ρ ∪ typeTwoSet ρ := by
  classical
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  set D : Finset (Fin (m + 2) × Fin (m + 2)) :=
    Finset.univ.filter (fun q : Fin (m + 2) × Fin (m + 2) ↦ q.1 ≠ q.2)
  have hD_ne : D.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
  let distPi2 : Fin (m + 2) × Fin (m + 2) → ℝ := fun q ↦ |modPi (θ q.2 - θ q.1) - Real.pi / 2|
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := D.exists_min_image distPi2 hD_ne
  rcases q₀ with ⟨i₁, i₂⟩
  have hi₁₂ : i₁ ≠ i₂ := (Finset.mem_filter.mp hq₀_mem).2
  set ρ : ℝ := |modPi (θ i₂ - θ i₁) - Real.pi / 2|
  have hρ_pos : 0 < ρ := abs_pos.mpr (sub_ne_zero.mpr (hno_ortho i₂ i₁ hi₁₂.symm))
  have hρ_lt : ρ < Real.pi / 6 := by
    rw [isCaseOneAngles_iff] at hnot1
    push Not at hnot1
    obtain ⟨a, b, hab, hlt⟩ := hnot1
    have hba : (b, a) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
    exact (hq₀_min (b, a) hba).trans_lt hlt
  have hmin_all : ∀ a b : Fin (m + 2), a ≠ b → ρ ≤ |modPi (θ b - θ a) - Real.pi / 2| :=
    fun a b hab ↦ hq₀_min (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  -- Step 1: shift by `-θ i₁` and reflect if needed so `modPi (φ₁ i₂) = π / 2 + ρ`.
  obtain ⟨φ₁, hEq₁, hφ₁_i₁, hφ₁_i₂, hφ₁_min⟩ :
      ∃ φ₁ : Fin (m + 2) → ℝ,
        ConfigEquiv (angleConfig θ) (angleConfig φ₁) ∧
        φ₁ i₁ = 0 ∧
        modPi (φ₁ i₂) = Real.pi / 2 + ρ ∧
        ∀ a b : Fin (m + 2), a ≠ b → ρ ≤ |modPi (φ₁ b - φ₁ a) - Real.pi / 2| := by
    by_cases hge : Real.pi / 2 ≤ modPi (θ i₂ - θ i₁)
    · refine ⟨fun i ↦ θ i - θ i₁, ?_, sub_self _, ?_, fun a b hab ↦ ?_⟩
      · simpa only [sub_eq_add_neg] using angleConfig_configEquiv_of_add θ (-θ i₁)
      · have hρ_eq : ρ = modPi (θ i₂ - θ i₁) - Real.pi / 2 := abs_of_nonneg (by linarith)
        linarith
      · rw [show (θ b - θ i₁) - (θ a - θ i₁) = θ b - θ a by ring]
        exact hmin_all a b hab
    · push Not at hge
      refine ⟨fun i ↦ -(θ i - θ i₁), ?_, by simp, ?_, fun a b hab ↦ ?_⟩
      · exact configEquiv_trans
          (by simpa only [sub_eq_add_neg] using angleConfig_configEquiv_of_add θ (-θ i₁))
          (angleConfig_configEquiv_of_neg _)
      · have hne0 : modPi (θ i₂ - θ i₁) ≠ 0 := by
          intro h0
          have hρ_half : ρ = Real.pi / 2 := by
            dsimp only [ρ]
            rw [h0, zero_sub, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
          linarith [Real.pi_pos]
        rw [modPi_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
        have hρ_eq : ρ = Real.pi / 2 - modPi (θ i₂ - θ i₁) := by
          dsimp only [ρ]
          rw [abs_of_neg (by linarith)]; ring
        linarith
      · rw [show -(θ b - θ i₁) - -(θ a - θ i₁) = -(θ b - θ a) by ring,
          abs_modPi_neg_sub_pi_div_two]
        exact hmin_all a b hab
  -- Step 2: permute `(i₁, i₂) ↦ (0, 1)` and reduce modulo `π`.
  let π₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i₁
  let j_mid : Fin (m + 2) := π₁.symm i₂
  have hj_ne0 : j_mid ≠ 0 := by
    intro h0
    have : π₁ j_mid = π₁ 0 := congrArg π₁ h0
    simp only [j_mid, Equiv.apply_symm_apply, π₁, Equiv.swap_apply_left] at this
    exact hi₁₂ this.symm
  let π₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j_mid
  let π : Equiv.Perm (Fin (m + 2)) := π₂.trans π₁
  have hπ0 : π 0 = i₁ := by
    simp only [π, Equiv.trans_apply, π₂, Equiv.swap_apply_of_ne_of_ne h01 hj_ne0.symm,
      π₁, Equiv.swap_apply_left]
  have hπ1 : π 1 = i₂ := by
    simp only [π, Equiv.trans_apply, π₂, Equiv.swap_apply_left, j_mid, Equiv.apply_symm_apply]
  let φ₂ : Fin (m + 2) → ℝ := fun i ↦ modPi (φ₁ (π i))
  have hEq₂ : ConfigEquiv (angleConfig φ₁) (angleConfig φ₂) :=
    configEquiv_trans (angleConfig_configEquiv_of_perm φ₁ π) (angleConfig_configEquiv_modPi _)
  have hφ₂_0 : φ₂ 0 = 0 := by simp [φ₂, hπ0, hφ₁_i₁]
  have hφ₂_1 : φ₂ 1 = Real.pi / 2 + ρ := by simp [φ₂, hπ1, hφ₁_i₂]
  have hφ₂_min : ∀ a b : Fin (m + 2), a ≠ b → ρ ≤ |modPi (φ₂ b - φ₂ a) - Real.pi / 2| := by
    intro a b hab
    simp only [φ₂, modPi_sub_modPi]
    exact hφ₁_min (π a) (π b) (π.injective.ne hab)
  -- Step 3: map remaining zero angles (`i ≠ 0` with `φ₂ i = 0`) to `π ∈ typeOneSet ρ`.
  let ψ : Fin (m + 2) → ℝ := fun i ↦ if i = 0 then 0 else if φ₂ i = 0 then Real.pi else φ₂ i
  have hEq₃ : ConfigEquiv (angleConfig φ₂) (angleConfig ψ) := by
    refine angleConfig_configEquiv_of_modPi_eq fun i ↦ ?_
    dsimp only [ψ]
    split_ifs with hi0 hφ0
    · rw [hi0, hφ₂_0]
    · rw [hφ0, modPi_zero, modPi_pi]
    · rfl
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = Real.pi / 2 + ρ := by
    have h10 : (1 : Fin (m + 2)) ≠ 0 := h01.symm
    have hφ1_ne : φ₂ 1 ≠ 0 := by rw [hφ₂_1]; linarith [Real.pi_pos]
    dsimp only [ψ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10, ite_eq_right_iff.mpr fun h ↦ absurd h hφ1_ne,
      hφ₂_1]
  refine ⟨ρ, ψ, ⟨hρ_pos, hρ_lt⟩, configEquiv_trans (configEquiv_trans hEq₁ hEq₂) hEq₃,
    hψ0, hψ1, fun k ↦ ?_⟩
  set i : Fin (m + 2) := k.succ.succ
  have hi0 : i ≠ 0 := Fin.succ_ne_zero _
  have hi1 : i ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i] at hv
  by_cases hφi0 : φ₂ i = 0
  · left
    have hψi : ψ i = Real.pi := by simp [ψ, hi0, hφi0]
    rw [hψi]
    exact pi_mem_typeOneSet (by linarith [Real.pi_pos])
  · have hψi : ψ i = φ₂ i := by simp [ψ, hi0, hφi0]
    rw [hψi]
    have hmem : φ₂ i ∈ Set.Ico 0 Real.pi := modPi_mem_Ico _
    have hpos : 0 < φ₂ i := lt_of_le_of_ne hmem.1 (Ne.symm hφi0)
    have hmin0 := hφ₂_min 0 i hi0.symm
    rw [hφ₂_0, sub_zero, modPi_eq_self hmem] at hmin0
    rcases le_or_gt (Real.pi / 2) (φ₂ i) with hright | hleft
    · left
      rw [abs_of_nonneg (by linarith)] at hmin0
      exact mem_typeOneSet_iff.mpr ⟨by linarith, hmem.2.le⟩
    · right
      rw [abs_of_neg (by linarith)] at hmin0
      have hupper : φ₂ i ≤ Real.pi / 2 - ρ := by linarith
      have hmin1 := hφ₂_min i 1 hi1
      rw [hφ₂_1] at hmin1
      have hdiff_mem : Real.pi / 2 + ρ - φ₂ i ∈ Set.Ico 0 Real.pi :=
        ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [modPi_eq_self hdiff_mem,
        show Real.pi / 2 + ρ - φ₂ i - Real.pi / 2 = ρ - φ₂ i by ring] at hmin1
      have hlower : 2 * ρ ≤ φ₂ i := by
        by_contra hlt2
        push Not at hlt2
        rcases le_or_gt (φ₂ i) ρ with hleρ | hgtρ
        · rw [abs_of_nonneg (by linarith)] at hmin1; linarith
        · rw [abs_of_neg (by linarith)] at hmin1; linarith
      exact mem_typeTwoSet_iff.mpr ⟨hlower, hupper⟩

/-! ### Section 3: Orthogonal-pair (`ρ = 0`) binary classification -/

private lemma configEquiv_configPerp_of_binary {p : ℝ} {N : ℕ} {θ : Fin N → ℝ}
    (hp₀ : 0 < p) (hN : Odd N) (i₀ : Fin N)
    (hbin : ∀ i : Fin N, modPi (θ i - θ i₀) = 0 ∨ modPi (θ i - θ i₀) = Real.pi / 2)
    (hfp : fp p (angleConfig θ) = ((N : ℝ) - 1) ^ 2 / 2) :
    ConfigEquiv (angleConfig θ) (configPerp N) := by
  classical
  let u : Fin N → ℝ := fun i ↦ modPi (θ i - θ i₀)
  have hu : ∀ i : Fin N, u i = 0 ∨ u i = Real.pi / 2 := hbin
  let A : Finset (Fin N) := Finset.univ.filter (fun i ↦ u i = 0)
  let B : Finset (Fin N) := Finset.univ.filter (fun i ↦ u i = Real.pi / 2)
  have hpi2_ne : (0 : ℝ) ≠ Real.pi / 2 := (half_pos Real.pi_pos).ne
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun i _ h0 h2 ↦ hpi2_ne (h0.symm.trans h2)
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hu i
  have hcard_ab : A.card + B.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpair : ∀ k l : Fin N,
      |Real.cos (θ k - θ l)| ^ p = if u k = u l then 1 else 0 := fun k l ↦ by
    have hdiff : modPi (θ k - θ l) = modPi (u k - u l) := by
      rw [show θ k - θ l = (θ k - θ i₀) - (θ l - θ i₀) by ring, ← modPi_sub_modPi]
    have hWp : |Real.cos (θ k - θ l)| ^ p = Wp p (modPi (θ k - θ l)) := by
      rw [Wp_modPi, Wp_def]
    rw [hWp, hdiff]
    split_ifs with heq
    · rw [heq, sub_self, modPi_zero, Wp_zero]
    · rcases hu k with hk | hk <;> rcases hu l with hl | hl
      · exact absurd (hk.trans hl.symm) heq
      · rw [hk, hl, zero_sub, modPi_neg,
          modPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpi2_ne,
          show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Wp_pi_div_two hp₀]
      · rw [hk, hl, sub_zero, modPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
          Wp_pi_div_two hp₀]
      · exact absurd (hk.trans hl.symm) heq
  have hfp_eval : fp p (angleConfig θ) = (A.card : ℝ) ^ 2 + (B.card : ℝ) ^ 2 - (N : ℝ) := by
    rw [fp_angleConfig]
    have hrow : ∀ k : Fin N,
        (∑ l ∈ Finset.univ.erase k, |Real.cos (θ k - θ l)| ^ p) =
          (∑ l : Fin N, if u k = u l then (1 : ℝ) else 0) - 1 := fun k ↦ by
      have h1 := Finset.add_sum_erase Finset.univ (fun l ↦ |Real.cos (θ k - θ l)| ^ p)
        (Finset.mem_univ k)
      simp_rw [hpair] at h1 ⊢
      simp only [ite_true] at h1
      linarith
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hcnt : ∀ k : Fin N,
        (∑ l : Fin N, if u k = u l then (1 : ℝ) else 0) =
          if u k = 0 then (A.card : ℝ) else (B.card : ℝ) := fun k ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rcases hu k with hk | hk
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        congr 2; ext l; simp [A, hk, eq_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans hk) hpi2_ne]
        congr 2; ext l; simp [B, hk, eq_comm]
    simp_rw [hcnt]
    have hsplit : ∑ k : Fin N, (if u k = 0 then (A.card : ℝ) else (B.card : ℝ)) =
        (∑ k ∈ A, (A.card : ℝ)) + ∑ k ∈ B, (B.card : ℝ) := by
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : u k ≠ 0 := fun h0 ↦ hpi2_ne (h0.symm.trans (Finset.mem_filter.mp hk).2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hsq : ((A.card : ℝ) - (B.card : ℝ)) ^ 2 = 1 := by
    have hNr : (N : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard_ab.symm
    rw [hfp_eval] at hfp
    nlinarith
  have hab_cases : A.card = (N + 1) / 2 ∨ B.card = (N + 1) / 2 := by
    have h1 : (A.card : ℝ) - (B.card : ℝ) = 1 ∨ (A.card : ℝ) - (B.card : ℝ) = -1 :=
      sq_eq_one_iff.mp hsq
    rcases h1 with hpos | hneg
    · left
      have hA_eq : A.card = B.card + 1 := by
        exact_mod_cast (by linarith : (A.card : ℝ) = B.card + 1)
      omega
    · right
      have hB_eq : B.card = A.card + 1 := by
        exact_mod_cast (by linarith : (B.card : ℝ) = A.card + 1)
      omega
  -- Choose a shifted `modPi` angle vector `φ` with exactly `(N + 1) / 2` zeros and rest `π / 2`.
  obtain ⟨φ, hEqφ, hφ_bin, hφ_card⟩ :
      ∃ φ : Fin N → ℝ,
        ConfigEquiv (angleConfig θ) (angleConfig φ) ∧
        (∀ i : Fin N, φ i = 0 ∨ φ i = Real.pi / 2) ∧
        (Finset.univ.filter (fun i : Fin N ↦ φ i = 0)).card = (N + 1) / 2 := by
    rcases hab_cases with hA | hB
    · refine ⟨u, ?_, hu, hA⟩
      exact configEquiv_trans
        (by simpa only [sub_eq_add_neg] using angleConfig_configEquiv_of_add θ (-θ i₀))
        (angleConfig_configEquiv_modPi _)
    · let φ : Fin N → ℝ := fun i ↦ modPi (θ i + (-θ i₀ + Real.pi / 2))
      have hφ_val : ∀ i : Fin N, φ i = if u i = 0 then Real.pi / 2 else 0 := fun i ↦ by
        have hrew : θ i + (-θ i₀ + Real.pi / 2) = (θ i - θ i₀) + Real.pi / 2 := by ring
        dsimp only [φ]
        rw [hrew, ← modPi_add_left]
        change modPi (u i + Real.pi / 2) = if u i = 0 then Real.pi / 2 else 0
        rcases hu i with hi | hi
        · rw [hi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
            modPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
        · rw [hi, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpi2_ne, add_halves, modPi_pi]
      refine ⟨φ, configEquiv_trans (angleConfig_configEquiv_of_add θ (-θ i₀ + Real.pi / 2))
        (angleConfig_configEquiv_modPi _), fun i ↦ ?_, ?_⟩
      · rw [hφ_val i]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      · have hflt : Finset.univ.filter (fun i : Fin N ↦ φ i = 0) = B := by
          ext i
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hφ_val i]
          rcases hu i with hi | hi
          · rw [hi]; simp [hpi2_ne, hpi2_ne.symm]
          · rw [hi]; simp [hpi2_ne.symm]
        rw [hflt, hB]
  -- Permute `φ` to match `thetaPerp N`.
  let P : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (N + 1) / 2)
  let Q : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ φ i = 0)
  have hP_card : P.card = (N + 1) / 2 := by
    have hle : (N + 1) / 2 ≤ N := by obtain ⟨k, rfl⟩ := hN; omega
    have hbij : P.card = (Finset.range ((N + 1) / 2)).card :=
      Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hPQ : P.card = Q.card := hP_card.trans hφ_card.symm
  let Pc : Finset (Fin N) := Pᶜ
  let Qc : Finset (Fin N) := Qᶜ
  have hPQc : Pc.card = Qc.card := by
    dsimp only [Pc, Qc]
    rw [Finset.card_compl, Finset.card_compl, hPQ]
  let e₁ : P ≃ Q := Fintype.equivOfCardEq (by simp [hPQ])
  let e₂ : Pc ≃ Qc := Fintype.equivOfCardEq (by simp [hPQc])
  let π : Equiv.Perm (Fin N) :=
    { toFun := fun i ↦ if hi : i ∈ P then (e₁ ⟨i, hi⟩ : Fin N)
        else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩ : Fin N)
      invFun := fun j ↦ if hj : j ∈ Q then (e₁.symm ⟨j, hj⟩ : Fin N)
        else (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩ : Fin N)
      left_inv := fun i ↦ by
        dsimp only
        by_cases hi : i ∈ P
        · have hQ : (e₁ ⟨i, hi⟩ : Fin N) ∈ Q := (e₁ ⟨i, hi⟩).2
          rw [dite_eq_left hi, dite_eq_left hQ, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnotQ : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩ : Fin N) ∉ Q :=
            Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
          rw [dite_eq_right hi, dite_eq_right hnotQ, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j ↦ by
        dsimp only
        by_cases hj : j ∈ Q
        · have hP : (e₁.symm ⟨j, hj⟩ : Fin N) ∈ P := (e₁.symm ⟨j, hj⟩).2
          rw [dite_eq_left hj, dite_eq_left hP, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnotP : (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩ : Fin N) ∉ P :=
            Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          rw [dite_eq_right hj, dite_eq_right hnotP, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hperm_eq : (fun i : Fin N ↦ φ (π i)) = thetaPerp N := by
    funext i
    rw [thetaPerp_apply]
    by_cases hi : i ∈ P
    · have hlt : (i : ℕ) < (N + 1) / 2 := (Finset.mem_filter.mp hi).2
      have hπQ : π i ∈ Q := by
        change (if hi' : i ∈ P then (e₁ ⟨i, hi'⟩ : Fin N) else _) ∈ Q
        rw [dite_eq_left hi]
        exact (e₁ ⟨i, hi⟩).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact (Finset.mem_filter.mp hπQ).2
    · have hge : ¬ (i : ℕ) < (N + 1) / 2 := fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hπQc : π i ∈ Qc := by
        change (if hi' : i ∈ P then (e₁ ⟨i, hi'⟩ : Fin N) else _) ∈ Qc
        rw [dite_eq_right hi]
        exact (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
      have hne0 : φ (π i) ≠ 0 := fun h0 ↦
        Finset.mem_compl.mp hπQc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
      exact (hφ_bin (π i)).resolve_left hne0
  rw [configPerp_eq_angleConfig_thetaPerp, ← hperm_eq]
  exact configEquiv_trans hEqφ (angleConfig_configEquiv_of_perm φ π)

/-! ### Section 4: Inductive lower bound and equality analysis -/

private lemma fp_ge_of_odd_aux {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ pCrit) :
    ∀ k : ℕ, ∀ X : SphereConfig (2 * k + 1) 2,
      (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2 / 2 ≤ fp p X := by
  intro k
  induction k with
  | zero =>
    intro X
    have h0 : (((2 * 0 + 1 : ℕ) : ℝ) - 1) ^ 2 / 2 = 0 := by norm_num
    rw [h0]
    exact fp_nonneg p X
  | succ k ih =>
    intro X
    obtain ⟨θ, -, hX⟩ := exists_angleConfig_configEquiv X
    rw [fp_eq_of_configEquiv p hX]
    set m : ℕ := 2 * k + 1
    have hN_eq : 2 * (k + 1) + 1 = m + 2 := by omega
    by_cases hcase1 : IsCaseOneAngles θ
    · have hfp_Wp : fp p (angleConfig θ) =
          ∑ a : Fin (2 * (k + 1) + 1), ∑ b ∈ Finset.univ.erase a, Wp p (θ a - θ b) := by
        rw [fp_angleConfig]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ (Wp_def p _).symm
      rw [hfp_Wp]
      exact caseOne_sum_Wp_ge hp₀ hp ⟨k + 1, rfl⟩ hcase1
    · by_cases hortho : ∃ i₀ j₀ : Fin (2 * (k + 1) + 1),
          i₀ ≠ j₀ ∧ modPi (θ i₀ - θ j₀) = Real.pi / 2
      · obtain ⟨i₀, j₀, hij, hpi2⟩ := hortho
        obtain ⟨e, hdecomp⟩ := fp_angleConfig_delete_two p (m := m) θ hij
        rw [hdecomp]
        have hih := ih (angleConfig (fun r : Fin m ↦ θ (e r)))
        set S : Finset (Fin (m + 2)) := (Finset.univ.erase i₀).erase j₀
        have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        have hcardS : (S.card : ℝ) = m := by
          have : S.card = m := by
            dsimp only [S]
            rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
        have hterm : ∀ i ∈ S,
            (1 : ℝ) ≤ |Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p := fun i _ ↦ by
          rw [abs_cos_sub_eq_abs_sin_of_ortho hpi2]
          exact one_le_abs_cos_rpow_add_abs_sin_rpow hp₀ (hp.trans pCrit_lt_two.le) _
        have hsum_ge : (m : ℝ) ≤
            ∑ i ∈ S, (|Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p) := by
          calc
            (m : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
            _ ≤ _ := Finset.sum_le_sum hterm
        have hcross : 0 ≤ |Real.cos (θ i₀ - θ j₀)| ^ p := Real.rpow_nonneg (abs_nonneg _) p
        have hN_cast : ((2 * (k + 1) + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
          dsimp only [m]; push_cast; ring
        rw [hN_cast]
        nlinarith
      · push Not at hortho
        obtain ⟨ρ, ψ, ⟨hρ₀, hρ₁⟩, hθψ, hψ₀, hψ₁, hψ_mem⟩ :=
          caseTwo_normalize (m := m) hcase1 hortho
        rw [fp_eq_of_configEquiv p hθψ]
        obtain ⟨i₀, j₀, hij, hexcess⟩ :=
          caseTwo_exists_pair_strict_excess hp₀ hp hρ₀ hρ₁ hψ₀ hψ₁ hψ_mem
        obtain ⟨e, hdecomp⟩ := fp_angleConfig_delete_two p (m := m) ψ hij
        rw [hdecomp]
        have hih := ih (angleConfig (fun r : Fin m ↦ ψ (e r)))
        have hN_cast : ((2 * (k + 1) + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
          dsimp only [m]; push_cast; ring
        rw [hN_cast]
        nlinarith

/-- Universal lower bound for the planar $p$-frame potential with odd $N$: for
$0 < p \le \log 3 / \log 2$, odd $N$, and every $X \in S(N, 2)$,
$(N - 1)^2 / 2 \le \mathrm{FP}_{p, N, 2}(X)$. -/
theorem fp_ge_of_odd {p : ℝ} {N : ℕ} (hp₀ : 0 < p) (hp : p ≤ pCrit) (hN : Odd N)
    (X : SphereConfig N 2) : ((N : ℝ) - 1) ^ 2 / 2 ≤ fp p X := by
  obtain ⟨k, rfl⟩ := hN
  exact fp_ge_of_odd_aux hp₀ hp k X

private lemma not_caseOne_eq_imp_configPerp {p : ℝ} {N : ℕ} {θ : Fin N → ℝ}
    (hp₀ : 0 < p) (hp : p ≤ pCrit) (hN : Odd N) (hN3 : 3 ≤ N)
    (hnot1 : ¬ IsCaseOneAngles θ)
    (hfp : fp p (angleConfig θ) = ((N : ℝ) - 1) ^ 2 / 2) :
    ConfigEquiv (angleConfig θ) (configPerp N) := by
  obtain ⟨k, rfl⟩ := hN
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set m : ℕ := 2 * k' + 1
  have hm_odd : Odd m := ⟨k', rfl⟩
  by_cases hortho : ∃ i₀ j₀ : Fin (m + 2), i₀ ≠ j₀ ∧ modPi (θ i₀ - θ j₀) = Real.pi / 2
  · obtain ⟨i₀, j₀, hij, hpi2⟩ := hortho
    set S : Finset (Fin (m + 2)) := (Finset.univ.erase i₀).erase j₀
    obtain ⟨e, hdecomp⟩ := fp_angleConfig_delete_two p (m := m) θ hij
    have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have hcardS : (S.card : ℝ) = m := by
      have : S.card = m := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
        omega
      exact_mod_cast this
    have hsub_ge : ((m : ℝ) - 1) ^ 2 / 2 ≤ fp p (angleConfig (fun r : Fin m ↦ θ (e r))) :=
      fp_ge_of_odd hp₀ hp hm_odd _
    have hterm : ∀ i ∈ S,
        (1 : ℝ) ≤ |Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p := fun i _ ↦ by
      rw [abs_cos_sub_eq_abs_sin_of_ortho hpi2]
      exact one_le_abs_cos_rpow_add_abs_sin_rpow hp₀ (hp.trans pCrit_lt_two.le) _
    have hsum_ge : (m : ℝ) ≤
        ∑ i ∈ S, (|Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p) := by
      calc
        (m : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hcross : 0 ≤ |Real.cos (θ i₀ - θ j₀)| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hN_cast : ((2 * (k' + 1) + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
      dsimp only [m]; push_cast; ring
    have hsum_eq :
        ∑ i ∈ S, (|Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p) =
          ∑ _i ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
      have hfp' := hfp
      rw [hdecomp, hN_cast] at hfp'
      dsimp only [S] at hsum_ge ⊢
      nlinarith
    have hterm_eq : ∀ i ∈ S,
        |Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p = 1 := fun i hi ↦
      ((Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq.symm i hi).symm
    have hbin : ∀ i : Fin (m + 2),
        modPi (θ i - θ i₀) = 0 ∨ modPi (θ i - θ i₀) = Real.pi / 2 := fun i ↦ by
      by_cases hi0 : i = i₀
      · left; rw [hi0, sub_self, modPi_zero]
      · by_cases hj0 : i = j₀
        · right
          rw [hj0, show θ j₀ - θ i₀ = -(θ i₀ - θ j₀) by ring, modPi_neg, hpi2,
            ite_eq_right_iff.mpr fun h ↦ absurd h (half_pos Real.pi_pos).ne']
          ring
        · have hiS : i ∈ S := Finset.mem_erase.mpr
            ⟨hj0, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩⟩
          have heq := hterm_eq i hiS
          rw [abs_cos_sub_eq_abs_sin_of_ortho hpi2] at heq
          exact modPi_eq_zero_or_pi_div_two_of_rpow_sum_eq_one hp₀ (lt_of_le_of_lt hp pCrit_lt_two)
            heq
    exact configEquiv_configPerp_of_binary hp₀ ⟨k' + 1, rfl⟩ i₀ hbin hfp
  · push Not at hortho
    obtain ⟨ρ, ψ, ⟨hρ₀, hρ₁⟩, hθψ, hψ₀, hψ₁, hψ_mem⟩ :=
      caseTwo_normalize (m := m) hnot1 hortho
    obtain ⟨i₀, j₀, hij, hexcess⟩ :=
      caseTwo_exists_pair_strict_excess hp₀ hp hρ₀ hρ₁ hψ₀ hψ₁ hψ_mem
    obtain ⟨e, hdecomp⟩ := fp_angleConfig_delete_two p (m := m) ψ hij
    have hsub_ge : ((m : ℝ) - 1) ^ 2 / 2 ≤ fp p (angleConfig (fun r : Fin m ↦ ψ (e r))) :=
      fp_ge_of_odd hp₀ hp hm_odd _
    have hN_cast : ((2 * (k' + 1) + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
      dsimp only [m]; push_cast; ring
    have hfpψ : fp p (angleConfig ψ) = ((m : ℝ) + 2 - 1) ^ 2 / 2 := by
      rw [← fp_eq_of_configEquiv p hθψ, hfp, hN_cast]
    nlinarith

/-! ### Section 5: Theorem 1.1, uniqueness, and $(N, p) = (3, p_{\mathrm{crit}})$ boundary -/

/-- Theorem 1.1 (minimum value and optimality): for $0 < p \le \log 3 / \log 2$ and odd
$N \ge 1$ (in particular odd $N \ge 3$), the minimal planar $p$-frame potential is $(N - 1)^2 / 2$
and is achieved by $X_N^\perp$. -/
theorem thm_main_minFp {p : ℝ} {N : ℕ} (hp₀ : 0 < p) (hp : p ≤ pCrit) (hN : Odd N) :
    minFp p N 2 = ((N : ℝ) - 1) ^ 2 / 2 ∧ IsOptimalConfig p (configPerp N) := by
  have hval : fp p (configPerp N) = ((N : ℝ) - 1) ^ 2 / 2 := fp_configPerp_odd hp₀ hN
  have hmin : minFp p N 2 = ((N : ℝ) - 1) ^ 2 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [← hval]; exact minFp_le (configPerp N)
    · obtain ⟨X, hX⟩ := exists_fp_eq_min (d := 2) (by decide) hp₀ N
      rw [← hX]
      exact fp_ge_of_odd hp₀ hp hN X
  exact ⟨hmin, isOptimalConfig_iff.mpr (hval.trans hmin.symm)⟩

/-- Theorem 1.1 (uniqueness for odd $N \ge 5$): for $0 < p \le \log 3 / \log 2$ and odd
$N \ge 5$, $X_N^\perp$ is the unique minimizer of $\mathrm{FP}_{p, N, 2}$ up to
`ConfigEquiv`. -/
theorem thm_main_unique_of_ge_five {p : ℝ} {N : ℕ} (hp₀ : 0 < p) (hp : p ≤ pCrit)
    (hN : Odd N) (hN5 : 5 ≤ N) : IsUniqueOptimalConfig p (configPerp N) := by
  obtain ⟨hmin, hopt⟩ := thm_main_minFp hp₀ hp hN
  refine isUniqueOptimalConfig_iff.mpr ⟨hopt, fun Y hY ↦ ?_⟩
  obtain ⟨θ, -, hYθ⟩ := exists_angleConfig_configEquiv Y
  have hfpθ : fp p (angleConfig θ) = ((N : ℝ) - 1) ^ 2 / 2 := by
    rw [← fp_eq_of_configEquiv p hYθ, isOptimalConfig_iff.mp hY, hmin]
  by_cases hcase1 : IsCaseOneAngles θ
  · have hfp_Wp : fp p (angleConfig θ) =
        ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) := by
      rw [fp_angleConfig]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ (Wp_def p _).symm
    have hgt := caseOne_sum_Wp_gt_of_ge_five hp₀ hp hN hN5 hcase1
    linarith
  · exact configEquiv_trans hYθ (not_caseOne_eq_imp_configPerp hp₀ hp hN (by omega) hcase1 hfpθ)

/-- Theorem 1.1 (uniqueness for $0 < p < \log 3 / \log 2$): for $0 < p < \log 3 / \log 2$ and
odd $N \ge 3$, $X_N^\perp$ is the unique minimizer of $\mathrm{FP}_{p, N, 2}$ up to
`ConfigEquiv`. -/
theorem thm_main_unique_of_lt_pCrit {p : ℝ} {N : ℕ} (hp₀ : 0 < p) (hp : p < pCrit)
    (hN : Odd N) (hN3 : 3 ≤ N) : IsUniqueOptimalConfig p (configPerp N) := by
  obtain ⟨hmin, hopt⟩ := thm_main_minFp hp₀ hp.le hN
  refine isUniqueOptimalConfig_iff.mpr ⟨hopt, fun Y hY ↦ ?_⟩
  obtain ⟨θ, -, hYθ⟩ := exists_angleConfig_configEquiv Y
  have hfpθ : fp p (angleConfig θ) = ((N : ℝ) - 1) ^ 2 / 2 := by
    rw [← fp_eq_of_configEquiv p hYθ, isOptimalConfig_iff.mp hY, hmin]
  by_cases hcase1 : IsCaseOneAngles θ
  · have hfp_Wp : fp p (angleConfig θ) =
        ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) := by
      rw [fp_angleConfig]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ (Wp_def p _).symm
    have hgt := caseOne_sum_Wp_gt_of_lt_pCrit hp₀ hp hN hN3 hcase1
    linarith
  · exact configEquiv_trans hYθ (not_caseOne_eq_imp_configPerp hp₀ hp.le hN hN3 hcase1 hfpθ)

/-- The 3-point harmonic frame $X_3^{(h)}$ is not equivalent to $X_3^\perp$. -/
theorem not_configEquiv_configHarmonic_three_configPerp_three :
    ¬ ConfigEquiv (configHarmonic 3) (configPerp 3) := by
  intro h
  have heq := fp_eq_of_configEquiv 1 h
  rw [fp_configHarmonic_three, fp_configPerp_odd zero_lt_one (⟨1, rfl⟩ : Odd 3),
    Real.rpow_one] at heq
  norm_num at heq

private lemma configEquiv_configHarmonic_three_of_image {θ : Fin 3 → ℝ}
    (himg : Finset.image (fun i : Fin 3 ↦ modPi (θ i - θ 0)) Finset.univ =
      {0, Real.pi / 3, 2 * Real.pi / 3}) :
    ConfigEquiv (angleConfig θ) (configHarmonic 3) := by
  classical
  let u : Fin 3 → ℝ := fun i ↦ modPi (θ i - θ 0)
  let h : Fin 3 → ℝ := fun j ↦ (j : ℝ) * Real.pi / 3
  have hh_mem : ∀ j : Fin 3, h j ∈ Finset.image u Finset.univ := fun j ↦ by
    rw [himg]
    fin_cases j
    · simp [h]
    · simp [h]
    · simp [h]
  have hex : ∀ j : Fin 3, ∃ i : Fin 3, u i = h j := fun j ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hh_mem j)
    exact ⟨i, hi⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hheq : h j₁ = h j₂ := by rw [← hf j₁, ← hf j₂, hfeq]
    have hcast : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) := by
      dsimp only [h] at hheq
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    exact Fin.ext (Nat.cast_injective hcast)
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hEq₁ : ConfigEquiv (angleConfig θ) (angleConfig u) :=
    configEquiv_trans
      (by simpa only [sub_eq_add_neg] using angleConfig_configEquiv_of_add θ (-θ 0))
      (angleConfig_configEquiv_modPi _)
  have hEq₂ : ConfigEquiv (angleConfig u) (angleConfig (fun j ↦ u (π j))) :=
    angleConfig_configEquiv_of_perm u π
  have hfun : (fun j : Fin 3 ↦ u (π j)) = fun j : Fin 3 ↦ (j : ℝ) * Real.pi / ((3 : ℕ) : ℝ) := by
    funext j
    have : π j = f j := rfl
    rw [this, hf j]
    simp [h]
  rw [configHarmonic_def, ← hfun]
  exact configEquiv_trans hEq₁ hEq₂

/-- Sharp classification at the boundary $(N, p) = (3, \log 3 / \log 2)$: a 3-point planar
configuration minimizes $\mathrm{FP}_{p_{\mathrm{crit}}, 3, 2}$ if and only if it is equivalent
to $X_3^\perp$ or to the harmonic frame $X_3^{(h)}$. -/
theorem thm_main_N3_pCrit_classification (X : SphereConfig 3 2) :
    IsOptimalConfig pCrit X ↔
      ConfigEquiv X (configPerp 3) ∨ ConfigEquiv X (configHarmonic 3) := by
  obtain ⟨hmin, hopt_perp⟩ := thm_main_minFp pCrit_pos le_rfl (⟨1, rfl⟩ : Odd 3)
  have hmin2 : minFp pCrit 3 2 = 2 := by rw [hmin]; norm_num
  have hopt_harm : IsOptimalConfig pCrit (configHarmonic 3) := by
    rw [isOptimalConfig_iff, hmin2, fp_configHarmonic_three, half_rpow_pCrit]
    norm_num
  constructor
  · intro hX
    obtain ⟨θ, -, hXθ⟩ := exists_angleConfig_configEquiv X
    have hfpθ : fp pCrit (angleConfig θ) = 2 := by
      rw [← fp_eq_of_configEquiv pCrit hXθ, isOptimalConfig_iff.mp hX, hmin2]
    by_cases hcase1 : IsCaseOneAngles θ
    · right
      have hfp_Wp : fp pCrit (angleConfig θ) =
          ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l) := by
        rw [fp_angleConfig]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ (Wp_def pCrit _).symm
      have himg := (caseOne_sum_Wp_eq_iff_N3 hcase1).mp (hfp_Wp.symm.trans hfpθ)
      exact configEquiv_trans hXθ (configEquiv_configHarmonic_three_of_image himg)
    · left
      exact configEquiv_trans hXθ
        (not_caseOne_eq_imp_configPerp pCrit_pos le_rfl (⟨1, rfl⟩ : Odd 3) le_rfl hcase1
          (by rw [hfpθ]; norm_num))
  · rintro (hperp | hharm)
    · exact isOptimalConfig_of_configEquiv hopt_perp (configEquiv_symm hperp)
    · exact isOptimalConfig_of_configEquiv hopt_harm (configEquiv_symm hharm)

/-- Case 1 erratum disproof of literal uniqueness in Theorem `\label{thm:main}` at
$(N, p) = (3, \log 3 / \log 2)$: $X_3^{(h)}$ is optimal alongside $X_3^\perp$ and inequivalent
to it, so $X_3^\perp$ is not the unique optimal configuration at this boundary point. -/
theorem errata_thm_main_N3_pCrit_nonunique :
    IsOptimalConfig pCrit (configHarmonic 3) ∧
      ¬ ConfigEquiv (configHarmonic 3) (configPerp 3) ∧
      ¬ IsUniqueOptimalConfig pCrit (configPerp 3) := by
  have hopt : IsOptimalConfig pCrit (configHarmonic 3) :=
    (thm_main_N3_pCrit_classification (configHarmonic 3)).mpr (Or.inr (configEquiv_refl _))
  have hne : ¬ ConfigEquiv (configHarmonic 3) (configPerp 3) :=
    not_configEquiv_configHarmonic_three_configPerp_three
  refine ⟨hopt, hne, fun huniq ↦ hne ((isUniqueOptimalConfig_iff.mp huniq).2 _ hopt)⟩

/-! ### Section 6: Odd-point threshold exponent bounds -/

private noncomputable def tightOddAngles : (k : ℕ) → Fin (2 * k + 3) → ℝ
  | 0 => fun i : Fin 3 ↦ (i : ℝ) * Real.pi / 3
  | k + 1 => Fin.snoc (Fin.snoc (tightOddAngles k) 0) (Real.pi / 2)

private lemma tightOddAngles_double_sums (k : ℕ) :
    (∑ i : Fin (2 * k + 3), Real.cos (2 * tightOddAngles k i)) = 0 ∧
      (∑ i : Fin (2 * k + 3), Real.sin (2 * tightOddAngles k i)) = 0 := by
  induction k with
  | zero =>
    have hcos23 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
      rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hcos43 : Real.cos (2 * (2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
      rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]
    have hsin23 : Real.sin (2 * (Real.pi / 3)) = Real.sin (Real.pi / 3) := by
      rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    have hsin43 : Real.sin (2 * (2 * Real.pi / 3)) = -Real.sin (Real.pi / 3) := by
      rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi]
    constructor
    · change (∑ i : Fin 3, Real.cos (2 * ((i : ℝ) * Real.pi / 3))) = 0
      rw [Fin.sum_univ_three]
      have hv0 : ((0 : Fin 3) : ℝ) = 0 := by norm_num
      have hv1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
      have hv2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
      rw [hv0, hv1, hv2, zero_mul, zero_div, mul_zero, Real.cos_zero, one_mul, hcos23, hcos43]
      ring
    · change (∑ i : Fin 3, Real.sin (2 * ((i : ℝ) * Real.pi / 3))) = 0
      rw [Fin.sum_univ_three]
      have hv0 : ((0 : Fin 3) : ℝ) = 0 := by norm_num
      have hv1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
      have hv2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
      rw [hv0, hv1, hv2, zero_mul, zero_div, mul_zero, Real.sin_zero, one_mul, hsin23, hsin43]
      ring
  | succ k ih =>
    rcases ih with ⟨hcos, hsin⟩
    have hdef :
        tightOddAngles (k + 1) = Fin.snoc (Fin.snoc (tightOddAngles k) 0) (Real.pi / 2) := rfl
    have hlast1 : tightOddAngles (k + 1) (Fin.last ((2 * k + 3) + 1)) = Real.pi / 2 := by
      rw [hdef]
      exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    have hlast0 :
        tightOddAngles (k + 1) (Fin.castSucc (Fin.last (2 * k + 3))) = 0 := by
      rw [hdef, Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
      exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    have hprev : ∀ i : Fin (2 * k + 3),
        tightOddAngles (k + 1) (Fin.castSucc (Fin.castSucc i)) = tightOddAngles k i := fun i ↦ by
      rw [hdef, Fin.snoc_castSucc (α := fun _ ↦ ℝ), Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
    constructor
    · change (∑ i : Fin ((2 * k + 3) + 1 + 1), Real.cos (2 * tightOddAngles (k + 1) i)) = 0
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp_rw [hprev, hlast0, hlast1]
      rw [hcos, mul_zero, Real.cos_zero, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
      ring
    · change (∑ i : Fin ((2 * k + 3) + 1 + 1), Real.sin (2 * tightOddAngles (k + 1) i)) = 0
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp_rw [hprev, hlast0, hlast1]
      rw [hsin, mul_zero, Real.sin_zero, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
      ring

private lemma fp_two_tightOddAngles (k : ℕ) :
    fp 2 (angleConfig (tightOddAngles k)) =
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 2 * ((2 * k + 3 : ℕ) : ℝ)) / 2 := by
  obtain ⟨hcos0, hsin0⟩ := tightOddAngles_double_sums k
  have hcos_sq : ∀ a b : ℝ,
      |Real.cos (a - b)| ^ (2 : ℝ) =
        (1 + Real.cos (2 * a) * Real.cos (2 * b) + Real.sin (2 * a) * Real.sin (2 * b)) / 2 := by
    intro a b
    rw [Real.rpow_two, sq_abs]
    have hsub := Real.cos_sub (2 * a) (2 * b)
    have h2 : Real.cos (2 * a - 2 * b) = 2 * (Real.cos (a - b)) ^ 2 - 1 := by
      rw [show 2 * a - 2 * b = 2 * (a - b) by ring, Real.cos_two_mul]
    linarith
  have hinner : ∀ i : Fin (2 * k + 3),
      (∑ j : Fin (2 * k + 3),
        |Real.cos (tightOddAngles k i - tightOddAngles k j)| ^ (2 : ℝ)) =
      ((2 * k + 3 : ℕ) : ℝ) / 2 := fun i ↦ by
    simp_rw [hcos_sq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hcos0, hsin0,
      mul_zero, add_zero]
  have hfull :
      (∑ i : Fin (2 * k + 3), ∑ j : Fin (2 * k + 3),
        |Real.cos (tightOddAngles k i - tightOddAngles k j)| ^ (2 : ℝ)) =
      ((2 * k + 3 : ℕ) : ℝ) ^ 2 / 2 := by
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiag : ∀ i : Fin (2 * k + 3),
      (∑ j ∈ Finset.univ.erase i,
        |Real.cos (tightOddAngles k i - tightOddAngles k j)| ^ (2 : ℝ)) =
      (∑ j : Fin (2 * k + 3),
        |Real.cos (tightOddAngles k i - tightOddAngles k j)| ^ (2 : ℝ)) - 1 := fun i ↦ by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (2 * k + 3) ↦
        |Real.cos (tightOddAngles k i - tightOddAngles k j)| ^ (2 : ℝ)) (Finset.mem_univ i)
    simp only [sub_self, Real.cos_zero, abs_one, Real.one_rpow] at h1
    linarith
  rw [fp_angleConfig]
  simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hfull]
  ring

private lemma bddAbove_thresholdSet_of_odd {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    BddAbove {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
      FiniteFrame.sphereOffDiagPotential p (FiniteFrame.planarPerpConfig N) =
        FiniteFrame.minSphereOffDiagPotential p N 2} := by
  refine ⟨2, fun p₀ hp₀ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hopt2 : fp 2 (configPerp N) = minFp 2 N 2 := hp₀.2 2 ⟨by norm_num, hgt⟩
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have htight := fp_two_tightOddAngles k
  have hperp := fp_configPerp_odd (p := 2) (by norm_num) ⟨k + 1, rfl⟩
  have hle : fp 2 (configPerp (2 * (k + 1) + 1)) ≤ fp 2 (angleConfig (tightOddAngles k)) := by
    rw [hopt2]
    exact minFp_le (angleConfig (tightOddAngles k))
  have hcast : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hperp, hcast] at hle
  linarith

/-- Lower bound on the odd-point threshold exponent: for every odd $N \ge 3$,
$\log 3 / \log 2 \le p(N)$. -/
theorem pCrit_le_pThreshold {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) : pCrit ≤ pThreshold N := by
  rw [pThreshold_def, FiniteFrame.planarThresholdExponent_def]
  refine le_csSup (bddAbove_thresholdSet_of_odd hN hN3) ⟨pCrit_pos.le, fun p hp ↦ ?_⟩
  exact isOptimalConfig_iff.mp (thm_main_minFp hp.1 hp.2.le hN).2

/-- Exact value of the 3-point planar threshold exponent: $p(3) = \log 3 / \log 2$. -/
theorem pThreshold_three_eq_pCrit : pThreshold 3 = pCrit := by
  refine le_antisymm ?_ (pCrit_le_pThreshold (⟨1, rfl⟩ : Odd 3) le_rfl)
  rw [pThreshold_def, FiniteFrame.planarThresholdExponent_def]
  refine csSup_le ⟨0, le_rfl, fun _ hp ↦ absurd (hp.1.trans hp.2) (lt_irrefl _)⟩ ?_
  intro p₀ hp₀
  by_contra hgt
  push Not at hgt
  set p : ℝ := (pCrit + p₀) / 2
  have hp_mem : p ∈ Set.Ioo 0 p₀ :=
    ⟨by dsimp only [p]; linarith [pCrit_pos], by dsimp only [p]; linarith⟩
  have hp_gt : pCrit < p := by dsimp only [p]; linarith
  have hopt : fp p (configPerp 3) = minFp p 3 2 := hp₀.2 p hp_mem
  have hle : fp p (configPerp 3) ≤ fp p (configHarmonic 3) := by
    rw [hopt]; exact minFp_le (configHarmonic 3)
  have hperp : fp p (configPerp 3) = 2 := by
    rw [fp_configPerp_odd hp_mem.1 (⟨1, rfl⟩ : Odd 3)]; norm_num
  have hharm_lt : fp p (configHarmonic 3) < 2 := by
    rw [fp_configHarmonic_three]
    have hpow : (1 / 2 : ℝ) ^ p < (1 / 2 : ℝ) ^ pCrit :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp_gt
    rw [half_rpow_pCrit] at hpow
    linarith
  linarith

end Papers.arxiv_2212_04444

end
