module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.NiceClassGrid
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate Grid Enumeration (`arXiv:2202.10904v1`, §3.3 Lemma 2)

Formalizes the finite candidate set `certGridCandidates` of power-grid values at most `n`, the
valid certificate set `validCertFinset`, and the polynomial enumeration bound of Lemma 2
(`card_validCertFinset_le`, `two_add_logb_le`).

## Main declarations

- `certGridCandidates`, `certGridCandidates_def`, `mem_certGridCandidates_iff`,
  `card_certGridCandidates_le`: explicit power-grid candidate set of cardinality
  `≤ 2 + ⌊log_{1 + εδ³}(max n 1)⌋`.
- `two_add_logb_le`: explicit `O((log n) / (ε δ³))` upper bound.
- `validCertFinset`, `validCertFinset_def`, `mem_validCertFinset_iff`, `card_validCertFinset_le`:
  Lemma 2 polynomial enumeration bound on valid certificates.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.3, Lemma 2 (lines 204–209).
-/

public section

namespace Papers.arxiv_2202_10904

section CertGridEnumeration

/-- Finite candidate set of `CertPowerGrid ε δ` values at most `n`. -/
noncomputable def certGridCandidates (ε δ : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  let r : ℝ := 1 + ε * δ ^ 3
  let T : ℕ := Nat.floor (Real.logb r ((max n 1 : ℕ) : ℝ))
  let base : Finset ℕ := insert 0 ((Finset.Icc 1 T).image fun t ↦ Nat.floor (r ^ t))
  exact @Finset.filter ℕ (fun m ↦ CertPowerGrid ε δ m ∧ m ≤ n) (Classical.decPred _)
    (insert n base)

theorem certGridCandidates_def (ε δ : ℝ) (n : ℕ) :
    certGridCandidates ε δ n =
      @Finset.filter ℕ (fun m ↦ CertPowerGrid ε δ m ∧ m ≤ n) (Classical.decPred _)
        (insert n (insert 0 ((Finset.Icc 1
          (Nat.floor (Real.logb (1 + ε * δ ^ 3) ((max n 1 : ℕ) : ℝ)))).image
            fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)))) := by
  rfl

theorem mem_certGridCandidates_iff {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3) (hlt : ε * δ ^ 3 < 1)
    {n m : ℕ} :
    m ∈ certGridCandidates ε δ n ↔ CertPowerGrid ε δ m ∧ m ≤ n := by
  classical
  rw [certGridCandidates_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨fun h ↦ h.2, fun ⟨hgrid, hmn⟩ ↦ ⟨?_, hgrid, hmn⟩⟩
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  rcases eq_or_ne m n with rfl | hne_n
  · exact Or.inl rfl
  · rcases eq_or_ne m 0 with rfl | hne_0
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hne_0
      have hm_lt : m < n := lt_of_le_of_ne hmn hne_n
      have hn_ge2 : 2 ≤ n := by omega
      have hmax : ((max n 1 : ℕ) : ℝ) = (n : ℝ) := by
        rw [max_eq_left (by omega : 1 ≤ n)]
      set r : ℝ := 1 + ε * δ ^ 3
      have hr1 : 1 < r := by linarith
      have hr2 : r < 2 := by linarith
      have hn_gt_r : r < (n : ℝ) := lt_of_lt_of_le hr2 (by exact_mod_cast hn_ge2)
      have hT_ge1 : 1 ≤ Nat.floor (Real.logb r ((max n 1 : ℕ) : ℝ)) := by
        rw [hmax]
        refine Nat.le_floor ?_
        rw [Nat.cast_one, Real.le_logb_iff_rpow_le hr1 (by exact_mod_cast (by omega : 0 < n))]
        simpa using hn_gt_r.le
      rcases certPowerGrid_iff.mp hgrid with ⟨t₀, ht0⟩
      have ht0_nn : 0 ≤ t₀ := by
        by_contra hneg
        have hlt1 : r ^ t₀ < 1 := by simpa [r] using zpow_lt_zpow_right₀ hr1 (not_le.mp hneg)
        rw [Nat.floor_eq_zero.mpr hlt1] at ht0
        omega
      lift t₀ to ℕ using ht0_nn
      have ht0_nat : m = Nat.floor (r ^ t₀) := by simpa [r] using ht0
      rcases eq_or_ne t₀ 0 with rfl | ht0_ne
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT_ge1⟩, ?_⟩
        rw [pow_one, Nat.floor_eq_iff (by positivity)]
        rw [pow_zero, Nat.floor_one] at ht0_nat
        subst ht0_nat
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      · have ht0_pos : 1 ≤ t₀ := Nat.pos_of_ne_zero ht0_ne
        have hpow_lt : r ^ t₀ < (n : ℝ) := by
          have hfl := Nat.lt_floor_add_one (r ^ t₀)
          rw [← ht0_nat] at hfl
          have hmn1 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lt
          push_cast at hmn1
          linarith
        have hlog : (t₀ : ℝ) < Real.logb r (n : ℝ) := by
          rw [Real.lt_logb_iff_rpow_lt hr1 (by exact_mod_cast (by omega : 0 < n))]
          simpa using hpow_lt
        refine ⟨t₀, Finset.mem_Icc.mpr ⟨ht0_pos, ?_⟩, ht0_nat.symm⟩
        rw [hmax]
        exact Nat.le_floor hlog.le

theorem card_certGridCandidates_le (ε δ : ℝ) (n : ℕ) :
    (certGridCandidates ε δ n).card ≤
      2 + Nat.floor (Real.logb (1 + ε * δ ^ 3) ((max n 1 : ℕ) : ℝ)) := by
  classical
  rw [certGridCandidates_def]
  set T := Nat.floor (Real.logb (1 + ε * δ ^ 3) ((max n 1 : ℕ) : ℝ))
  have h1 : (@Finset.filter ℕ (fun m ↦ CertPowerGrid ε δ m ∧ m ≤ n) (Classical.decPred _)
      (insert n (insert 0 ((Finset.Icc 1 T).image
        fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t))))).card ≤
      (insert n (insert 0 ((Finset.Icc 1 T).image
        fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)))).card :=
    @Finset.card_filter_le ℕ _ (fun m ↦ CertPowerGrid ε δ m ∧ m ≤ n) (Classical.decPred _)
  have h2 : (insert n (insert 0 ((Finset.Icc 1 T).image
      fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)))).card ≤
      1 + (insert 0 ((Finset.Icc 1 T).image
        fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t))).card := by
    have := Finset.card_insert_le n (insert 0 ((Finset.Icc 1 T).image
      fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)))
    omega
  have h3 : (insert 0 ((Finset.Icc 1 T).image
      fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t))).card ≤
      1 + ((Finset.Icc 1 T).image fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)).card := by
    have := Finset.card_insert_le 0 ((Finset.Icc 1 T).image
      fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t))
    omega
  have h4 : ((Finset.Icc 1 T).image fun t ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t)).card ≤
      (Finset.Icc 1 T).card := Finset.card_image_le
  have h5 : (Finset.Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
  omega

theorem two_add_logb_le {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3) (hle : ε * δ ^ 3 ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    2 + Real.logb (1 + ε * δ ^ 3) n ≤ 2 + 2 / (ε * δ ^ 3) * Real.log n := by
  set x := ε * δ ^ 3
  have hx1 : 0 < 1 + x := by linarith
  have hinv_le : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
  rw [Real.log_inv] at hinv_le
  have hlog_ge : x / 2 ≤ Real.log (1 + x) := by
    have h1 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [sub_eq_add_neg, le_add_neg_iff_add_le]
      have hx2 : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
      have hmul : (x / 2 + (1 + x)⁻¹) * (1 + x) ≤ 1 * (1 + x) := by
        calc (x / 2 + (1 + x)⁻¹) * (1 + x)
            = x * (1 + x) / 2 + (1 + x)⁻¹ * (1 + x) := by ring
          _ = x * (1 + x) / 2 + 1 := by rw [inv_mul_cancel₀ hx1.ne']
          _ ≤ 1 * (1 + x) := by linarith
      exact (mul_le_mul_iff_left₀ hx1).mp hmul
    linarith
  have hlog_pos : 0 < Real.log (1 + x) := lt_of_lt_of_le (by positivity) hlog_ge
  have hrecip : (Real.log (1 + x))⁻¹ ≤ 2 / x := by
    rw [← one_div, div_le_div_iff₀ hlog_pos hpos]
    linarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.logb, div_eq_mul_inv]
  nlinarith

/-- Explicit finite set of valid certificate vectors for instance `s` and parameters `Δ, ε`. -/
noncomputable def validCertFinset (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ) :
    Finset (CertificateVec (invDeltaNat Δ)) := by
  classical
  let k := invDeltaNat Δ
  let cand := certGridCandidates ε (afptasDelta Δ) n
  exact @Finset.filter (CertificateVec k) (IsValidCert Δ ε s) (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin (hugeClassCount k) ↦ cand ×ˢ cand)

theorem validCertFinset_def (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ) :
    validCertFinset Δ ε s =
      @Finset.filter (CertificateVec (invDeltaNat Δ)) (IsValidCert Δ ε s) (Classical.decPred _)
        (Fintype.piFinset fun _ : Fin (hugeClassCount (invDeltaNat Δ)) ↦
          certGridCandidates ε (afptasDelta Δ) n ×ˢ certGridCandidates ε (afptasDelta Δ) n) := by
  rfl

theorem mem_validCertFinset_iff {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / 12) {n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec (invDeltaNat Δ)} :
    cert ∈ validCertFinset Δ ε s ↔ IsValidCert Δ ε s cert := by
  classical
  rw [validCertFinset_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hvalid ↦ ⟨?_, hvalid⟩⟩
  have hδpos : 0 < afptasDelta Δ := afptasDelta_pos hΔpos hΔle
  have hδq : afptasDelta Δ ≤ 1 / 4 := afptasDelta_le_quarter hΔpos hΔle
  have hedpos : 0 < ε * (afptasDelta Δ) ^ 3 := by positivity
  have hedlt : ε * (afptasDelta Δ) ^ 3 < 1 := by
    have : (afptasDelta Δ) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3
    nlinarith
  rw [Fintype.mem_piFinset]
  intro ψ
  obtain ⟨hsum, hv_grid, hu_grid⟩ := isValidCert_iff.mp hvalid ψ
  have hcard_le : (hugeClassFinset (invDeltaNat Δ) s ψ).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (hugeClassFinset (invDeltaNat Δ) s ψ)
  rw [Finset.mem_product, mem_certGridCandidates_iff hedpos hedlt,
    mem_certGridCandidates_iff hedpos hedlt]
  exact ⟨⟨hv_grid, by omega⟩, ⟨hu_grid, by omega⟩⟩

theorem card_validCertFinset_le (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ) :
    (validCertFinset Δ ε s).card ≤
      (2 + Nat.floor (Real.logb (1 + ε * (afptasDelta Δ) ^ 3) ((max n 1 : ℕ) : ℝ))) ^
        (2 * hugeClassCount (invDeltaNat Δ)) := by
  classical
  rw [validCertFinset_def]
  set k := invDeltaNat Δ
  set cand := certGridCandidates ε (afptasDelta Δ) n
  have h1 : (@Finset.filter (CertificateVec k) (IsValidCert Δ ε s) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin (hugeClassCount k) ↦ cand ×ˢ cand)).card ≤
      (Fintype.piFinset fun _ : Fin (hugeClassCount k) ↦ cand ×ˢ cand).card :=
    Finset.card_filter_le _ _
  have h2 : (Fintype.piFinset fun _ : Fin (hugeClassCount k) ↦ cand ×ˢ cand).card =
      cand.card ^ (2 * hugeClassCount k) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, ← sq, ← pow_mul]
  have h3 : cand.card ^ (2 * hugeClassCount k) ≤
      (2 + Nat.floor (Real.logb (1 + ε * (afptasDelta Δ) ^ 3) ((max n 1 : ℕ) : ℝ))) ^
        (2 * hugeClassCount k) :=
    Nat.pow_le_pow_left (card_certGridCandidates_le ε (afptasDelta Δ) n) _
  exact h1.trans (h2.le.trans h3)

end CertGridEnumeration

end Papers.arxiv_2202_10904
