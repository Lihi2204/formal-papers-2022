module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf Ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Information-Energy Regions in the Finite Block-Length Regime
   with Finite Channel Inputs", arXiv:2211.05873 (v2), https://arxiv.org/abs/2211.05873.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05873.SystemModel

import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Concentric Circular Constellations, Circular Code Families, and DEP Bounds

This module formalizes concentric circular constellations (`CircleConstellation`), circular
code families (`CircleCodeFamily`), `(n, M, 𝒳, P, ε, B, δ)` circular codes (`CircleEDCode`),
an intended-domain witness, and exact product-box Gaussian decoding error probability (DEP)
evaluations and radius bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_05873.CircleConstellation`: concentric circular constellations with
  strictly decreasing positive layer amplitudes, layer symbol counts, phase shifts, and decoding
  disk radii ensuring pairwise disjoint closed decoding disks (`disjoint_symbolDisk`).
- `Papers.arxiv_2211_05873.CircleCodeFamily`, `Papers.arxiv_2211_05873.CircleEDCode`,
  `Papers.arxiv_2211_05873.nonempty_circleEDCode_witness`: product-disk circular code families,
  embedding into `NmCode` and `NmEDCode`, and a non-degenerate intended-domain witness.
- `Papers.arxiv_2211_05873.avgDEP_circle`, `Papers.arxiv_2211_05873.zero_lt_avgDEP_circle`,
  `Papers.arxiv_2211_05873.lemma_radius`, `Papers.arxiv_2211_05873.cor_radius_homogeneous`,
  `Papers.arxiv_2211_05873.corollary_radius`: closed-form DEP evaluation via scaled exponential
  laws and lower bounds on decoding radii.

## Source correspondence

`SIETjournalv10_nocolor.tex` (,
`arXiv:2211.05873v2`):
- , : `CircleConstellation`, `CircleCodeFamily`,
  `CircleEDCode`.
- , , :
  `lemma_radius`, `cor_radius_homogeneous`, `corollary_radius`.

## Formalization Notes

In `SIETjournalv10_nocolor.tex` (`arXiv:2211.05873v2`):
-  writes `A_{c+1} - A_c ≥ r_{c+1} + r_c`, reversing the sign
  relative to `A_1 > A_2 > ... > A_C`; `CircleConstellation` uses
  strict `r c₁ + r c₂ < A c₁ - A c₂` for `c₁ < c₂` to ensure disjoint closed decoding disks.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2211_05873

/-! ### Concentric circular constellations -/

/-- A concentric circular constellation with `C > 0` layers of strictly decreasing positive
amplitudes `A`, positive layer symbol counts `L`, phase shifts `α ∈ [0, 2π]`, and decoding
disk radii `r > 0` satisfying strict inter-layer and intra-layer separation bounds. -/
@[ext]
structure CircleConstellation where
  /-- Number of concentric amplitude layers. -/
  C : ℕ
  /-- Positivity of layer count. -/
  C_pos : 0 < C
  /-- Peak-amplitude constraint `P > 0`. -/
  P : ℝ
  /-- Positivity of `P`. -/
  P_pos : 0 < P
  /-- Layer amplitudes `A_c > 0` ordered strictly decreasingly. -/
  A : Fin C → ℝ
  /-- Positivity of each layer amplitude. -/
  A_pos : ∀ c, 0 < A c
  /-- Peak-amplitude bound `A_c ≤ P` on every layer. -/
  A_le_P : ∀ c, A c ≤ P
  /-- Strict decreasing order `A_0 > A_1 > ... > A_{C-1}`. -/
  A_strictAnti : StrictAnti A
  /-- Number of constellation symbols `L_c > 0` in each layer. -/
  L : Fin C → ℕ
  /-- Positivity of each layer symbol count. -/
  L_pos : ∀ c, 0 < L c
  /-- Phase offset `α_c ∈ [0, 2π]` of each layer. -/
  α : Fin C → ℝ
  /-- Membership of each phase offset in `[0, 2π]`. -/
  α_mem : ∀ c, α c ∈ Set.Icc 0 (2 * Real.pi)
  /-- Radius `r_c > 0` of the circular symbol decoding regions in layer `c`. -/
  r : Fin C → ℝ
  /-- Positivity of each decoding radius. -/
  r_pos : ∀ c, 0 < r c
  /-- Strict inter-layer separation `r_{c₁} + r_{c₂} < A_{c₁} - A_{c₂}` for `c₁ < c₂`. -/
  interLayer_sep : ∀ ⦃c₁ c₂ : Fin C⦄, c₁ < c₂ → r c₁ + r c₂ < A c₁ - A c₂
  /-- Strict intra-layer separation `r_c < A_c * sin (π / L_c)` whenever `2 ≤ L_c`. -/
  intraLayer_sep : ∀ c, 2 ≤ L c → r c < A c * Real.sin (Real.pi / L c)

namespace CircleConstellation

/-- The `ℓ`-th complex constellation symbol in layer `c`. -/
@[expose] def symbol (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) : ℂ :=
  (K.A c : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi / K.L c) * (ℓ : ℝ) + K.α c : ℝ) : ℂ))

/-- Definitional equation for `CircleConstellation.symbol`. -/
theorem symbol_def (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    K.symbol c ℓ =
      (K.A c : ℂ) *
        Complex.exp (Complex.I * (((2 * Real.pi / K.L c) * (ℓ : ℝ) + K.α c : ℝ) : ℂ)) :=
  rfl

/-- Every symbol in layer `c` has Euclidean norm equal to `K.A c`. -/
@[simp]
theorem norm_symbol (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    ‖K.symbol c ℓ‖ = K.A c := by
  rw [symbol_def, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.A_pos c).le,
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every symbol satisfies the peak-amplitude bound `‖x‖ ≤ K.P`. -/
theorem norm_symbol_le_P (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    ‖K.symbol c ℓ‖ ≤ K.P := by
  rw [norm_symbol]
  exact K.A_le_P c

/-- Total number of symbols `L = ∑_{c} L_c` in the constellation. -/
@[expose] def totalSymbols (K : CircleConstellation) : ℕ :=
  ∑ c : Fin K.C, K.L c

/-- Definitional equation for `CircleConstellation.totalSymbols`. -/
theorem totalSymbols_def (K : CircleConstellation) :
    K.totalSymbols = ∑ c : Fin K.C, K.L c :=
  rfl

/-- Every `CircleConstellation` contains at least one symbol. -/
theorem totalSymbols_pos (K : CircleConstellation) : 0 < K.totalSymbols := by
  rw [totalSymbols_def]
  exact Finset.sum_pos (fun c _ ↦ K.L_pos c) ⟨⟨0, K.C_pos⟩, Finset.mem_univ _⟩

/-- The circular decoding disk `G_c^{(ℓ)} = closedBall (symbol c ℓ) (r c)`. -/
@[expose] def symbolDisk (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) : Set ℂ :=
  Metric.closedBall (K.symbol c ℓ) (K.r c)

/-- Definitional equation for `CircleConstellation.symbolDisk`. -/
theorem symbolDisk_def (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    K.symbolDisk c ℓ = Metric.closedBall (K.symbol c ℓ) (K.r c) :=
  rfl

/-- Every symbol decoding disk is measurable. -/
theorem measurableSet_symbolDisk (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    MeasurableSet (K.symbolDisk c ℓ) :=
  Metric.isClosed_closedBall.measurableSet

private lemma dist_exp_I_mul_sub_exp_I_mul (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsq :
      ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 =
        (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, mul_comm Complex.I _,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos := Real.cos_sub θ₁ θ₂
    have hsin2 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = (1 - Real.cos (θ₁ - θ₂)) / 2 := by
      have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring, Real.cos_sq'] at h
      linarith
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    rw [mul_pow, sq_abs, hsin2, hcos]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Distinct constellation index pairs yield disjoint closed symbol decoding disks. -/
theorem disjoint_symbolDisk (K : CircleConstellation) {c₁ c₂ : Fin K.C}
    {ℓ₁ : Fin (K.L c₁)} {ℓ₂ : Fin (K.L c₂)}
    (hne : (⟨c₁, ℓ₁⟩ : Σ c : Fin K.C, Fin (K.L c)) ≠ ⟨c₂, ℓ₂⟩) :
    Disjoint (K.symbolDisk c₁ ℓ₁) (K.symbolDisk c₂ ℓ₂) := by
  rw [symbolDisk_def, symbolDisk_def]
  apply Metric.closedBall_disjoint_closedBall
  rcases ne_or_eq c₁ c₂ with hcc | rfl
  · have hrev : |‖K.symbol c₁ ℓ₁‖ - ‖K.symbol c₂ ℓ₂‖| ≤
        dist (K.symbol c₁ ℓ₁) (K.symbol c₂ ℓ₂) := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    rw [norm_symbol, norm_symbol] at hrev
    rcases lt_or_gt_of_ne hcc with hlt | hgt
    · have hsep := K.interLayer_sep hlt
      rw [abs_of_pos (sub_pos.mpr (K.A_strictAnti hlt))] at hrev
      linarith
    · have hsep := K.interLayer_sep hgt
      rw [abs_of_neg (sub_neg.mpr (K.A_strictAnti hgt))] at hrev
      linarith
  · have hℓ : ℓ₁ ≠ ℓ₂ := fun h ↦ hne (by subst h; rfl)
    have hL2 : 2 ≤ K.L c₁ := by
      by_contra hlt
      have hL1 : K.L c₁ = 1 := by have := K.L_pos c₁; omega
      exact hℓ (Fin.ext (by omega))
    have hsep := K.intraLayer_sep c₁ hL2
    have hdist : dist (K.symbol c₁ ℓ₁) (K.symbol c₁ ℓ₂) =
        2 * K.A c₁ * |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| := by
      rw [dist_eq_norm, symbol_def, symbol_def, ← mul_sub, Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (K.A_pos c₁).le, dist_exp_I_mul_sub_exp_I_mul]
      have harg :
          (((2 * Real.pi / K.L c₁) * (ℓ₁ : ℝ) + K.α c₁) -
              ((2 * Real.pi / K.L c₁) * (ℓ₂ : ℝ) + K.α c₁)) / 2 =
            Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁ := by ring
      rw [harg]; ring
    have hsin : Real.sin (Real.pi / K.L c₁) ≤
        |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| := by
      set k : ℕ := Int.natAbs ((ℓ₁ : ℤ) - (ℓ₂ : ℤ))
      have hk_pos : 1 ≤ k := by
        dsimp only [k]
        rw [Nat.succ_le_iff, Int.natAbs_pos, sub_ne_zero]
        exact fun h ↦ hℓ (Fin.ext (Int.ofNat.inj h))
      have hk_lt : k < K.L c₁ := by
        dsimp only [k]; zify; rw [abs_sub_lt_iff]; constructor <;> omega
      have hLpos : (0 : ℝ) < K.L c₁ := Nat.cast_pos.mpr (K.L_pos c₁)
      have habs_sin : |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| =
          Real.sin (Real.pi * (k : ℝ) / K.L c₁) := by
        have hkreal : |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| = (k : ℝ) := by
          rw [show (ℓ₁ : ℝ) - (ℓ₂ : ℝ) = (((ℓ₁ : ℤ) - (ℓ₂ : ℤ) : ℤ) : ℝ) by push_cast; rfl,
            ← Int.cast_abs, Int.abs_eq_natAbs]
          simp [k]
        have hsin_abs : |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| =
            Real.sin |Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁| := by
          rcases le_or_gt (0 : ℝ) ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) with hle | hlt
          · have hnn : 0 ≤ Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁ := by positivity
            have hpi : Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁ ≤ Real.pi := by
              rw [div_le_iff₀ hLpos]
              have h1 : (ℓ₁ : ℝ) - (ℓ₂ : ℝ) ≤ K.L c₁ := by
                have := Nat.cast_lt (α := ℝ).mpr ℓ₁.isLt
                have := Nat.cast_nonneg (α := ℝ) (ℓ₂ : ℕ)
                linarith
              nlinarith [Real.pi_pos]
            rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hpi)]
          · have hneg : Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁ < 0 :=
              div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hlt) hLpos
            have hnn : 0 ≤ -(Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁) := by linarith
            have hpi : -(Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁) ≤ Real.pi := by
              rw [← neg_div, div_le_iff₀ hLpos]
              have h1 : -((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) ≤ K.L c₁ := by
                have := Nat.cast_lt (α := ℝ).mpr ℓ₂.isLt
                have := Nat.cast_nonneg (α := ℝ) (ℓ₁ : ℕ)
                linarith
              nlinarith [Real.pi_pos]
            have hsin_eq : |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| =
                Real.sin (-(Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)) := by
              nth_rw 1 [← neg_neg (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)]
              rw [Real.sin_neg, abs_neg,
                abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hpi)]
            rw [hsin_eq, abs_of_neg hneg]
        rw [hsin_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos, hkreal]
      rw [habs_sin]
      have hlo : Real.pi / K.L c₁ ≤ Real.pi * (k : ℝ) / K.L c₁ := by
        have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hLpos.le
      have hhi : Real.pi * (k : ℝ) / K.L c₁ ≤ Real.pi - Real.pi / K.L c₁ := by
        have hkL : (k : ℝ) ≤ K.L c₁ - 1 := by
          have : k ≤ K.L c₁ - 1 := Nat.le_pred_of_lt hk_lt
          have h1 : 1 ≤ K.L c₁ := K.L_pos c₁
          exact_mod_cast (by omega : (k : ℤ) ≤ K.L c₁ - 1)
        rw [show Real.pi - Real.pi / K.L c₁ = Real.pi * (K.L c₁ - 1) / K.L c₁ by
          field_simp [hLpos.ne']]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkL Real.pi_pos.le) hLpos.le
      rcases le_or_gt (Real.pi * (k : ℝ) / K.L c₁) (Real.pi / 2) with hhalf | hhalf
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_nonneg Real.pi_pos.le hLpos.le]) hhalf hlo
      · nth_rw 2 [← Real.sin_pi_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_nonneg Real.pi_pos.le hLpos.le]) (by linarith) (by linarith)
    rw [hdist]
    have hmul : 2 * (K.A c₁ * Real.sin (Real.pi / K.L c₁)) ≤
        2 * K.A c₁ * |Real.sin (Real.pi * ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / K.L c₁)| := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsin (by linarith [K.A_pos c₁])
    linarith

/-- The constellation symbol map `(c, ℓ) ↦ symbol c ℓ` is injective. -/
theorem symbol_injective (K : CircleConstellation) :
    Function.Injective (fun p : Σ c : Fin K.C, Fin (K.L c) ↦ K.symbol p.1 p.2) := by
  intro p q hpq
  dsimp only at hpq
  by_contra hne
  have hdisj := K.disjoint_symbolDisk hne
  have hmem1 : K.symbol p.1 p.2 ∈ K.symbolDisk p.1 p.2 :=
    Metric.mem_closedBall_self (K.r_pos p.1).le
  have hmem2 : K.symbol p.1 p.2 ∈ K.symbolDisk q.1 q.2 := by
    rw [hpq]
    exact Metric.mem_closedBall_self (K.r_pos q.1).le
  exact (Set.disjoint_left.mp hdisj) hmem1 hmem2

/-- The finite channel input alphabet `𝒳 = ⋃_c 𝒰(A_c, L_c, α_c)`. -/
@[expose] def alphabet (K : CircleConstellation) : Finset ℂ :=
  (Finset.univ : Finset (Σ c : Fin K.C, Fin (K.L c))).map
    ⟨fun p ↦ K.symbol p.1 p.2, K.symbol_injective⟩

/-- Definitional equation for `CircleConstellation.alphabet`. -/
theorem alphabet_def (K : CircleConstellation) :
    K.alphabet =
      (Finset.univ : Finset (Σ c : Fin K.C, Fin (K.L c))).map
        ⟨fun p ↦ K.symbol p.1 p.2, K.symbol_injective⟩ :=
  rfl

/-- Membership characterization for `CircleConstellation.alphabet`. -/
@[simp, grind =]
theorem mem_alphabet_iff (K : CircleConstellation) (x : ℂ) :
    x ∈ K.alphabet ↔ ∃ (c : Fin K.C) (ℓ : Fin (K.L c)), K.symbol c ℓ = x := by
  simp [alphabet_def]

/-- Every constellation symbol belongs to `K.alphabet`. -/
theorem symbol_mem_alphabet (K : CircleConstellation) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    K.symbol c ℓ ∈ K.alphabet :=
  (K.mem_alphabet_iff _).mpr ⟨c, ℓ, rfl⟩

/-- The cardinality of `K.alphabet` equals `K.totalSymbols`. -/
@[simp, grind =]
theorem alphabet_card_eq_totalSymbols (K : CircleConstellation) :
    K.alphabet.card = K.totalSymbols := by
  rw [alphabet_def, Finset.card_map, Finset.card_univ, Fintype.card_sigma, totalSymbols_def]
  simp [Fintype.card_fin]

/-- Erratum verification for the inter-layer separation sign: whenever `c₁ < c₂`, the
amplitude order `A_{c₁} > A_{c₂}` and `r > 0` imply `A_{c₂} - A_{c₁} < 0 < r_{c₁} + r_{c₂}`,
making `A_{c₂} - A_{c₁} ≥ r_{c₂} + r_{c₁}` impossible. -/
theorem interLayer_sep_erratum_sign_flip (K : CircleConstellation) {c₁ c₂ : Fin K.C}
    (hlt : c₁ < c₂) : ¬ (K.r c₂ + K.r c₁ ≤ K.A c₂ - K.A c₁) := by
  have hA := K.A_strictAnti hlt
  linarith [K.r_pos c₁, K.r_pos c₂]

/-- Replace the phase offset vector of a constellation while keeping `C, P, A, L, r` fixed. -/
@[expose, reducible] def withPhase (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) : CircleConstellation where
  C := K.C
  C_pos := K.C_pos
  P := K.P
  P_pos := K.P_pos
  A := K.A
  A_pos := K.A_pos
  A_le_P := K.A_le_P
  A_strictAnti := K.A_strictAnti
  L := K.L
  L_pos := K.L_pos
  α := α'
  α_mem := hα'
  r := K.r
  r_pos := K.r_pos
  interLayer_sep := K.interLayer_sep
  intraLayer_sep := K.intraLayer_sep

/-- Layer count of `K.withPhase α' hα'` equals `K.C`. -/
@[simp] theorem withPhase_C (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (K.withPhase α' hα').C = K.C := rfl

/-- Amplitudes of `K.withPhase α' hα'` equal `K.A`. -/
@[simp] theorem withPhase_A (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (K.withPhase α' hα').A = K.A := rfl

/-- Symbol counts of `K.withPhase α' hα'` equal `K.L`. -/
@[simp] theorem withPhase_L (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (K.withPhase α' hα').L = K.L := rfl

/-- Phase offsets of `K.withPhase α' hα'` equal `α'`. -/
@[simp] theorem withPhase_α (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (K.withPhase α' hα').α = α' := rfl

/-- Radii of `K.withPhase α' hα'` equal `K.r`. -/
@[simp] theorem withPhase_r (K : CircleConstellation) (α' : Fin K.C → ℝ)
    (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (K.withPhase α' hα').r = K.r := rfl

/-- Sum over `K.alphabet` equals nested sum over layer `c` and index `ℓ`. -/
theorem sum_alphabet {β : Type*} [AddCommMonoid β] (K : CircleConstellation) (f : ℂ → β) :
    ∑ x ∈ K.alphabet, f x = ∑ c : Fin K.C, ∑ ℓ : Fin (K.L c), f (K.symbol c ℓ) := by
  rw [alphabet_def, Finset.sum_map, Fintype.sum_sigma]
  rfl

end CircleConstellation

/-! ### Circular code family and `(n, M, 𝒳, P, ε, B, δ)`-codes -/

/-- A code family `𝒞` over a concentric circular constellation `K`, assigning distinct length-`n`
constellation-index sequences to `M` messages and decoding via product symbol disks. -/
@[ext]
structure CircleCodeFamily (K : CircleConstellation) where
  /-- Block length `n > 0`. -/
  n : ℕ
  /-- Positivity of block length. -/
  n_pos : 0 < n
  /-- Codebook size `M > 0`. -/
  M : ℕ
  /-- Positivity of codebook size. -/
  M_pos : 0 < M
  /-- Constellation coordinate index assignment for each message and channel use. -/
  wordIndex : Fin M → Fin n → Σ c : Fin K.C, Fin (K.L c)
  /-- Distinct messages have distinct symbol-index sequences. -/
  wordIndex_inj : Function.Injective wordIndex

namespace CircleCodeFamily

/-- Convert a `CircleCodeFamily K` to an `NmCode` with product-disk decoding regions. -/
@[expose, reducible] def toNmCode {K : CircleConstellation}
    (F : CircleCodeFamily K) : NmCode where
  n := F.n
  n_pos := F.n_pos
  M := F.M
  M_pos := F.M_pos
  X := K.alphabet
  P := K.P
  P_pos := K.P_pos
  codeword i m := K.symbol (F.wordIndex i m).1 (F.wordIndex i m).2
  codeword_mem i m := K.symbol_mem_alphabet _ _
  codeword_injective := by
    intro i j hij
    apply F.wordIndex_inj
    funext m
    exact K.symbol_injective (congrFun hij m)
  codeword_norm_le i m := K.norm_symbol_le_P _ _
  decodingSet i :=
    Set.pi Set.univ fun m ↦ K.symbolDisk (F.wordIndex i m).1 (F.wordIndex i m).2
  decodingSet_measurable i :=
    MeasurableSet.univ_pi fun m ↦ K.measurableSet_symbolDisk _ _
  decodingSet_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have hne : ∃ m : Fin F.n, F.wordIndex i m ≠ F.wordIndex j m := by
      by_contra hall
      push Not at hall
      exact hij (F.wordIndex_inj (funext hall))
    obtain ⟨m, hm⟩ := hne
    exact (Set.disjoint_left.mp (K.disjoint_symbolDisk hm))
      (hyi m (Set.mem_univ m)) (hyj m (Set.mem_univ m))

/-- Definitional characterization of `toNmCode.X`. -/
@[simp]
theorem toNmCode_X {K : CircleConstellation} (F : CircleCodeFamily K) :
    F.toNmCode.X = K.alphabet :=
  rfl

/-- Definitional characterization of `toNmCode.codeword`. -/
@[simp]
theorem toNmCode_codeword {K : CircleConstellation} (F : CircleCodeFamily K)
    (i : Fin F.M) (m : Fin F.n) :
    F.toNmCode.codeword i m = K.symbol (F.wordIndex i m).1 (F.wordIndex i m).2 :=
  rfl

/-- Definitional characterization of `toNmCode.decodingSet`. -/
@[simp]
theorem toNmCode_decodingSet {K : CircleConstellation} (F : CircleCodeFamily K) (i : Fin F.M) :
    F.toNmCode.decodingSet i =
      Set.pi Set.univ fun m ↦ K.symbolDisk (F.wordIndex i m).1 (F.wordIndex i m).2 :=
  rfl

/-- Empirical frequency `p_c` with which symbols from layer `c` appear in `F`. -/
@[expose] def layerProb {K : CircleConstellation} (F : CircleCodeFamily K) (c : Fin K.C) : ℝ :=
  ∑ ℓ : Fin (K.L c), codeTypeReal F.toNmCode (K.symbol c ℓ)

/-- Definitional equation for `CircleCodeFamily.layerProb`. -/
theorem layerProb_def {K : CircleConstellation} (F : CircleCodeFamily K) (c : Fin K.C) :
    F.layerProb c = ∑ ℓ : Fin (K.L c), codeTypeReal F.toNmCode (K.symbol c ℓ) :=
  rfl

/-- Layer frequencies are nonnegative. -/
theorem layerProb_nonneg {K : CircleConstellation} (F : CircleCodeFamily K) (c : Fin K.C) :
    0 ≤ F.layerProb c :=
  Finset.sum_nonneg fun ℓ _ ↦ codeTypeReal_nonneg F.toNmCode (K.symbol c ℓ)

/-- Sum of layer frequencies across all layers equals `1`. -/
@[simp, grind =]
theorem sum_layerProb {K : CircleConstellation} (F : CircleCodeFamily K) :
    ∑ c : Fin K.C, F.layerProb c = 1 := by
  simp_rw [layerProb_def]
  rw [← K.sum_alphabet (codeTypeReal F.toNmCode), ← F.toNmCode_X]
  exact sum_codeTypeReal F.toNmCode

/-- Average-over-codewords characterization of `layerProb`. -/
theorem layerProb_eq_avg_codewordTypeReal {K : CircleConstellation} (F : CircleCodeFamily K)
    (c : Fin K.C) :
    F.layerProb c =
      (∑ ℓ : Fin (K.L c), ∑ i : Fin F.M,
        codewordTypeReal F.toNmCode i (K.symbol c ℓ)) / F.M := by
  simp_rw [layerProb_def, codeTypeReal_def, Finset.sum_div]

/-- Uniform usage of symbols within every layer: `P_𝒞(x_c^{(ℓ)}) = p_c / L_c`. -/
@[expose] def IsLayerUniform {K : CircleConstellation} (F : CircleCodeFamily K) : Prop :=
  ∀ (c : Fin K.C) (ℓ : Fin (K.L c)),
    codeTypeReal F.toNmCode (K.symbol c ℓ) = F.layerProb c / K.L c

/-- Definitional equation for `CircleCodeFamily.IsLayerUniform`. -/
theorem isLayerUniform_def {K : CircleConstellation} (F : CircleCodeFamily K) :
    F.IsLayerUniform =
      (∀ (c : Fin K.C) (ℓ : Fin (K.L c)),
        codeTypeReal F.toNmCode (K.symbol c ℓ) = F.layerProb c / K.L c) :=
  rfl

/-- Equivalence characterization for `CircleCodeFamily.IsLayerUniform`. -/
@[simp, grind =]
theorem isLayerUniform_iff {K : CircleConstellation} (F : CircleCodeFamily K) :
    F.IsLayerUniform ↔
      ∀ (c : Fin K.C) (ℓ : Fin (K.L c)),
        codeTypeReal F.toNmCode (K.symbol c ℓ) = F.layerProb c / K.L c :=
  Iff.rfl

/-- Transport a `CircleCodeFamily K` to `K.withPhase α' hα'` preserving word indices. -/
@[expose, reducible] def withPhase {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    CircleCodeFamily (K.withPhase α' hα') where
  n := F.n
  n_pos := F.n_pos
  M := F.M
  M_pos := F.M_pos
  wordIndex := F.wordIndex
  wordIndex_inj := F.wordIndex_inj

/-- Block length of `F.withPhase α' hα'` equals `F.n`. -/
@[simp] theorem withPhase_n {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (F.withPhase α' hα').n = F.n := rfl

/-- Codebook size of `F.withPhase α' hα'` equals `F.M`. -/
@[simp] theorem withPhase_M {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (F.withPhase α' hα').M = F.M := rfl

/-- Word indices of `F.withPhase α' hα'` equal `F.wordIndex`. -/
@[simp] theorem withPhase_wordIndex {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi)) :
    (F.withPhase α' hα').wordIndex = F.wordIndex := rfl

end CircleCodeFamily

/-- An `(n, M, 𝒳, P, ε, B, δ)`-code built from a `CircleCodeFamily K` over a
concentric circular constellation `K`. -/
structure CircleEDCode where
  /-- Underlying concentric circular constellation. -/
  K : CircleConstellation
  /-- Code family over `K`. -/
  F : CircleCodeFamily K
  /-- Channel noise standard deviation scale `σ > 0`. -/
  σ : ℝ
  /-- Positivity of `σ`. -/
  σ_pos : 0 < σ
  /-- Second-order energy harvester constant `k₁ > 0`. -/
  k₁ : ℝ
  /-- Positivity of `k₁`. -/
  k₁_pos : 0 < k₁
  /-- Fourth-order energy harvester constant `k₂ > 0`. -/
  k₂ : ℝ
  /-- Positivity of `k₂`. -/
  k₂_pos : 0 < k₂
  /-- Target DEP upper bound `ε ∈ [0, 1]`. -/
  ε : ℝ
  /-- Nonnegativity of `ε`. -/
  ε_nonneg : 0 ≤ ε
  /-- Upper bound `ε ≤ 1`. -/
  ε_le_one : ε ≤ 1
  /-- Target harvested energy threshold `B`. -/
  B : ℝ
  /-- Target EOP upper bound `δ ∈ [0, 1]`. -/
  δ : ℝ
  /-- Nonnegativity of `δ`. -/
  δ_nonneg : 0 ≤ δ
  /-- Upper bound `δ ≤ 1`. -/
  δ_le_one : δ ≤ 1
  /-- Average DEP requirement `γ(𝒞) ≤ ε`. -/
  avgDEP_le : avgDEP F.toNmCode σ ≤ ε
  /-- Average EOP requirement `θ(𝒞, B) ≤ δ`. -/
  avgEOP_le : avgEOP F.toNmCode k₁ k₂ B ≤ δ

namespace CircleEDCode

/-- Underlying `NmCode` of a `CircleEDCode`. -/
@[expose, reducible] def toNmCode (E : CircleEDCode) : NmCode :=
  E.F.toNmCode

/-- Definitional equation for `CircleEDCode.toNmCode`. -/
theorem toNmCode_def (E : CircleEDCode) : E.toNmCode = E.F.toNmCode :=
  rfl

/-- Convert a `CircleEDCode` to an `NmEDCode`. -/
@[expose, reducible] def toNmEDCode (E : CircleEDCode) : NmEDCode where
  toNmCode := E.F.toNmCode
  σ := E.σ
  σ_pos := E.σ_pos
  k₁ := E.k₁
  k₁_pos := E.k₁_pos
  k₂ := E.k₂
  k₂_pos := E.k₂_pos
  ε := E.ε
  ε_nonneg := E.ε_nonneg
  ε_le_one := E.ε_le_one
  B := E.B
  δ := E.δ
  δ_nonneg := E.δ_nonneg
  δ_le_one := E.δ_le_one
  avgDEP_le := E.avgDEP_le
  avgEOP_le := E.avgEOP_le

/-- Definitional equation for `CircleEDCode.toNmEDCode`. -/
theorem toNmEDCode_def (E : CircleEDCode) :
    E.toNmEDCode.toNmCode = E.F.toNmCode :=
  rfl

end CircleEDCode

/-! ### Gaussian disk mass and DEP bounds -/

private lemma lintegral_complexGaussianDensity_closedBall {σ : ℝ} (hσ : 0 < σ)
    (x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Metric.closedBall x₀ r,
        ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖y - x₀‖ ^ 2 / σ ^ 2)) =
      ENNReal.ofReal (1 - Real.exp (-r ^ 2 / σ ^ 2)) := by
  let μ : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure (fun _ ↦ x₀) (channelCov 1 σ)
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hcov : (channelCov 1 σ).PosDef := channelCov_posDef 1 hσ
  have hcov_psd : (channelCov 1 σ).PosSemidef := channelCov_posSemidef 1 σ
  have hS : e ⁻¹' Metric.closedBall x₀ r =
      (fun y : Fin 1 → ℂ ↦ ‖y 0 - x₀‖ ^ 2) ⁻¹' Set.Iic (r ^ 2) := by
    ext y
    simp only [e, Set.mem_preimage, MeasurableEquiv.funUnique_apply, Metric.mem_closedBall,
      dist_eq_norm, Set.mem_Iic]
    exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_sq_le_sq h hr.le⟩
  have h1 : μ (e ⁻¹' Metric.closedBall x₀ r) =
      ∫⁻ z in Metric.closedBall x₀ r,
        ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z - x₀‖ ^ 2 / σ ^ 2)) := by
    dsimp only [μ]
    rw [properComplexGaussianMeasure_eq_withDensity _ hcov,
      withDensity_apply _ (Metric.isClosed_closedBall.measurableSet.preimage e.measurable)]
    have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).symm
    have hpre := hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun y : Fin 1 → ℂ ↦
        ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖y 0 - x₀‖ ^ 2 / σ ^ 2)))
      (e ⁻¹' Metric.closedBall x₀ r)
    have he_pre : e.symm ⁻¹' (e ⁻¹' Metric.closedBall x₀ r) = Metric.closedBall x₀ r := by
      ext z; simp
    have hcongr : ∫⁻ y in e ⁻¹' Metric.closedBall x₀ r, properComplexGaussianPDF (fun _ ↦ x₀)
          (channelCov 1 σ) y =
        ∫⁻ y in e ⁻¹' Metric.closedBall x₀ r,
          ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖y 0 - x₀‖ ^ 2 / σ ^ 2)) := by
      refine setLIntegral_congr_fun (Metric.isClosed_closedBall.measurableSet.preimage e.measurable)
        fun y _ ↦ ?_
      simp only [properComplexGaussianPDF_eq_ofReal]
      rw [properComplexGaussianPDFReal_channelCov_eq 1 hσ, channelPDFReal_def]
      simp [pow_one]
    exact hcongr.trans <| hpre.symm.trans <| by
      rw [he_pre]
      refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z _ ↦ ?_
      simp
  have h2 : μ (e ⁻¹' Metric.closedBall x₀ r) =
      ENNReal.ofReal (1 - Real.exp (-r ^ 2 / σ ^ 2)) := by
    rw [hS, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
      TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        (fun _ : Fin 1 ↦ x₀) hcov_psd (0 : Fin 1)]
    have hdiag : (channelCov 1 σ (0 : Fin 1) (0 : Fin 1)).re = σ ^ 2 := by
      simp [channelCov_def]
      norm_cast
    have hs2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    rw [hdiag, TauCeti.Probability.expMeasure_map_const_mul hs2]
    have hrate : 0 < 1 / σ ^ 2 := div_pos one_pos hs2
    have _ : IsProbabilityMeasure (expMeasure (1 / σ ^ 2)) := isProbabilityMeasure_expMeasure hrate
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
      cdf_expMeasure_eq hrate, ite_eq_left (sq_nonneg r),
      show -(1 / σ ^ 2 * r ^ 2) = -r ^ 2 / σ ^ 2 by ring]
  exact h1.symm.trans h2

private lemma setLIntegral_univ_pi_prod (n : ℕ) (f : Fin n → ℂ → ℝ≥0∞)
    (hf : ∀ m, Measurable (f m)) (s : Fin n → Set ℂ) (hs : ∀ m, MeasurableSet (s m)) :
    ∫⁻ y in Set.pi Set.univ s, (∏ m : Fin n, f m (y m)) =
      ∏ m : Fin n, ∫⁻ z in s m, f m z := by
  induction n with
  | zero =>
    have hpi : Set.pi Set.univ s = Set.univ := by ext y; simp
    simp [hpi, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
    have himg : e.symm ⁻¹' Set.pi Set.univ s =
        s 0 ×ˢ Set.pi Set.univ (fun j : Fin n ↦ s j.succ) := by
      ext p
      simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_prod, Fin.forall_fin_succ]
      rfl
    have heq : ∫⁻ y in Set.pi Set.univ s, (∏ m : Fin (n + 1), f m (y m)) =
        ∫⁻ p in s 0 ×ˢ Set.pi Set.univ (fun j : Fin n ↦ s j.succ),
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      rw [← himg]
      have hcongr : ∫⁻ p in e.symm ⁻¹' Set.pi Set.univ s,
            (∏ m : Fin (n + 1), f m (e.symm p m)) =
          ∫⁻ p in e.symm ⁻¹' Set.pi Set.univ s,
            f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        refine setLIntegral_congr_fun
          ((MeasurableSet.univ_pi hs).preimage e.symm.measurable) fun p _ ↦ ?_
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [← hcongr]
      simpa only [Function.comp_def] using
        (hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
          (fun y : Fin (n + 1) → ℂ ↦ ∏ m : Fin (n + 1), f m (y m))
          (Set.pi Set.univ s)).symm
    rw [heq, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod := lintegral_prod_mul (μ := volume.restrict (s 0))
      (ν := volume.restrict (Set.pi Set.univ (fun j : Fin n ↦ s j.succ)))
      (f := f 0) (g := fun y : Fin n → ℂ ↦ ∏ j : Fin n, f j.succ (y j))
      (hf 0).aemeasurable (Finset.measurable_prod Finset.univ fun j _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [hprod, ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ) (fun j ↦ s j.succ) (fun j ↦ hs j.succ),
      Fin.prod_univ_succ]

/-- Exact closed-form evaluation of the average DEP `γ(𝒞)` for any `CircleCodeFamily`. -/
theorem avgDEP_circle {K : CircleConstellation} (F : CircleCodeFamily K)
    {σ : ℝ} (hσ : 0 < σ) :
    avgDEP F.toNmCode σ =
      1 - (∑ i : Fin F.M, ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
        ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
          codewordTypeReal F.toNmCode i (K.symbol c ℓ))) / F.M := by
  have hcw : ∀ i : Fin F.M, codewordDEP F.toNmCode σ i =
      1 - ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
        ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
          codewordTypeReal F.toNmCode i (K.symbol c ℓ)) := by
    intro i
    rw [codewordDEP_def, measureReal_def]
    congr 1
    have hm : (channelMeasure F.toNmCode σ i) (F.toNmCode.decodingSet i) =
        ∫⁻ y in F.toNmCode.decodingSet i,
          ENNReal.ofReal (channelPDFReal F.n σ (F.toNmCode.codeword i) y) := by
      rw [channelMeasure_eq_withDensity F.toNmCode hσ i,
        withDensity_apply _ (F.toNmCode.decodingSet_measurable i)]
    rw [hm, F.toNmCode_decodingSet]
    have hpdf : ∀ y : Fin F.n → ℂ,
        ENNReal.ofReal (channelPDFReal F.n σ (F.toNmCode.codeword i) y) =
          ∏ m : Fin F.n, ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-‖y m - F.toNmCode.codeword i m‖ ^ 2 / σ ^ 2)) := by
      intro y
      rw [channelPDFReal_def]
      have hfactor : ((Real.pi * σ ^ 2) ^ F.n)⁻¹ *
            Real.exp (-(∑ m : Fin F.n, ‖y m - F.toNmCode.codeword i m‖ ^ 2) / σ ^ 2) =
          ∏ m : Fin F.n, ((Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-‖y m - F.toNmCode.codeword i m‖ ^ 2 / σ ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← inv_pow,
          ← Real.exp_sum]
        congr 2; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_div]
      rw [hfactor, ENNReal.ofReal_prod_of_nonneg]
      intro m _; positivity
    simp_rw [hpdf]
    rw [setLIntegral_univ_pi_prod F.n
      (fun m z ↦ ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ *
        Real.exp (-‖z - F.toNmCode.codeword i m‖ ^ 2 / σ ^ 2)))
      (fun m ↦ Measurable.ennreal_ofReal (by fun_prop))
      (fun m ↦ K.symbolDisk (F.wordIndex i m).1 (F.wordIndex i m).2)
      (fun m ↦ K.measurableSet_symbolDisk _ _)]
    have h1d : ∀ m : Fin F.n,
        ∫⁻ z in K.symbolDisk (F.wordIndex i m).1 (F.wordIndex i m).2,
          ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-‖z - F.toNmCode.codeword i m‖ ^ 2 / σ ^ 2)) =
          ENNReal.ofReal (1 - Real.exp (-(K.r (F.wordIndex i m).1) ^ 2 / σ ^ 2)) := fun m ↦ by
      rw [F.toNmCode_codeword, CircleConstellation.symbolDisk_def]
      exact lintegral_complexGaussianDensity_closedBall hσ _ (K.r_pos _)
    simp_rw [h1d]
    have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin F.n)),
        0 ≤ 1 - Real.exp (-(K.r (F.wordIndex i m).1) ^ 2 / σ ^ 2) := fun m _ ↦ by
      have hle : -(K.r (F.wordIndex i m).1) ^ 2 / σ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg σ)
      linarith [Real.exp_le_one_iff.mpr hle]
    rw [← ENNReal.ofReal_prod_of_nonneg hnonneg, ENNReal.toReal_ofReal (Finset.prod_nonneg hnonneg)]
    have hfib : (∏ m : Fin F.n, (1 - Real.exp (-(K.r (F.wordIndex i m).1) ^ 2 / σ ^ 2))) =
        ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
          (Finset.univ.filter fun m : Fin F.n ↦ (F.wordIndex i m).1 = c).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin K.C)))
        (g := fun m : Fin F.n ↦ (F.wordIndex i m).1) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
    rw [hfib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hcard :
        ((Finset.univ.filter fun m : Fin F.n ↦ (F.wordIndex i m).1 = c).card : ℝ) =
          (F.n : ℝ) * ∑ ℓ : Fin (K.L c), codewordTypeReal F.toNmCode i (K.symbol c ℓ) := by
      classical
      have hbiU : (Finset.univ.filter fun m : Fin F.n ↦ (F.wordIndex i m).1 = c) =
          (Finset.univ : Finset (Fin (K.L c))).biUnion
            (fun ℓ ↦ Finset.univ.filter fun m : Fin F.n ↦
              F.toNmCode.codeword i m = K.symbol c ℓ) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hc
          refine ⟨Fin.cast (congrArg K.L hc) (F.wordIndex i m).2, ?_⟩
          rw [K.symbol_def, K.symbol_def]
          simp [hc]
        · rintro ⟨ℓ, hℓ⟩
          have heq : F.wordIndex i m = ⟨c, ℓ⟩ := K.symbol_injective hℓ
          exact congrArg Sigma.fst heq
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K.L c)))
          (fun ℓ ↦ Finset.univ.filter fun m : Fin F.n ↦
            F.toNmCode.codeword i m = K.symbol c ℓ) := fun ℓ₁ _ ℓ₂ _ hℓ ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro m _ hm1 hm2
        have hsym : K.symbol c ℓ₁ = K.symbol c ℓ₂ := hm1.symm.trans hm2
        have hpair : (⟨c, ℓ₁⟩ : Σ c : Fin K.C, Fin (K.L c)) = ⟨c, ℓ₂⟩ :=
          K.symbol_injective hsym
        exact hℓ (eq_of_heq (Sigma.ext_iff.mp hpair).2)
      rw [hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
      simp_rw [← codewordCount_def F.toNmCode, codewordTypeReal_def, ← Finset.sum_div,
        mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr F.n_pos.ne')]
    rw [← Real.rpow_natCast, hcard]
  rw [avgDEP_def]
  simp_rw [hcw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sub_div, div_self (Nat.cast_ne_zero (R := ℝ).mpr F.M_pos.ne')]

/-- Every circular code has strictly positive average DEP (`0 < γ(𝒞)`). -/
theorem zero_lt_avgDEP_circle {K : CircleConstellation} (F : CircleCodeFamily K)
    {σ : ℝ} (hσ : 0 < σ) : 0 < avgDEP F.toNmCode σ := by
  have _ : Nonempty (Fin F.M) := Fin.pos_iff_nonempty.mp F.M_pos
  rw [avgDEP_circle F hσ, sub_pos, div_lt_one (Nat.cast_pos.mpr F.M_pos)]
  calc
    ∑ i : Fin F.M, ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
        ((F.n : ℝ) * ∑ ℓ : Fin (K.L c), codewordTypeReal F.toNmCode i (K.symbol c ℓ))
        < ∑ _i : Fin F.M, (1 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          let c₀ : Fin K.C := (F.wordIndex i ⟨0, F.n_pos⟩).1
          let ℓ₀ : Fin (K.L c₀) := (F.wordIndex i ⟨0, F.n_pos⟩).2
          have hfac : ∀ c : Fin K.C,
              0 ≤ (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
                ((F.n : ℝ) * ∑ ℓ : Fin (K.L c), codewordTypeReal F.toNmCode i (K.symbol c ℓ)) ∧
              (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
                ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
                  codewordTypeReal F.toNmCode i (K.symbol c ℓ)) ≤ 1 := fun c ↦ by
            have hle : -(K.r c) ^ 2 / σ ^ 2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (K.r c))) (sq_nonneg σ)
            have h0 : 0 ≤ 1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2) := by
              linarith [Real.exp_le_one_iff.mpr hle]
            have h1 : 1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2) ≤ 1 := by
              linarith [Real.exp_pos (-(K.r c) ^ 2 / σ ^ 2)]
            have hexp : 0 ≤ (F.n : ℝ) * ∑ ℓ : Fin (K.L c),
                codewordTypeReal F.toNmCode i (K.symbol c ℓ) :=
              mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun ℓ _ ↦ codewordTypeReal_nonneg _ _ _)
            exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 hexp⟩
          have hc₀_lt1 : (1 - Real.exp (-(K.r c₀) ^ 2 / σ ^ 2)) ^
              ((F.n : ℝ) * ∑ ℓ : Fin (K.L c₀),
                codewordTypeReal F.toNmCode i (K.symbol c₀ ℓ)) < 1 := by
            have hle : -(K.r c₀) ^ 2 / σ ^ 2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (K.r c₀))) (sq_nonneg σ)
            have h0 : 0 ≤ 1 - Real.exp (-(K.r c₀) ^ 2 / σ ^ 2) := by
              linarith [Real.exp_le_one_iff.mpr hle]
            have h1 : 1 - Real.exp (-(K.r c₀) ^ 2 / σ ^ 2) < 1 := by
              linarith [Real.exp_pos (-(K.r c₀) ^ 2 / σ ^ 2)]
            have hpos_exp : 0 < (F.n : ℝ) * ∑ ℓ : Fin (K.L c₀),
                codewordTypeReal F.toNmCode i (K.symbol c₀ ℓ) := by
              refine mul_pos (Nat.cast_pos.mpr F.n_pos)
                (Finset.sum_pos' (fun ℓ _ ↦ codewordTypeReal_nonneg _ _ _)
                  ⟨ℓ₀, Finset.mem_univ _, ?_⟩)
              rw [codewordTypeReal_def]
              refine div_pos ?_ (Nat.cast_pos.mpr F.n_pos)
              classical
              rw [codewordCount_def, Nat.cast_pos, Finset.card_pos]
              exact ⟨⟨0, F.n_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            exact Real.rpow_lt_one h0 h1 hpos_exp
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
          have hrest_le : ∏ c ∈ Finset.univ.erase c₀,
              (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
                ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
                  codewordTypeReal F.toNmCode i (K.symbol c ℓ)) ≤ 1 :=
            Finset.prod_le_one₀ (fun c _ ↦ (hfac c).1) (fun c _ ↦ (hfac c).2)
          calc
            _ ≤ (1 - Real.exp (-(K.r c₀) ^ 2 / σ ^ 2)) ^
                  ((F.n : ℝ) * ∑ ℓ : Fin (K.L c₀),
                    codewordTypeReal F.toNmCode i (K.symbol c₀ ℓ)) * 1 :=
                  mul_le_mul_of_nonneg_left hrest_le (hfac c₀).1
            _ < 1 := by simpa using hc₀_lt1
    _ = F.M := by simp

/-- Every circular code has average DEP strictly less than `1`. -/
theorem avgDEP_circle_lt_one {K : CircleConstellation} (F : CircleCodeFamily K)
    {σ : ℝ} (hσ : 0 < σ) : avgDEP F.toNmCode σ < 1 := by
  have _ : Nonempty (Fin F.M) := Fin.pos_iff_nonempty.mp F.M_pos
  rw [avgDEP_circle F hσ, sub_lt_self_iff]
  refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty) (Nat.cast_pos.mpr F.M_pos)
  refine Finset.prod_pos fun c _ ↦ Real.rpow_pos_of_pos ?_ _
  have : -(K.r c) ^ 2 / σ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (K.r_pos c))) (sq_pos_of_pos hσ)
  linarith [Real.exp_lt_one_iff.mpr this]

/-- Lower bound on `ε` in terms of the decoding radii `r_c` and noise variance `σ^2`. -/
theorem lemma_radius (E : CircleEDCode) :
    1 - (∑ i : Fin E.F.M, ∏ c : Fin E.K.C, (1 - Real.exp (-(E.K.r c) ^ 2 / E.σ ^ 2)) ^
      ((E.F.n : ℝ) * ∑ ℓ : Fin (E.K.L c),
        codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ))) / E.F.M ≤ E.ε := by
  rw [← avgDEP_circle E.F E.σ_pos]
  exact E.avgDEP_le

/-- Every `CircleEDCode` has strictly positive DEP bound `0 < E.ε`. -/
theorem zero_lt_eps (E : CircleEDCode) : 0 < E.ε :=
  lt_of_lt_of_le (zero_lt_avgDEP_circle E.F E.σ_pos) E.avgDEP_le

/-- Lower bound on `ε` for constant-composition circular codes in terms of layer probabilities. -/
theorem cor_radius_homogeneous (E : CircleEDCode)
    (hCC : IsConstantComposition E.F.toNmCode) :
    1 - ∏ c : Fin E.K.C, (1 - Real.exp (-(E.K.r c) ^ 2 / E.σ ^ 2)) ^
      ((E.F.n : ℝ) * E.F.layerProb c) ≤ E.ε := by
  have h := lemma_radius E
  have hterm : ∀ i : Fin E.F.M,
      (∏ c : Fin E.K.C, (1 - Real.exp (-(E.K.r c) ^ 2 / E.σ ^ 2)) ^
        ((E.F.n : ℝ) * ∑ ℓ : Fin (E.K.L c),
          codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ))) =
      ∏ c : Fin E.K.C, (1 - Real.exp (-(E.K.r c) ^ 2 / E.σ ^ 2)) ^
        ((E.F.n : ℝ) * E.F.layerProb c) := fun i ↦
    Finset.prod_congr rfl fun c _ ↦ by
      congr 2; rw [CircleCodeFamily.layerProb_def]
      exact Finset.sum_congr rfl fun ℓ _ ↦
        hCC i (E.K.symbol c ℓ) (by rw [E.F.toNmCode_X]; exact E.K.symbol_mem_alphabet c ℓ)
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr E.F.M_pos.ne')] at h

/-- Closed-form lower bound on the common decoding radius `r` when `∀ c, E.K.r c = r`. -/
theorem corollary_radius (E : CircleEDCode) {r : ℝ} (hr : ∀ c : Fin E.K.C, E.K.r c = r) :
    Real.sqrt (E.σ ^ 2 * Real.log (1 / (1 - (1 - E.ε) ^ ((1 : ℝ) / E.F.n)))) ≤ r := by
  have hrpos : 0 < r := by rw [← hr ⟨0, E.K.C_pos⟩]; exact E.K.r_pos ⟨0, E.K.C_pos⟩
  have hrad := lemma_radius E
  have hprod : ∀ i : Fin E.F.M,
      (∏ c : Fin E.K.C, (1 - Real.exp (-(E.K.r c) ^ 2 / E.σ ^ 2)) ^
        ((E.F.n : ℝ) * ∑ ℓ : Fin (E.K.L c),
          codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ))) =
      (1 - Real.exp (-r ^ 2 / E.σ ^ 2)) ^ (E.F.n : ℝ) := fun i ↦ by
    simp_rw [hr]
    have hbase : 0 < 1 - Real.exp (-r ^ 2 / E.σ ^ 2) := by
      linarith [Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hrpos)) (sq_pos_of_pos E.σ_pos))]
    have hsum_exp : ∑ c : Fin E.K.C, (E.F.n : ℝ) *
        ∑ ℓ : Fin (E.K.L c), codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) = (E.F.n : ℝ) := by
      rw [← Finset.mul_sum, ← E.K.sum_alphabet (codewordTypeReal E.F.toNmCode i),
        ← E.F.toNmCode_X, sum_codewordTypeReal, mul_one]
    rw [← Real.rpow_sum_of_pos hbase, hsum_exp]
  simp_rw [hprod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr E.F.M_pos.ne')] at hrad
  have h1e_le : 1 - E.ε ≤ (1 - Real.exp (-r ^ 2 / E.σ ^ 2)) ^ (E.F.n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < E.F.n := Nat.cast_pos.mpr E.F.n_pos
  have hpow_le : (1 - E.ε) ^ ((1 : ℝ) / E.F.n) ≤ 1 - Real.exp (-r ^ 2 / E.σ ^ 2) := by
    have hbase_nn : 0 ≤ 1 - Real.exp (-r ^ 2 / E.σ ^ 2) := by
      linarith [Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (sq_nonneg E.σ))]
    calc
      (1 - E.ε) ^ ((1 : ℝ) / E.F.n)
          ≤ ((1 - Real.exp (-r ^ 2 / E.σ ^ 2)) ^ (E.F.n : ℝ)) ^ ((1 : ℝ) / E.F.n) :=
            Real.rpow_le_rpow (sub_nonneg.mpr E.ε_le_one) h1e_le (by positivity)
      _ = 1 - Real.exp (-r ^ 2 / E.σ ^ 2) := by
            rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hdenom_pos : 0 < 1 - (1 - E.ε) ^ ((1 : ℝ) / E.F.n) := by
    have hpow_lt1 : (1 - E.ε) ^ ((1 : ℝ) / E.F.n) < 1 :=
      Real.rpow_lt_one (sub_nonneg.mpr E.ε_le_one) (by linarith [zero_lt_eps E]) (by positivity)
    linarith
  have hlog_le : -r ^ 2 / E.σ ^ 2 ≤ Real.log (1 - (1 - E.ε) ^ ((1 : ℝ) / E.F.n)) := by
    rw [← Real.log_exp (-r ^ 2 / E.σ ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  rw [neg_div] at hlog_le
  have hsq_le : E.σ ^ 2 * Real.log (1 / (1 - (1 - E.ε) ^ ((1 : ℝ) / E.F.n))) ≤ r ^ 2 := by
    rw [one_div, Real.log_inv]
    have hs2 : 0 < E.σ ^ 2 := sq_pos_of_pos E.σ_pos
    calc
      E.σ ^ 2 * -Real.log (1 - (1 - E.ε) ^ ((1 : ℝ) / E.F.n))
          ≤ E.σ ^ 2 * (r ^ 2 / E.σ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hs2.le
      _ = r ^ 2 := mul_div_cancel₀ _ hs2.ne'
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hrpos.le)

private abbrev witnessK : CircleConstellation where
  C := 2
  C_pos := by norm_num
  P := 2
  P_pos := by norm_num
  A := ![2, 1]
  A_pos c := by fin_cases c <;> norm_num
  A_le_P c := by fin_cases c <;> norm_num
  A_strictAnti := by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  L := fun _ ↦ 2
  L_pos _ := by norm_num
  α := ![0, 0]
  α_mem c := by fin_cases c <;> exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  r := ![1 / 4, 1 / 4]
  r_pos c := by fin_cases c <;> norm_num
  interLayer_sep := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ ; norm_num
  intraLayer_sep := by
    intro c _; fin_cases c <;> (simp [Real.sin_pi_div_two]; norm_num)

private def ws0 : Σ _c : Fin 2, Fin 2 := ⟨0, 0⟩
private def ws1 : Σ _c : Fin 2, Fin 2 := ⟨0, 1⟩
private def ws2 : Σ _c : Fin 2, Fin 2 := ⟨1, 0⟩
private def ws3 : Σ _c : Fin 2, Fin 2 := ⟨1, 1⟩

private def witnessWordIndex : Fin 6 → Fin 4 → Σ _c : Fin 2, Fin 2
  | 0 => ![ws0, ws1, ws2, ws3]
  | 1 => ![ws0, ws1, ws3, ws2]
  | 2 => ![ws0, ws2, ws1, ws3]
  | 3 => ![ws0, ws2, ws3, ws1]
  | 4 => ![ws0, ws3, ws1, ws2]
  | 5 => ![ws0, ws3, ws2, ws1]

private lemma witnessWordIndex_inj : Function.Injective witnessWordIndex := by
  decide

private abbrev witnessCircleCodeFamily : CircleCodeFamily witnessK where
  n := 4
  n_pos := by norm_num
  M := 6
  M_pos := by norm_num
  wordIndex := witnessWordIndex
  wordIndex_inj := witnessWordIndex_inj

private lemma witness_count_one (i : Fin 6) (c : Fin 2) (ℓ : Fin 2) :
    codewordCount witnessCircleCodeFamily.toNmCode i (witnessK.symbol c ℓ) = 1 := by
  classical
  rw [codewordCount_def]
  have heq : (Finset.univ.filter fun m : Fin 4 ↦
        witnessCircleCodeFamily.toNmCode.codeword i m = witnessK.symbol c ℓ) =
      Finset.univ.filter fun m : Fin 4 ↦ witnessWordIndex i m = ⟨c, ℓ⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact witnessK.symbol_injective.eq_iff (a := witnessWordIndex i m) (b := ⟨c, ℓ⟩)
  rw [heq]
  have hcard : ∀ (i : Fin 6) (p : Σ _c : Fin 2, Fin 2),
      (Finset.univ.filter fun m : Fin 4 ↦ witnessWordIndex i m = p).card = 1 := by decide
  exact hcard i ⟨c, ℓ⟩

/-- Non-degenerate intended-domain witness for `CircleEDCode`: `C = 2`, `L = ![2, 2]`, `n = 4`,
`M = 6`, `A = ![2, 1]`, `r = ![1/4, 1/4]`, constant-composition, layer-uniform, with `0 < ε < 1`. -/
theorem nonempty_circleEDCode_witness :
    ∃ E : CircleEDCode,
      E.K.C = 2 ∧ E.F.n = 4 ∧ E.F.M = 6 ∧
        (∀ h : E.K.C = 2,
          (E.K.L ∘ Fin.cast h.symm) = ![2, 2] ∧
          (E.K.A ∘ Fin.cast h.symm) = ![2, 1] ∧
          (E.K.r ∘ Fin.cast h.symm) = ![(1 / 4 : ℝ), 1 / 4]) ∧
        IsConstantComposition E.F.toNmCode ∧ E.F.IsLayerUniform ∧
        0 < E.ε ∧ E.ε < 1 := by
  have hCC : IsConstantComposition witnessCircleCodeFamily.toNmCode := by
    intro i x hx
    rw [CircleCodeFamily.toNmCode_X, CircleConstellation.mem_alphabet_iff] at hx
    rcases hx with ⟨c, ℓ, rfl⟩
    rw [codewordTypeReal_def, codeTypeReal_def]
    simp_rw [codewordTypeReal_def, witness_count_one]
    norm_num
  have hLU : witnessCircleCodeFamily.IsLayerUniform := by
    intro c ℓ
    rw [CircleCodeFamily.layerProb_def]
    have hct : ∀ (c' : Fin 2) (ℓ' : Fin 2),
        codeTypeReal witnessCircleCodeFamily.toNmCode (witnessK.symbol c' ℓ') = 1 / 4 := by
      intro c' ℓ'
      rw [codeTypeReal_def]
      simp_rw [codewordTypeReal_def, witness_count_one]
      norm_num
    rw [hct c ℓ]
    simp_rw [hct c]
    norm_num
  have hdep_pos := zero_lt_avgDEP_circle witnessCircleCodeFamily one_pos
  have hdep_lt1 := avgDEP_circle_lt_one witnessCircleCodeFamily one_pos
  have heop0 : avgEOP witnessCircleCodeFamily.toNmCode 1 1 1 = 0 := by
    classical
    rw [avgEOP_eq_sum_ite]
    have hzero : ∀ i : Fin 6,
        (if codewordEnergy witnessCircleCodeFamily.toNmCode 1 1 i < 1 then (1 : ℝ) else 0) = 0 := by
      intro i
      refine ite_eq_right ?_
      rw [codewordEnergy_def]
      have hge : 1 ≤ 1 * (∑ m : Fin 4, ‖witnessCircleCodeFamily.toNmCode.codeword i m‖ ^ 2) +
          1 * (∑ m : Fin 4, ‖witnessCircleCodeFamily.toNmCode.codeword i m‖ ^ 4) := by
        simp_rw [CircleConstellation.norm_symbol]
        have hm0 : witnessK.A (witnessWordIndex i 0).1 = 2 := by fin_cases i <;> rfl
        have hsum_ge : 1 ≤ ∑ m : Fin 4, witnessK.A (witnessWordIndex i m).1 ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)), hm0]
          have hrest : 0 ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 4),
              witnessK.A (witnessWordIndex i m).1 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have h4 : 0 ≤ ∑ m : Fin 4, witnessK.A (witnessWordIndex i m).1 ^ 4 :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (witnessK.A_pos _).le 4
        linarith
      linarith
    simp_rw [hzero]
    norm_num
  have hL : witnessK.L = ![2, 2] := by ext c; fin_cases c <;> rfl
  refine ⟨{
    K := witnessK
    F := witnessCircleCodeFamily
    σ := 1
    σ_pos := one_pos
    k₁ := 1
    k₁_pos := one_pos
    k₂ := 1
    k₂_pos := one_pos
    ε := avgDEP witnessCircleCodeFamily.toNmCode 1
    ε_nonneg := avgDEP_nonneg _ _
    ε_le_one := avgDEP_le_one _ _
    B := 1
    δ := 0
    δ_nonneg := le_rfl
    δ_le_one := zero_le_one
    avgDEP_le := le_rfl
    avgEOP_le := heop0.le }, rfl, rfl, rfl, fun _ ↦ ⟨hL, rfl, rfl⟩, hCC, hLU,
    hdep_pos, hdep_lt1⟩

end Papers.arxiv_2211_05873

end
