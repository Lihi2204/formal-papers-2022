module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14354.BasicInequalities

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Continued Fraction Identities and Roth Ratio Bounds

Continued-fraction continuant recurrences, exact convergent error formulas, alternating signs of
errors and `discriminantTerm`, and Roth-based lower bounds on `qₙ^ε / bₙ₊₁` and `pₙ^ε / bₙ₊₁`
from Section 3 of `arXiv:2208.14354v1` (`main.tex:429-443`), proved under standard Lean axioms.

## Main declarations

* `prevConvDen`, `partQuot_succ_pos`, `partQuot_succ_le_completeQuot_succ`,
  `completeQuot_succ_lt_partQuot_succ_add_one`, `convDen_succ_eq_partQuot_mul_add`,
  `convNum_mul_convDen_succ_sub`: continuant recurrences and determinant identities.
* `sub_convergent_eq_completeQuot`, `abs_sub_convergent_eq_completeQuot`,
  `completeQuot_succ_eq_inv_abs_sub`, `abs_sub_convergent_lt_abs_convergent_succ_sub`,
  `abs_convergent_succ_sub_convergent`: exact error formula and convergent gap.
* `sign_sub_convergent`, `sign_discriminantTerm`: alternating signs of errors and `dₙ`.
* `roth_den_ratio_bounded_below`, `roth_ratio_bounded_below`,
  `roth_ratio_bounded_below_of_pos`: Roth's theorem ratio lower bounds (`main.tex:429-443`).
-/

public section

namespace Papers.arxiv_2208_14354

open Filter GenContFract

/-! ### Previous Convergent Denominators and Recurrences -/

/-- Previous convergent denominator `qₙ₋₁`, with `q₋₁ = 0` (`n = 0`) and `q_{(m+1)-1} = q_m`. -/
noncomputable def prevConvDen (ξ : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => convDen ξ n

@[simp] theorem prevConvDen_zero (ξ : ℝ) : prevConvDen ξ 0 = 0 := by rfl
@[simp] theorem prevConvDen_succ (ξ : ℝ) (n : ℕ) : prevConvDen ξ (n + 1) = convDen ξ n := by rfl

theorem prevConvDen_cast (ξ : ℝ) (n : ℕ) :
    (prevConvDen ξ n : ℝ) = ((GenContFract.of ξ).contsAux n).b := by
  cases n with
  | zero => rw [prevConvDen_zero, Nat.cast_zero, zeroth_contAux_eq_one_zero]
  | succ m =>
    rw [prevConvDen_succ, convDen_def, Real.den_convergent, den_eq_conts_b,
      nth_cont_eq_succ_nth_contAux]

theorem prevConvDen_le_convDen (ξ : ℝ) (n : ℕ) : prevConvDen ξ n ≤ convDen ξ n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [prevConvDen_succ, convDen_def, convDen_def]
    exact Real.monotone_den_convergent ξ m.le_succ

private theorem stream_eq_some_of_irrational {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ∃ ifp : IntFractPair ℝ, IntFractPair.stream ξ n = some ifp ∧ ifp.fr ≠ 0 := by
  have hnot : IntFractPair.stream ξ (n + 1) ≠ none := by
    rw [ne_eq, ← of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
    exact hξ.not_of_terminatedAt n
  have hcurr : IntFractPair.stream ξ n ≠ none := fun h0 ↦
    hnot (IntFractPair.succ_nth_stream_eq_none_iff.mpr (Or.inl h0))
  obtain ⟨ifp, hifp⟩ := Option.ne_none_iff_exists'.mp hcurr
  exact ⟨ifp, hifp, fun hfr ↦ hnot (IntFractPair.stream_eq_none_of_fr_eq_zero hifp hfr)⟩

private theorem partQuot_succ_intCast {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ∃ ifp ifp' : IntFractPair ℝ,
      IntFractPair.stream ξ n = some ifp ∧ ifp.fr ≠ 0 ∧
      IntFractPair.stream ξ (n + 1) = some ifp' ∧ IntFractPair.of ifp.fr⁻¹ = ifp' ∧
      ifp'.fr ≠ 0 ∧ (partQuot ξ (n + 1) : ℤ) = ifp'.b ∧
      ifp'.b = ⌊ifp.fr⁻¹⌋ ∧ completeQuot ξ (n + 1) = ifp.fr⁻¹ := by
  obtain ⟨ifp, hifp, hfr⟩ := stream_eq_some_of_irrational hξ n
  obtain ⟨ifp', hifp', hfr'⟩ := stream_eq_some_of_irrational hξ (n + 1)
  have hs := IntFractPair.stream_succ_of_some hifp hfr
  rw [hifp'] at hs
  have hof : IntFractPair.of ifp.fr⁻¹ = ifp' := Option.some.inj hs.symm
  have hb1 : 1 ≤ ifp'.b := IntFractPair.one_le_succ_nth_stream_b hifp'
  have hpq : (partQuot ξ (n + 1) : ℤ) = ifp'.b := by
    rw [partQuot_def, hifp']; simp only [Option.map_some, Option.getD_some]; omega
  refine ⟨ifp, ifp', hifp, hfr, hifp', hof, hfr', hpq, by rw [← hof]; rfl, ?_⟩
  rw [completeQuot_succ, hifp]; rfl

theorem partQuot_succ_pos {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) : 1 ≤ partQuot ξ (n + 1) := by
  obtain ⟨_, ifp', _, _, hifp', _, _, hpq, _, _⟩ := partQuot_succ_intCast hξ n
  have := IntFractPair.one_le_succ_nth_stream_b hifp'; omega

theorem partQuot_succ_le_completeQuot_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (partQuot ξ (n + 1) : ℝ) ≤ completeQuot ξ (n + 1) := by
  obtain ⟨ifp, _, _, _, _, _, _, hpq, hbf, hcq⟩ := partQuot_succ_intCast hξ n
  rw [hcq, ← Int.cast_natCast, hpq, hbf]; exact Int.floor_le ifp.fr⁻¹

theorem partQuot_succ_lt_completeQuot_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (partQuot ξ (n + 1) : ℝ) < completeQuot ξ (n + 1) := by
  obtain ⟨ifp, ifp', _, _, hifp', hof, hfr', hpq, _, hcq⟩ := partQuot_succ_intCast hξ n
  have hsub : ifp.fr⁻¹ - (ifp'.b : ℝ) = ifp'.fr := by rw [← hof]; rfl
  have hfr_pos : 0 < ifp'.fr := (IntFractPair.nth_stream_fr_nonneg hifp').lt_of_ne' hfr'
  rw [hcq, ← Int.cast_natCast, hpq]; linarith

theorem completeQuot_succ_lt_partQuot_succ_add_one {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    completeQuot ξ (n + 1) < (partQuot ξ (n + 1) : ℝ) + 1 := by
  obtain ⟨ifp, _, _, _, _, _, _, hpq, hbf, hcq⟩ := partQuot_succ_intCast hξ n
  rw [hcq, ← Int.cast_natCast, hpq, hbf]; exact Int.lt_floor_add_one ifp.fr⁻¹

theorem convDen_succ_eq_partQuot_mul_add {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    convDen ξ (n + 1) = partQuot ξ (n + 1) * convDen ξ n + prevConvDen ξ n := by
  obtain ⟨_, ifp', _, _, hifp', _, _, hpq, _, _⟩ := partQuot_succ_intCast hξ n
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hifp'
  have hb := congrArg Pair.b (contsAux_recurrence (g := GenContFract.of ξ) hs rfl rfl)
  dsimp only at hb
  have hpqR : (ifp'.b : ℝ) = (partQuot ξ (n + 1) : ℝ) := by exact_mod_cast hpq.symm
  rw [← prevConvDen_cast ξ (n + 2), prevConvDen_succ, ← prevConvDen_cast ξ (n + 1),
    prevConvDen_succ, ← prevConvDen_cast ξ n, hpqR, one_mul] at hb
  exact_mod_cast hb

theorem prevConvDen_lt_convDen {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 2 ≤ n) :
    prevConvDen ξ n < convDen ξ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [prevConvDen_succ, convDen_succ_eq_partQuot_mul_add hξ (m + 1), prevConvDen_succ]
  have hb := partQuot_succ_pos hξ (m + 1)
  have hqm := convDen_pos ξ m
  nlinarith

theorem prevConvDen_one_lt_convDen_one {ξ : ℝ} (hb : 2 ≤ partQuot ξ 1) :
    prevConvDen ξ 1 < convDen ξ 1 := by
  have hsome : IntFractPair.stream ξ 1 ≠ none := fun h0 ↦ by
    rw [partQuot_def, h0] at hb; simp at hb
  obtain ⟨ifp, hifp⟩ := Option.ne_none_iff_exists'.mp hsome
  have hpq : (partQuot ξ 1 : ℤ) = ifp.b := by
    have := IntFractPair.one_le_succ_nth_stream_b hifp
    rw [partQuot_def, hifp]; simp only [Option.map_some, Option.getD_some]; omega
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hifp
  have hd : (convDen ξ 1 : ℝ) = (partQuot ξ 1 : ℝ) := by
    rw [convDen_def, Real.den_convergent, first_den_eq hs, ← Int.cast_natCast (partQuot ξ 1), hpq]
  have hq0 : (convDen ξ 0 : ℝ) = 1 := by
    rw [convDen_def, Real.den_convergent, zeroth_den_eq_one]
  rw [prevConvDen_succ]
  have hq1 : convDen ξ 1 = partQuot ξ 1 := by exact_mod_cast hd
  have hq0' : convDen ξ 0 = 1 := by exact_mod_cast hq0
  omega

theorem convNum_mul_convDen_succ_sub {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    convNum ξ n * (convDen ξ (n + 1) : ℤ) - (convDen ξ n : ℤ) * convNum ξ (n + 1) =
      (-1 : ℤ) ^ (n + 1) := by
  have hdet := (SimpContFract.of ξ).determinant (hξ.not_of_terminatedAt n)
  change (GenContFract.of ξ).nums n * (GenContFract.of ξ).dens (n + 1) -
      (GenContFract.of ξ).dens n * (GenContFract.of ξ).nums (n + 1) = (-1 : ℝ) ^ (n + 1) at hdet
  rw [← Real.num_convergent, ← Real.den_convergent, ← Real.den_convergent,
    ← Real.num_convergent, ← convNum_def, ← convDen_def, ← convDen_def, ← convNum_def] at hdet
  exact_mod_cast hdet

theorem convergent_cast (ξ : ℝ) (n : ℕ) :
    (ξ.convergent n : ℝ) = (convNum ξ n : ℝ) / (convDen ξ n : ℝ) := by
  rw [Rat.cast_def, convNum_def, convDen_def]

private theorem convNum_succ_succ_eq {ξ : ℝ} (hξ : Irrational ξ) (m : ℕ) :
    convNum ξ (m + 2) = (partQuot ξ (m + 2) : ℤ) * convNum ξ (m + 1) + convNum ξ m := by
  obtain ⟨_, ifp', _, _, hifp', _, _, hpq, _, _⟩ := partQuot_succ_intCast hξ (m + 1)
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hifp'
  have hr := nums_recurrence (g := GenContFract.of ξ) hs rfl rfl
  dsimp only at hr
  have hpqR : (ifp'.b : ℝ) = (partQuot ξ (m + 2) : ℝ) := by exact_mod_cast hpq.symm
  rw [← Real.num_convergent, ← Real.num_convergent, ← Real.num_convergent,
    ← convNum_def, ← convNum_def, ← convNum_def, one_mul, hpqR] at hr
  exact_mod_cast hr

private theorem convNum_zero_and_one {ξ : ℝ} (hξ : Irrational ξ) :
    convNum ξ 0 = ⌊ξ⌋ ∧ ∃ b₁ : ℤ, 1 ≤ b₁ ∧ convNum ξ 1 = b₁ * ⌊ξ⌋ + 1 ∧
      convDen ξ 0 = 1 ∧ (convDen ξ 1 : ℤ) = b₁ := by
  obtain ⟨_, ifp', _, _, hifp', _, _, _, _, _⟩ := partQuot_succ_intCast hξ 0
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hifp'
  have hp0 : convNum ξ 0 = ⌊ξ⌋ := by
    have : (convNum ξ 0 : ℝ) = ⌊ξ⌋ := by
      rw [convNum_def, Real.num_convergent, zeroth_num_eq_h, of_h_eq_floor]
    exact_mod_cast this
  have hq0 : convDen ξ 0 = 1 := by
    have : (convDen ξ 0 : ℝ) = 1 := by rw [convDen_def, Real.den_convergent, zeroth_den_eq_one]
    exact_mod_cast this
  have hp1 : convNum ξ 1 = ifp'.b * ⌊ξ⌋ + 1 := by
    have : (convNum ξ 1 : ℝ) = (ifp'.b : ℝ) * ⌊ξ⌋ + 1 := by
      rw [convNum_def, Real.num_convergent, first_num_eq hs, of_h_eq_floor]
    exact_mod_cast this
  have hq1 : (convDen ξ 1 : ℤ) = ifp'.b := by
    have : (convDen ξ 1 : ℝ) = (ifp'.b : ℝ) := by
      rw [convDen_def, Real.den_convergent, first_den_eq hs]
    exact_mod_cast this
  exact ⟨hp0, ifp'.b, IntFractPair.one_le_succ_nth_stream_b hifp', hp1, hq0, hq1⟩

theorem convDen_le_convNum_of_one_le {ξ : ℝ} (hξ : Irrational ξ) (h1 : 1 ≤ ξ) (n : ℕ) :
    (convDen ξ n : ℤ) ≤ convNum ξ n := by
  obtain ⟨hp0, b₁, hb1, hp1, hq0, hq1⟩ := convNum_zero_and_one hξ
  have hfl : 1 ≤ ⌊ξ⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [hq0, hp0]; exact_mod_cast hfl
    | 1 => rw [hq1, hp1]; nlinarith
    | m + 2 =>
      have hden : (convDen ξ (m + 2) : ℤ) =
          (partQuot ξ (m + 2) : ℤ) * (convDen ξ (m + 1) : ℤ) + (convDen ξ m : ℤ) := by
        exact_mod_cast (by simpa [prevConvDen_succ] using
          convDen_succ_eq_partQuot_mul_add hξ (m + 1))
      have hnum := convNum_succ_succ_eq hξ m
      have ihm1 := ih (m + 1) (by omega)
      have ihm := ih m (by omega)
      have hb0 : (0 : ℤ) ≤ partQuot ξ (m + 2) := Int.natCast_nonneg _
      rw [hden, hnum]; nlinarith

theorem convNum_pos_of_pos {ξ : ℝ} (hξ : Irrational ξ) (h0 : 0 < ξ) {n : ℕ} (hn : 1 ≤ n) :
    0 < convNum ξ n := by
  obtain ⟨hp0, b₁, hb1, hp1, _, _⟩ := convNum_zero_and_one hξ
  have hfl : 0 ≤ ⌊ξ⌋ := Int.floor_nonneg.mpr h0.le
  have hge : ∀ k : ℕ, (1 ≤ k → 1 ≤ convNum ξ k) ∧ 0 ≤ convNum ξ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 => exact ⟨fun h ↦ by omega, by rw [hp0]; exact hfl⟩
      | 1 => exact ⟨fun _ ↦ by rw [hp1]; nlinarith, by rw [hp1]; nlinarith⟩
      | m + 2 =>
        have hrec := convNum_succ_succ_eq hξ m
        have ihm1 := (ih (m + 1) (by omega)).1 (by omega)
        have ihm := (ih m (by omega)).2
        have hb : (1 : ℤ) ≤ partQuot ξ (m + 2) := by exact_mod_cast partQuot_succ_pos hξ (m + 1)
        have hpos : 1 ≤ convNum ξ (m + 2) := by rw [hrec]; nlinarith
        exact ⟨fun _ ↦ hpos, by omega⟩
  exact (hge n).1 hn

/-! ### Exact Convergent Error Formulas and Alternating Signs -/

private theorem completeQuot_succ_pos {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    0 < completeQuot ξ (n + 1) := by
  have h1 : (1 : ℝ) ≤ partQuot ξ (n + 1) := by exact_mod_cast partQuot_succ_pos hξ n
  linarith [partQuot_succ_le_completeQuot_succ hξ n]

theorem sub_convergent_eq_completeQuot {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ξ - (ξ.convergent n : ℝ) = (-1 : ℝ) ^ n /
      ((convDen ξ n : ℝ) *
        (completeQuot ξ (n + 1) * (convDen ξ n : ℝ) + (prevConvDen ξ n : ℝ))) := by
  obtain ⟨ifp, hifp, hfr⟩ := stream_eq_some_of_irrational hξ n
  have hsub := sub_convs_eq hifp
  dsimp only at hsub; rw [ite_eq_right hfr, Real.convs_eq_convergent] at hsub
  have hcq : ifp.fr⁻¹ = completeQuot ξ (n + 1) := by rw [completeQuot_succ, hifp]; rfl
  have hB : ((GenContFract.of ξ).contsAux (n + 1)).b = (convDen ξ n : ℝ) := by
    rw [← prevConvDen_cast ξ (n + 1), prevConvDen_succ]
  rw [hsub, hcq, hB, ← prevConvDen_cast ξ n]

theorem abs_sub_convergent_eq_completeQuot {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |ξ - (ξ.convergent n : ℝ)| = 1 /
      ((convDen ξ n : ℝ) *
        (completeQuot ξ (n + 1) * (convDen ξ n : ℝ) + (prevConvDen ξ n : ℝ))) := by
  have hq : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have ha := completeQuot_succ_pos hξ n
  have hpq : (0 : ℝ) ≤ prevConvDen ξ n := Nat.cast_nonneg _
  rw [sub_convergent_eq_completeQuot hξ n, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]

theorem completeQuot_succ_add_ratio_eq_inv_abs_sub {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    completeQuot ξ (n + 1) + (prevConvDen ξ n : ℝ) / (convDen ξ n : ℝ) =
      1 / ((convDen ξ n : ℝ) ^ 2 * |ξ - (ξ.convergent n : ℝ)|) := by
  have hq : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have ha := completeQuot_succ_pos hξ n
  have hpq : (0 : ℝ) ≤ prevConvDen ξ n := Nat.cast_nonneg _
  rw [abs_sub_convergent_eq_completeQuot hξ n]; field_simp

theorem completeQuot_succ_eq_inv_abs_sub {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    completeQuot ξ (n + 1) =
      1 / ((convDen ξ n : ℝ) ^ 2 * |ξ - (ξ.convergent n : ℝ)|) -
        (prevConvDen ξ n : ℝ) / (convDen ξ n : ℝ) := by
  linarith [completeQuot_succ_add_ratio_eq_inv_abs_sub hξ n]

theorem abs_convergent_succ_sub_convergent {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |(ξ.convergent (n + 1) : ℝ) - (ξ.convergent n : ℝ)| =
      1 / ((convDen ξ n : ℝ) * (convDen ξ (n + 1) : ℝ)) := by
  have hq0 : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have hq1 : (0 : ℝ) < convDen ξ (n + 1) := by exact_mod_cast convDen_pos ξ (n + 1)
  have hdet : ((convNum ξ (n + 1) : ℝ) * (convDen ξ n : ℝ) -
      (convNum ξ n : ℝ) * (convDen ξ (n + 1) : ℝ)) = (-1 : ℝ) ^ n := by
    have hR : (convNum ξ n : ℝ) * (convDen ξ (n + 1) : ℝ) -
        (convDen ξ n : ℝ) * (convNum ξ (n + 1) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
      exact_mod_cast convNum_mul_convDen_succ_sub hξ n
    rw [pow_succ] at hR; linarith
  rw [convergent_cast, convergent_cast]
  have hdiff : (convNum ξ (n + 1) : ℝ) / (convDen ξ (n + 1) : ℝ) -
      (convNum ξ n : ℝ) / (convDen ξ n : ℝ) =
      (-1 : ℝ) ^ n / ((convDen ξ n : ℝ) * (convDen ξ (n + 1) : ℝ)) := by
    field_simp; linarith
  rw [hdiff, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hq0 hq1)]

theorem abs_sub_convergent_lt_abs_convergent_succ_sub {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |ξ - (ξ.convergent n : ℝ)| < |(ξ.convergent (n + 1) : ℝ) - (ξ.convergent n : ℝ)| := by
  rw [abs_sub_convergent_eq_completeQuot hξ n, abs_convergent_succ_sub_convergent hξ n]
  have hq0 : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have hq1 : (0 : ℝ) < convDen ξ (n + 1) := by exact_mod_cast convDen_pos ξ (n + 1)
  have hden_rec : (convDen ξ (n + 1) : ℝ) =
      (partQuot ξ (n + 1) : ℝ) * (convDen ξ n : ℝ) + (prevConvDen ξ n : ℝ) := by
    exact_mod_cast convDen_succ_eq_partQuot_mul_add hξ n
  have hlt : (convDen ξ (n + 1) : ℝ) <
      completeQuot ξ (n + 1) * (convDen ξ n : ℝ) + (prevConvDen ξ n : ℝ) := by
    rw [hden_rec]; nlinarith [partQuot_succ_lt_completeQuot_succ hξ n]
  exact one_div_lt_one_div_of_lt (mul_pos hq0 hq1) (mul_lt_mul_of_pos_left hlt hq0)

theorem sign_sub_convergent {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (ξ - (ξ.convergent n : ℝ)) := by
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [sub_convergent_eq_completeQuot hξ n, mul_div_assoc', h1]
  have hq : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have ha := completeQuot_succ_pos hξ n
  have hpq : (0 : ℝ) ≤ prevConvDen ξ n := Nat.cast_nonneg _
  positivity

/-- Upper bound `|ξ - pₙ / qₙ| ≤ 1 / qₙ` for convergents of any real number. -/
theorem abs_sub_convergent_le_inv_den (ξ : ℝ) (n : ℕ) :
    |ξ - (ξ.convergent n : ℝ)| ≤ 1 / (convDen ξ n : ℝ) := by
  refine (Real.abs_sub_convergent_le ξ n).trans ?_
  rw [← convDen_def, ← convDen_def]
  have hq : (0 : ℝ) < convDen ξ n := by exact_mod_cast convDen_pos ξ n
  have h1 : (1 : ℝ) ≤ convDen ξ (n + 1) := by exact_mod_cast convDen_pos ξ (n + 1)
  exact one_div_le_one_div_of_le hq (le_mul_of_one_le_right hq.le h1)

/-- Coarse bound `|ξ - pₙ / qₙ| ≤ 1` for convergents of any real number. -/
theorem abs_sub_convergent_le_one (ξ : ℝ) (n : ℕ) :
    |ξ - (ξ.convergent n : ℝ)| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ convDen ξ n := by exact_mod_cast convDen_pos ξ n
  exact (abs_sub_convergent_le_inv_den ξ n).trans (by rw [one_div]; exact inv_le_one_of_one_le₀ h1)

/-- Positivity of `rootVal s k` for `2 ≤ k`. -/
theorem rootVal_pos {s k : ℕ} (hk : 2 ≤ k) : 0 < rootVal s k := by
  rw [rootVal_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Every convergent of `rootVal s k` is at least `1` when `1 ≤ s`, `2 ≤ k`, and `rootVal s k`
is irrational. -/
theorem rootVal_convergent_ge_one {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) : 1 ≤ ((rootVal s k).convergent n : ℝ) := by
  have hq : (0 : ℝ) < convDen (rootVal s k) n := by exact_mod_cast convDen_pos (rootVal s k) n
  have hle : (convDen (rootVal s k) n : ℝ) ≤ convNum (rootVal s k) n := by
    exact_mod_cast convDen_le_convNum_of_one_le hirr (one_lt_rootVal hs hk).le n
  rw [convergent_cast, one_le_div₀ hq]; exact hle

/-- Reflected geometric sum identity `(x - y) * ∑ x^(s-1-j) y^j = x^s - y^s`. -/
theorem geom_sum₂_reflect_eq (x y : ℝ) (s : ℕ) :
    (x - y) * ∑ j ∈ Finset.range s, x ^ (s - 1 - j) * y ^ j = x ^ s - y ^ s := by
  have hcomm : ∑ j ∈ Finset.range s, x ^ (s - 1 - j) * y ^ j =
      ∑ j ∈ Finset.range s, x ^ j * y ^ (s - 1 - j) := by
    calc ∑ j ∈ Finset.range s, x ^ (s - 1 - j) * y ^ j
      _ = ∑ j ∈ Finset.range s, y ^ j * x ^ (s - 1 - j) :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j ∈ Finset.range s, x ^ j * y ^ (s - 1 - j) := (geom_sum₂_comm x y s).symm
  rw [hcomm]; exact (Commute.all x y).mul_geom_sum₂ s

/-- Factorization of `discriminantTerm s k n` in terms of `rootVal s k - pₙ / qₙ`. -/
theorem discriminantTerm_eq_prod {s k : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (discriminantTerm s k n : ℝ) =
      (convDen (rootVal s k) n : ℝ) ^ s * (rootVal s k - ((rootVal s k).convergent n : ℝ)) *
        ∑ j ∈ Finset.range s,
          (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j := by
  have hq0 : (convDen (rootVal s k) n : ℝ) ≠ 0 := by
    exact_mod_cast (convDen_pos (rootVal s k) n).ne'
  rw [discriminantTerm_def]; push_cast; rw [← rootVal_pow_self hs]
  have hfac : rootVal s k ^ s * (convDen (rootVal s k) n : ℝ) ^ s -
      (convNum (rootVal s k) n : ℝ) ^ s =
      (convDen (rootVal s k) n : ℝ) ^ s *
        (rootVal s k ^ s - ((rootVal s k).convergent n : ℝ) ^ s) := by
    rw [convergent_cast, div_pow]; field_simp
  rw [hfac, ← geom_sum₂_reflect_eq]; ring

theorem sign_discriminantTerm {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (discriminantTerm s k n : ℝ) := by
  rw [discriminantTerm_eq_prod hs n]
  have hq : (0 : ℝ) < (convDen (rootVal s k) n : ℝ) ^ s := by
    have : (0 : ℝ) < convDen (rootVal s k) n := by exact_mod_cast convDen_pos (rootVal s k) n
    positivity
  have hsign := sign_sub_convergent hirr n
  have ha := rootVal_pos hk (s := s)
  have hr : 0 < ((rootVal s k).convergent n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (rootVal_convergent_ge_one hs hk hirr n)
  have hsum : 0 < ∑ j ∈ Finset.range s,
      (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j :=
    Finset.sum_pos (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hs⟩
  rw [show (-1 : ℝ) ^ n * ((convDen (rootVal s k) n : ℝ) ^ s *
      (rootVal s k - ((rootVal s k).convergent n : ℝ)) *
      ∑ j ∈ Finset.range s,
        (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j) =
      ((-1 : ℝ) ^ n * (rootVal s k - ((rootVal s k).convergent n : ℝ))) *
      ((convDen (rootVal s k) n : ℝ) ^ s * ∑ j ∈ Finset.range s,
        (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j) by ring]
  positivity

/-! ### Roth's Theorem Lower Bounds (`main.tex:429-443`) -/

theorem roth_den_ratio_bounded_below {a : ℝ} (halg : IsAlgebraic ℚ a) (hirr : Irrational a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, K ≤ (convDen a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) := by
  obtain ⟨c, hc, hroth⟩ :=
    halg.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub (by linarith : 2 < 2 + ε)
  set C₀ : ℝ := max 1 (|a| + 1)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨c * C₀ ^ (-(2 + ε)), by positivity, fun n ↦ ?_⟩
  have hq : (0 : ℝ) < convDen a n := by exact_mod_cast convDen_pos a n
  have hconv_le : |(a.convergent n : ℝ)| ≤ |a| + 1 := by
    have herr := abs_sub_convergent_le_one a n
    have htri : |(a.convergent n : ℝ)| ≤ |a| + |a - (a.convergent n : ℝ)| := by
      simpa [abs_sub_comm] using abs_add_le a ((a.convergent n : ℝ) - a)
    linarith
  have hH_le : Height.mulHeight₁ (a.convergent n) ≤ C₀ * (convDen a n : ℝ) := by
    refine (Rat.mulHeight₁_le_max_one_abs_mul_den (a.convergent n)).trans ?_
    rw [← convDen_def]
    exact mul_le_mul_of_nonneg_right
      (max_le (le_max_left _ _) (hconv_le.trans (le_max_right _ _))) hq.le
  have hrpow :=
    Real.rpow_le_rpow_of_nonpos (Height.mulHeight₁_pos _) hH_le (by linarith : -(2 + ε) ≤ 0)
  have hlower : c * C₀ ^ (-(2 + ε)) * (convDen a n : ℝ) ^ (-(2 + ε)) ≤
      |(a.convergent n : ℝ) - a| := by
    calc c * C₀ ^ (-(2 + ε)) * (convDen a n : ℝ) ^ (-(2 + ε))
      _ = c * (C₀ * (convDen a n : ℝ)) ^ (-(2 + ε)) := by
          rw [Real.mul_rpow hC₀_pos.le hq.le]; ring
      _ ≤ c * Height.mulHeight₁ (a.convergent n) ^ (-(2 + ε)) := by gcongr
      _ ≤ |(a.convergent n : ℝ) - a| := hroth (a.convergent n) (hirr.ne_rat _).symm
  have hupper : |(a.convergent n : ℝ) - a| < 1 / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ)) := by
    rw [abs_sub_comm]
    exact (abs_sub_convergent_lt_abs_convergent_succ_sub hirr n).trans_eq
      (abs_convergent_succ_sub_convergent hirr n)
  have hq2ε : 0 < (convDen a n : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hq _
  have hmul : c * C₀ ^ (-(2 + ε)) <
      (convDen a n : ℝ) ^ (2 + ε) / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ)) := by
    have hcancel : (convDen a n : ℝ) ^ (-(2 + ε)) * (convDen a n : ℝ) ^ (2 + ε) = 1 := by
      rw [Real.rpow_neg hq.le, inv_mul_cancel₀ hq2ε.ne']
    calc c * C₀ ^ (-(2 + ε))
      _ = c * C₀ ^ (-(2 + ε)) * (convDen a n : ℝ) ^ (-(2 + ε)) * (convDen a n : ℝ) ^ (2 + ε) :=
          by rw [mul_assoc, hcancel, mul_one]
      _ < (1 / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ))) * (convDen a n : ℝ) ^ (2 + ε) :=
          mul_lt_mul_of_pos_right (hlower.trans_lt hupper) hq2ε
      _ = (convDen a n : ℝ) ^ (2 + ε) / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ)) := by ring
  have hpow_split : (convDen a n : ℝ) ^ (2 + ε) =
      (convDen a n : ℝ) * ((convDen a n : ℝ) * (convDen a n : ℝ) ^ ε) := by
    rw [Real.rpow_add hq, Real.rpow_two]; ring
  have hden_ge : (partQuot a (n + 1) : ℝ) * (convDen a n : ℝ) ≤ (convDen a (n + 1) : ℝ) := by
    have hrec : (convDen a (n + 1) : ℝ) =
        (partQuot a (n + 1) : ℝ) * (convDen a n : ℝ) + (prevConvDen a n : ℝ) := by
      exact_mod_cast convDen_succ_eq_partQuot_mul_add hirr n
    have : (0 : ℝ) ≤ prevConvDen a n := Nat.cast_nonneg _
    linarith
  have hb_pos : (0 : ℝ) < partQuot a (n + 1) := by exact_mod_cast partQuot_succ_pos hirr n
  have hq1_pos : (0 : ℝ) < convDen a (n + 1) := by exact_mod_cast convDen_pos a (n + 1)
  calc c * C₀ ^ (-(2 + ε))
    _ ≤ (convDen a n : ℝ) ^ (2 + ε) / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ)) := hmul.le
    _ = ((convDen a n : ℝ) * (convDen a n : ℝ) ^ ε) / (convDen a (n + 1) : ℝ) := by
        rw [hpow_split]; field_simp
    _ ≤ ((convDen a n : ℝ) * (convDen a n : ℝ) ^ ε) /
        ((partQuot a (n + 1) : ℝ) * (convDen a n : ℝ)) := by gcongr
    _ = (convDen a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) := by field_simp

private theorem div_add_two_ge_div_three {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : 1 ≤ b) :
    x / (b : ℝ) / 3 ≤ x / ((b : ℝ) + 2) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb3 : (b : ℝ) + 2 ≤ 3 * (b : ℝ) := by linarith
  calc x / (b : ℝ) / 3 = x / (3 * (b : ℝ)) := by ring
    _ ≤ x / ((b : ℝ) + 2) := by gcongr

theorem roth_den_ratio_add_two_bounded_below {a : ℝ} (halg : IsAlgebraic ℚ a)
    (hirr : Irrational a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, K ≤ (convDen a n : ℝ) ^ ε / ((partQuot a (n + 1) : ℝ) + 2) := by
  obtain ⟨K, hK, hbd⟩ := roth_den_ratio_bounded_below halg hirr hε
  exact ⟨K / 3, by positivity, fun n ↦ (div_le_div_of_nonneg_right (hbd n) (by norm_num)).trans
    (div_add_two_ge_div_three (by positivity) (partQuot_succ_pos hirr n))⟩

theorem roth_ratio_bounded_below {a : ℝ} (halg : IsAlgebraic ℚ a) (hirr : Irrational a)
    (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, K ≤ (convNum a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) := by
  obtain ⟨K, hK, hbd⟩ := roth_den_ratio_bounded_below halg hirr hε
  refine ⟨K, hK, fun n ↦ ?_⟩
  have hle : (convDen a n : ℝ) ≤ (convNum a n : ℝ) := by
    exact_mod_cast convDen_le_convNum_of_one_le hirr ha n
  have hb_pos : (0 : ℝ) < partQuot a (n + 1) := by exact_mod_cast partQuot_succ_pos hirr n
  exact (hbd n).trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hε.le) hb_pos.le)

theorem roth_ratio_add_two_bounded_below {a : ℝ} (halg : IsAlgebraic ℚ a)
    (hirr : Irrational a) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, K ≤ (convNum a n : ℝ) ^ ε / ((partQuot a (n + 1) : ℝ) + 2) := by
  obtain ⟨K, hK, hbd⟩ := roth_ratio_bounded_below halg hirr ha hε
  refine ⟨K / 3, by positivity, fun n ↦ ?_⟩
  have hle : (0 : ℝ) ≤ convNum a n := by
    have h1 := convDen_le_convNum_of_one_le hirr ha n
    have hq : (0 : ℝ) ≤ convDen a n := Nat.cast_nonneg _
    linarith [show (convDen a n : ℝ) ≤ convNum a n by exact_mod_cast h1]
  exact (div_le_div_of_nonneg_right (hbd n) (by norm_num)).trans
    (div_add_two_ge_div_three (Real.rpow_nonneg hle _) (partQuot_succ_pos hirr n))

theorem roth_ratio_bounded_below_of_pos {a : ℝ} (halg : IsAlgebraic ℚ a) (hirr : Irrational a)
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → K ≤ (convNum a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) := by
  obtain ⟨K, hK, hbd⟩ := roth_den_ratio_bounded_below halg hirr hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_den_convergent hirr).eventually_ge_atTop
    (Nat.ceil (2 / a) + 1))
  set c₀ : ℝ := min (a / 2) (1 / (convDen a N : ℝ))
  have hqN_pos : (0 : ℝ) < convDen a N := by exact_mod_cast convDen_pos a N
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨K * c₀ ^ ε, by positivity, fun n hn ↦ ?_⟩
  have hq_pos : (0 : ℝ) < convDen a n := by exact_mod_cast convDen_pos a n
  have hpn_ge : c₀ * (convDen a n : ℝ) ≤ (convNum a n : ℝ) := by
    rcases le_or_gt N n with hNn | hnN
    · have hceil : 2 / a < (convDen a n : ℝ) := by
        have h1 : (Nat.ceil (2 / a) + 1 : ℝ) ≤ convDen a n := by
          rw [convDen_def]; exact_mod_cast hN n hNn
        linarith [Nat.le_ceil (2 / a)]
      have herr := abs_sub_convergent_le_inv_den a n
      have herr2 : 1 / (convDen a n : ℝ) < a / 2 := by
        rw [div_lt_iff₀ hq_pos]; linarith [(div_lt_iff₀ ha).mp hceil]
      have hconv_ge : a / 2 ≤ (a.convergent n : ℝ) := by linarith [(abs_sub_le_iff.mp herr).1]
      rw [convergent_cast, le_div_iff₀ hq_pos] at hconv_ge
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hq_pos.le).trans hconv_ge
    · have hmono : (convDen a n : ℝ) ≤ (convDen a N : ℝ) := by
        rw [convDen_def, convDen_def]; exact_mod_cast Real.monotone_den_convergent a hnN.le
      have hp1 : (1 : ℝ) ≤ convNum a n := by exact_mod_cast convNum_pos_of_pos hirr ha hn
      calc c₀ * (convDen a n : ℝ) ≤ (1 / (convDen a N : ℝ)) * (convDen a n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
        _ ≤ (1 / (convDen a N : ℝ)) * (convDen a N : ℝ) := by gcongr
        _ = 1 := one_div_mul_cancel hqN_pos.ne'
        _ ≤ (convNum a n : ℝ) := hp1
  have hrpow := Real.rpow_le_rpow (mul_nonneg hc₀.le hq_pos.le) hpn_ge hε.le
  rw [Real.mul_rpow hc₀.le hq_pos.le] at hrpow
  have hb_pos : (0 : ℝ) < partQuot a (n + 1) := by exact_mod_cast partQuot_succ_pos hirr n
  calc K * c₀ ^ ε ≤ ((convDen a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ)) * c₀ ^ ε :=
        mul_le_mul_of_nonneg_right (hbd n) (by positivity)
    _ = c₀ ^ ε * (convDen a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) := by ring
    _ ≤ (convNum a n : ℝ) ^ ε / (partQuot a (n + 1) : ℝ) :=
        div_le_div_of_nonneg_right hrpow hb_pos.le

end Papers.arxiv_2208_14354

end
