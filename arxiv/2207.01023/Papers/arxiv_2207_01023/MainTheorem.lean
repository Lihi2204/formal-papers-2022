module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.MatrixAux
public import Papers.arxiv_2207_01023.ProjectivePlaneColoring

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Asymptotics for `arXiv:2207.01023`

Main bounds on $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r+1)s + t})$, the exact formula at
multiples of $r + 1$, the asymptotic limit of $\mathrm{achr}(K_{r^2 + r + 1} \square K_q) / q$,
and the general rational-limit conjecture from Mirko Horňák, *"On the achromatic number of the
Cartesian product of two complete graphs"* (`arXiv:2207.01023`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_01023.theorem_main_lower`: lower bound
  $(r^2 + r + 1)s + t \le \mathrm{achr}(K_{r^2 + r + 1} \square K_{(r+1)s + t})$.
- `Papers.arxiv_2207_01023.theorem_main_upper`: upper bound
  $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r+1)s + t}) \le (r^2 + r + 1)s + r t$ for
  $t \le r$.
- `Papers.arxiv_2207_01023.theorem_main`: combined two-sided bound on
  $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r+1)s + t})$.
- `Papers.arxiv_2207_01023.theorem_main_nonvacuity`: unconditional joint non-vacuity witness
  for `theorem_main` using the Fano plane of order `2`.
- `Papers.arxiv_2207_01023.corollary_even_block`: exact equality
  $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r+1)s}) = (r^2 + r + 1)s$.
- `Papers.arxiv_2207_01023.theorem_as`: asymptotic limit
  $\lim_{q \to \infty} \mathrm{achr}(K_{r^2 + r + 1} \square K_q) / q = (r^2 + r + 1)/(r + 1)$.
- `Papers.arxiv_2207_01023.theorem_as_rat`: rational-cast form of `theorem_as`.
- `Papers.arxiv_2207_01023.theorem_as_nonvacuity`: unconditional non-vacuity witness for
  `theorem_as` using the Fano plane of order `2`.
- `Papers.arxiv_2207_01023.conjecture_limit`: recall of the open rational-limit conjecture
  `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`.
- `Papers.arxiv_2207_01023.conjecture_limit_iff`: equivalence between `conjecture_limit` and
  the `achrCompleteProd`-based statement.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 6 (`\label{main}`, `main.tex:232-237`): `theorem_main_lower`, `theorem_main_upper`,
  `theorem_main`, and `theorem_main_nonvacuity`.
- Corollary 7 (`main.tex:284-289`): `corollary_even_block`.
- Theorem 8 (`\label{as}`, `main.tex:297-302`): `theorem_as`, `theorem_as_rat`, and
  `theorem_as_nonvacuity`.
- Conjecture 1 (`\label{cj}`, `main.tex:316-318`): `conjecture_limit` and `conjecture_limit_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Main Bounds on $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r + 1)s + t})$ -/

private lemma add_one_le_of_cube_add_one_le {r s : ℕ} (hr : 2 ≤ r) (hs : r ^ 3 + 1 ≤ s) :
    r + 1 ≤ s := by
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hr3 : r ^ 2 ≤ r ^ 3 := by nlinarith
  omega

private lemma two_mul_plane_sub_one_le_mul {r s : ℕ} (hr : 2 ≤ r) (hs : r ^ 3 + 1 ≤ s) :
    2 * (r ^ 2 + r + 1) - 1 ≤ (r + 1) * s := by
  have hr2 : r ^ 2 ≤ r ^ 3 := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 4 := by nlinarith
  have h4 : 2 * r ^ 2 + 2 * r + 1 ≤ r ^ 4 + r ^ 3 + r + 1 := by nlinarith
  have hmul : r ^ 4 + r ^ 3 + r + 1 ≤ (r + 1) * s := by nlinarith
  omega

/-- Lower bound `(r ^ 2 + r + 1) * s + t ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t)`
when `r` is a finite projective plane order and `r ^ 3 + 1 ≤ s`. -/
theorem theorem_main_lower {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r ^ 3 + 1 ≤ s)
    (t : ℕ) :
    (r ^ 2 + r + 1) * s + t ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) := by
  have hr2 : 2 ≤ r := two_le_of_isProjectivePlaneOrder hr
  have hrs : r + 1 ≤ s := add_one_le_of_cube_add_one_le hr2 hs
  have hp3 : 3 ≤ r ^ 2 + r + 1 := by nlinarith
  have hq : 2 * (r ^ 2 + r + 1) - 1 ≤ (r + 1) * s :=
    two_mul_plane_sub_one_le_mul hr2 hs
  obtain ⟨C, hC, hM⟩ := lemma_fppl_part1 hr hrs
  have hle := le_achrCompleteProd_add_of_matStarClass hp3 hq hM t
  rwa [hC] at hle

/-- Upper bound `achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ≤ (r ^ 2 + r + 1) * s + r * t`
when `r` is a finite projective plane order, `r ^ 3 + 1 ≤ s`, and `t ≤ r`. -/
theorem theorem_main_upper {r s t : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r ^ 3 + 1 ≤ s)
    (ht : t ≤ r) :
    achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ≤ (r ^ 2 + r + 1) * s + r * t := by
  have hr2 : 2 ≤ r := two_le_of_isProjectivePlaneOrder hr
  have hrs : r + 1 ≤ s := add_one_le_of_cube_add_one_le hr2 hs
  set p := r ^ 2 + r + 1
  set q := (r + 1) * s + t
  set a := achrCompleteProd p q
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hq1 : 1 ≤ q := by dsimp [q]; nlinarith
  have hlow : p * s + t ≤ a := theorem_main_lower hr hs t
  have ha_pos : 0 < a := by
    have hps : 0 < p * s := by dsimp [p]; nlinarith
    omega
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd hp1 hq1
  change M ∈ MatClass p q (Finset.univ : Finset (Fin a)) at hM
  let C : Finset (Fin a) := Finset.univ
  have hC_ne : C.Nonempty := ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
  let freqs : Finset ℕ := C.image (SimpleGraph.boxMatrixFreq M)
  have hfreqs_ne : freqs.Nonempty := hC_ne.image _
  let l : ℕ := freqs.min' hfreqs_ne
  have hl : IsMinColorFreq C M l := by
    rw [isMinColorFreq_iff]
    refine ⟨?_, fun c hc ↦ Finset.min'_le freqs _ (Finset.mem_image_of_mem _ hc)⟩
    obtain ⟨c, hc, hfc⟩ := Finset.mem_image.mp (Finset.min'_mem freqs hfreqs_ne)
    exact ⟨c, hc, hfc⟩
  have hC_card : C.card = a := by simp [C]
  have hlmul : l * a ≤ p * q := lemma_opt_part2_mul hC_card hM hl
  have hpart3 : a ≤ l * (p + q - l - 1) + 1 := lemma_opt_part3 hp1 hq1 hC_card hM hl
  have hl_le : l ≤ r + 1 := by
    have hps_le_a : p * s ≤ a := by omega
    have h1 : l * (p * s) ≤ l * a := Nat.mul_le_mul_left l hps_le_a
    have h2 : l * (p * s) ≤ p * ((r + 1) * s + t) := le_trans h1 hlmul
    have hts : t < s := by omega
    have hp_pos : 0 < p := hp1
    by_contra hlt
    have hl2 : r + 2 ≤ l := by omega
    have h3 : (r + 2) * (p * s) ≤ l * (p * s) := Nat.mul_le_mul_right (p * s) hl2
    have h4 : (r + 2) * (p * s) = p * ((r + 1) * s + s) := by ring
    have h5 : p * ((r + 1) * s + s) ≤ p * ((r + 1) * s + t) := by omega
    have h6 : (r + 1) * s + s ≤ (r + 1) * s + t := Nat.le_of_mul_le_mul_left h5 hp_pos
    omega
  by_cases hleq : l = r + 1
  · rw [hleq] at hlmul
    have hprod :
        (r ^ 2 + r + 1) * ((r + 1) * s + t) =
          (r + 1) * ((r ^ 2 + r + 1) * s + r * t) + t := by ring
    have h1 : (r + 1) * a ≤ (r + 1) * ((r ^ 2 + r + 1) * s + r * t) + t := by
      simpa [p, q, hprod] using hlmul
    have h2 : (r + 1) * a < (r + 1) * ((r ^ 2 + r + 1) * s + r * t + 1) := by
      have h3 : (r + 1) * ((r ^ 2 + r + 1) * s + r * t + 1) =
          (r + 1) * ((r ^ 2 + r + 1) * s + r * t) + (r + 1) := by ring
      omega
    have h4 : a < (r ^ 2 + r + 1) * s + r * t + 1 :=
      Nat.lt_of_mul_lt_mul_left h2
    dsimp [p]
    omega
  · have hlr : l ≤ r := by omega
    set K := r ^ 2 + (r + 1) * s + t
    have hsub : p + q - l - 1 = K + (r - l) := by
      dsimp [p, q, K]
      omega
    have hlK : l ≤ K := by
      have hrr2 : r ≤ r ^ 2 := by nlinarith
      dsimp [K]
      omega
    have hpoly : l * (K + (r - l)) ≤ r * K := by
      have hmul : l * (r - l) ≤ K * (r - l) := Nat.mul_le_mul_right (r - l) hlK
      calc
        l * (K + (r - l)) = l * K + l * (r - l) := by ring
        _ ≤ l * K + K * (r - l) := Nat.add_le_add_left hmul (l * K)
        _ = (l + (r - l)) * K := by ring
        _ = r * K := by rw [Nat.add_sub_of_le hlr]
    have ha_le : a ≤ r * K + 1 := by
      rw [hsub] at hpart3
      omega
    have hid1 : r * K + 1 = (r ^ 3 + 1) + r * (r + 1) * s + r * t := by
      dsimp [K]
      ring
    have hid2 : s + r * (r + 1) * s + r * t = (r ^ 2 + r + 1) * s + r * t := by ring
    dsimp [p]
    calc
      a ≤ r * K + 1 := ha_le
      _ = (r ^ 3 + 1) + r * (r + 1) * s + r * t := hid1
      _ ≤ s + r * (r + 1) * s + r * t := by gcongr
      _ = (r ^ 2 + r + 1) * s + r * t := hid2

/-- Two-sided bounds on `achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t)` for any finite
projective plane order `r`, `r ^ 3 + 1 ≤ s`, and `t ≤ r`. -/
theorem theorem_main {r s t : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r ^ 3 + 1 ≤ s)
    (ht : t ≤ r) :
    (r ^ 2 + r + 1) * s + t ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ∧
      achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ≤ (r ^ 2 + r + 1) * s + r * t :=
  ⟨theorem_main_lower hr hs t, theorem_main_upper hr hs ht⟩

/-- Non-vacuity witness for `theorem_main` instantiated at the Fano plane order `r = 2`,
`s = 9`, and `t = 1`. -/
theorem theorem_main_nonvacuity :
    ∃ r s t : ℕ, IsProjectivePlaneOrder r ∧ r ^ 3 + 1 ≤ s ∧ t ≤ r ∧
      (r ^ 2 + r + 1) * s + t ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ∧
      achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s + t) ≤ (r ^ 2 + r + 1) * s + r * t := by
  refine ⟨2, 9, 1, fano_isProjectivePlaneOrder, by omega, by omega, ?_⟩
  exact theorem_main fano_isProjectivePlaneOrder (by omega) (by omega)

/-- Exact achromatic number formula at multiples `(r + 1) * s` when `r` is a finite projective
plane order and `r ^ 3 + 1 ≤ s`. -/
theorem corollary_even_block {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r ^ 3 + 1 ≤ s) :
    achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s) = (r ^ 2 + r + 1) * s := by
  have h := theorem_main hr hs (Nat.zero_le r)
  simp only [Nat.add_zero, Nat.mul_zero] at h
  omega

/-! ### 2. Asymptotic Limit and Rational-Limit Conjecture -/

/-- Asymptotic limit of `achrCompleteProd (r ^ 2 + r + 1) q / q` as `q → ∞` when `r` is a finite
projective plane order. -/
theorem theorem_as {r : ℕ} (hr : IsProjectivePlaneOrder r) :
    Filter.Tendsto
      (fun q : ℕ ↦ (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) / (q : ℝ))
      Filter.atTop
      (nhds (((r ^ 2 + r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) := by
  set L : ℝ := ((r ^ 2 + r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hr2 : 2 ≤ r := two_le_of_isProjectivePlaneOrder hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have h_lo_lim : Filter.Tendsto (fun q : ℕ ↦ L * (1 - (r : ℝ) / (q : ℝ)))
      Filter.atTop (nhds L) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)
    have h1 : Filter.Tendsto (fun q : ℕ ↦ L * (1 - (r : ℝ) / (q : ℝ)))
        Filter.atTop (nhds (L * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa using h1
  have h_hi_lim : Filter.Tendsto (fun q : ℕ ↦ L + (r : ℝ) ^ 2 / (q : ℝ))
      Filter.atTop (nhds L) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ) ^ 2)
    have h1 : Filter.Tendsto (fun q : ℕ ↦ L + (r : ℝ) ^ 2 / (q : ℝ))
        Filter.atTop (nhds (L + 0)) :=
      tendsto_const_nhds.add h0
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ((r + 1) * (r ^ 3 + 1))] with q hq
    have hq_pos_nat : 0 < q := by
      have hpos : 0 < (r + 1) * (r ^ 3 + 1) := by positivity
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    set s := q / (r + 1)
    set t := q % (r + 1)
    have hst : (r + 1) * s + t = q := Nat.div_add_mod q (r + 1)
    have hs : r ^ 3 + 1 ≤ s :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by simpa [Nat.mul_comm] using hq)
    have ht : t ≤ r := Nat.lt_succ_iff.mp (Nat.mod_lt q (Nat.succ_pos r))
    have hmain := theorem_main_lower hr hs t
    rw [hst] at hmain
    have hlow_nat : (r ^ 2 + r + 1) * s ≤ achrCompleteProd (r ^ 2 + r + 1) q :=
      le_trans (Nat.le_add_right _ t) hmain
    have hst_R : ((r + 1 : ℕ) : ℝ) * (s : ℝ) + (t : ℝ) = (q : ℝ) := by exact_mod_cast hst
    have ht_R : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht
    have hlow_R : ((r ^ 2 + r + 1 : ℕ) : ℝ) * (s : ℝ) ≤
        (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) := by
      exact_mod_cast hlow_nat
    have hqr_le : (q : ℝ) - (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (s : ℝ) := by linarith
    have hp_nonneg : (0 : ℝ) ≤ ((r ^ 2 + r + 1 : ℕ) : ℝ) := by positivity
    have hnum_le : ((r ^ 2 + r + 1 : ℕ) : ℝ) * ((q : ℝ) - (r : ℝ)) ≤
        ((r + 1 : ℕ) : ℝ) * (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) := by
      calc
        ((r ^ 2 + r + 1 : ℕ) : ℝ) * ((q : ℝ) - (r : ℝ))
          ≤ ((r ^ 2 + r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hqr_le hp_nonneg
        _ = ((r + 1 : ℕ) : ℝ) * (((r ^ 2 + r + 1 : ℕ) : ℝ) * (s : ℝ)) := by ring
        _ ≤ ((r + 1 : ℕ) : ℝ) * (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) :=
            mul_le_mul_of_nonneg_left hlow_R hr1_pos.le
    have h_eq : L * (1 - (r : ℝ) / (q : ℝ)) =
        (((r ^ 2 + r + 1 : ℕ) : ℝ) * ((q : ℝ) - (r : ℝ))) / (((r + 1 : ℕ) : ℝ) * (q : ℝ)) := by
      dsimp [L]
      field_simp
    rw [h_eq, div_le_div_iff₀ (mul_pos hr1_pos hq_pos) hq_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop ((r + 1) * (r ^ 3 + 1))] with q hq
    have hq_pos_nat : 0 < q := by
      have hpos : 0 < (r + 1) * (r ^ 3 + 1) := by positivity
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    set s := q / (r + 1)
    set t := q % (r + 1)
    have hst : (r + 1) * s + t = q := Nat.div_add_mod q (r + 1)
    have hs : r ^ 3 + 1 ≤ s :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by simpa [Nat.mul_comm] using hq)
    have ht : t ≤ r := Nat.lt_succ_iff.mp (Nat.mod_lt q (Nat.succ_pos r))
    have hmain := theorem_main_upper hr hs ht
    rw [hst] at hmain
    have hrt_le : r * t ≤ r ^ 2 := by
      calc
        r * t ≤ r * r := Nat.mul_le_mul_left r ht
        _ = r ^ 2 := by ring
    have hupp_nat : achrCompleteProd (r ^ 2 + r + 1) q ≤ (r ^ 2 + r + 1) * s + r ^ 2 := by
      omega
    have hst_R : ((r + 1 : ℕ) : ℝ) * (s : ℝ) + (t : ℝ) = (q : ℝ) := by exact_mod_cast hst
    have hupp_R : (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) ≤
        ((r ^ 2 + r + 1 : ℕ) : ℝ) * (s : ℝ) + (r : ℝ) ^ 2 := by
      exact_mod_cast hupp_nat
    have hs_le_q : ((r + 1 : ℕ) : ℝ) * (s : ℝ) ≤ (q : ℝ) := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      linarith
    have hp_nonneg : (0 : ℝ) ≤ ((r ^ 2 + r + 1 : ℕ) : ℝ) := by positivity
    have hnum_le :
        ((r + 1 : ℕ) : ℝ) * (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) ≤
          ((r ^ 2 + r + 1 : ℕ) : ℝ) * (q : ℝ) + ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      calc
        ((r + 1 : ℕ) : ℝ) * (achrCompleteProd (r ^ 2 + r + 1) q : ℝ)
          ≤ ((r + 1 : ℕ) : ℝ) * (((r ^ 2 + r + 1 : ℕ) : ℝ) * (s : ℝ) + (r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hupp_R hr1_pos.le
        _ = ((r ^ 2 + r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (s : ℝ)) +
            ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by ring
        _ ≤ ((r ^ 2 + r + 1 : ℕ) : ℝ) * (q : ℝ) + ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hs_le_q hp_nonneg) _
    have h_eq : L + (r : ℝ) ^ 2 / (q : ℝ) =
        (((r ^ 2 + r + 1 : ℕ) : ℝ) * (q : ℝ) + ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2) /
          (((r + 1 : ℕ) : ℝ) * (q : ℝ)) := by
      dsimp [L]
      field_simp
    rw [h_eq, div_le_div_iff₀ hq_pos (mul_pos hr1_pos hq_pos)]
    nlinarith

/-- Rational-limit form of `theorem_as` with limit cast from `ℚ` to `ℝ`. -/
theorem theorem_as_rat {r : ℕ} (hr : IsProjectivePlaneOrder r) :
    Filter.Tendsto
      (fun q : ℕ ↦ (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) / (q : ℝ))
      Filter.atTop
      (nhds ((((r ^ 2 + r + 1 : ℚ) / (r + 1 : ℚ) : ℚ) : ℝ))) := by
  have hcast :
      ((((r ^ 2 + r + 1 : ℚ) / (r + 1 : ℚ) : ℚ) : ℝ)) =
        ((r ^ 2 + r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact theorem_as hr

/-- Non-vacuity witness for `theorem_as` instantiated at the Fano plane order `r = 2`. -/
theorem theorem_as_nonvacuity :
    ∃ r : ℕ, IsProjectivePlaneOrder r ∧
      Filter.Tendsto
        (fun q : ℕ ↦ (achrCompleteProd (r ^ 2 + r + 1) q : ℝ) / (q : ℝ))
        Filter.atTop
        (nhds (((r ^ 2 + r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) :=
  ⟨2, fano_isProjectivePlaneOrder, theorem_as fano_isProjectivePlaneOrder⟩

/-- The open rational-limit conjecture for $\mathrm{achr}(K_p \square K_q) / q$, recalled from
`SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`. -/
abbrev conjecture_limit : Prop := SimpleGraph.CompleteBoxProductAchromaticLimitConjecture

/-- Equivalence between `conjecture_limit` and its formulation in terms of
`achrCompleteProd`. -/
theorem conjecture_limit_iff :
    conjecture_limit ↔
      ∀ p : ℕ, 1 ≤ p →
        ∃ L : ℚ,
          Filter.Tendsto
            (fun q : ℕ ↦ (achrCompleteProd p q : ℝ) / (q : ℝ))
            Filter.atTop (nhds (L : ℝ)) := by
  rw [conjecture_limit, SimpleGraph.completeBoxProductAchromaticLimitConjecture_iff]
  simp_rw [← achrCompleteProd_def]

end Papers.arxiv_2207_01023
