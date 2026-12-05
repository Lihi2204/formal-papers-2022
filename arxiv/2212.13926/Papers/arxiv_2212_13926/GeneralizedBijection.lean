module

/- Source paper attribution (adapted work):
   Adapted from: Darlison Nyirenda, "A note on Andrews-MacMahon theorem",
   arXiv:2212.13926, https://arxiv.org/abs/2212.13926.
   Copyright (c) 2022 Darlison Nyirenda, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_13926.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Bijection Mapping in Section 2 of Nyirenda's Paper

This module implements the modular multiplicity decomposition and forward multiplicity map
from Section 2 of Darlison Nyirenda's *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`):

- **Modular multiplicity decomposition (`nyirendaSplitV`, `nyirendaK`, `nyirendaG`)**:
  decomposes each multiplicity $h_i$ as $h_i = k_i + g_i$ with $k_i = (p r + a) v_i$,
  $0 \le v_i < p$, and $p \mid g_i$, establishing existence and uniqueness (`nyirendaSplit_unique`).
- **Forward multiplicity sequence (`nyirendaForwardMult`)**: constructs the target multiplicities
  $d_f$ for $f \ge 1$, proves exact agreement with every branch in Section 2 of `main.tex`,
  establishes a finite support bound (`nyirendaForwardMult_eq_zero_of_gt`), and verifies that
  the resulting parts belong to `nyirendaPartSet`
  (`mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult`).

## Main declarations

- `Papers.arxiv_2212_13926.nyirendaSplitV`, `Papers.arxiv_2212_13926.nyirendaK`,
  `Papers.arxiv_2212_13926.nyirendaG`, `Papers.arxiv_2212_13926.nyirendaSplit_unique`
- `Papers.arxiv_2212_13926.nyirendaForwardMult`,
  `Papers.arxiv_2212_13926.nyirendaForwardMult_neg_shift`,
  `Papers.arxiv_2212_13926.nyirendaForwardMult_mul_p_add`,
  `Papers.arxiv_2212_13926.nyirendaForwardMult_mul_sub`,
  `Papers.arxiv_2212_13926.nyirendaForwardMult_piecewise`
- `Papers.arxiv_2212_13926.nyirendaForwardMult_eq_zero_of_gt`,
  `Papers.arxiv_2212_13926.mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult`

## Source correspondence

Source file: `main.tex`:

- Lines 96–99: `nyirendaSplitV` ($v_i$), `nyirendaK` ($k_i$), `nyirendaG` ($g_i$),
  and `nyirendaSplit_unique`.
- Lines 100–112: `nyirendaForwardMult`, `nyirendaForwardMult_neg_shift`,
  `nyirendaForwardMult_mul_p_add`, and `nyirendaForwardMult_mul_sub`.
- Lines 114–132: `nyirendaForwardMult_piecewise` and
  `mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult`.

## Formalization Notes

None in Section 2 (see `BijectionProof.lean` and `README.md#formalization-notes` for Section 3, line
214).
-/

public section

namespace Papers.arxiv_2212_13926

/-! ### Modular Decomposition of Multiplicities -/

/-- The least nonnegative residue `v_i ∈ {0, ..., p - 1}` of `a⁻¹ * h [MOD p]`. -/
def nyirendaSplitV (a p h : ℕ) : ℕ :=
  ((h : ZMod p) * (a : ZMod p)⁻¹).val

/-- Definitional unfolding of `nyirendaSplitV`. -/
theorem nyirendaSplitV_def (a p h : ℕ) :
    nyirendaSplitV a p h = ((h : ZMod p) * (a : ZMod p)⁻¹).val :=
  by rfl

/-- At `h = 0`, `nyirendaSplitV a p 0 = 0`. -/
@[simp]
theorem nyirendaSplitV_zero (a p : ℕ) : nyirendaSplitV a p 0 = 0 := by
  simp [nyirendaSplitV]

/-- For `0 < p`, `nyirendaSplitV a p h < p`. -/
theorem nyirendaSplitV_lt {a p : ℕ} (hp : 0 < p) (h : ℕ) : nyirendaSplitV a p h < p := by
  have : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _

/-- Multiplication by `a` recovers `h` modulo `p` when `Nat.Coprime a p`. -/
theorem nyirendaSplitV_mul_modEq {a p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p) (h : ℕ) :
    nyirendaSplitV a p h * a ≡ h [MOD p] := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  dsimp [nyirendaSplitV]
  have hcomm : (a : ZMod p)⁻¹ * (a : ZMod p) = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one a hcop]
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, hcomm, mul_one]

/-- Uniqueness of the residue `v < p` satisfying `v * a ≡ h [MOD p]`. -/
theorem nyirendaSplitV_unique {a p h v : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p)
    (hv : v < p) (hmod : v * a ≡ h [MOD p]) :
    v = nyirendaSplitV a p h := by
  have : NeZero p := ⟨hp.ne'⟩
  dsimp [nyirendaSplitV]
  have hzv : (v : ZMod p) * (a : ZMod p) = (h : ZMod p) := by
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff (v * a) h p).mpr hmod
  have hzeq : (v : ZMod p) = (h : ZMod p) * (a : ZMod p)⁻¹ := by
    calc
      (v : ZMod p) = (v : ZMod p) * ((a : ZMod p) * (a : ZMod p)⁻¹) := by
          rw [ZMod.coe_mul_inv_eq_one a hcop, mul_one]
      _ = ((v : ZMod p) * (a : ZMod p)) * (a : ZMod p)⁻¹ := by ring
      _ = (h : ZMod p) * (a : ZMod p)⁻¹ := by rw [hzv]
  rw [← hzeq, ZMod.val_natCast_of_lt hv]

/-- The `(p * r + a)`-multiple part `k_i = (p * r + a) * v_i` of multiplicity `h`. -/
def nyirendaK (a p r h : ℕ) : ℕ :=
  (p * r + a) * nyirendaSplitV a p h

/-- Definitional unfolding of `nyirendaK`. -/
theorem nyirendaK_def (a p r h : ℕ) :
    nyirendaK a p r h = (p * r + a) * nyirendaSplitV a p h :=
  by rfl

/-- At `h = 0`, `nyirendaK a p r 0 = 0`. -/
@[simp]
theorem nyirendaK_zero (a p r : ℕ) : nyirendaK a p r 0 = 0 := by
  simp [nyirendaK]

/-- The `p`-divisible remainder `g_i = h - k_i` of multiplicity `h`. -/
def nyirendaG (a p r h : ℕ) : ℕ :=
  h - nyirendaK a p r h

/-- Definitional unfolding of `nyirendaG`. -/
theorem nyirendaG_def (a p r h : ℕ) :
    nyirendaG a p r h = h - nyirendaK a p r h :=
  by rfl

/-- At `h = 0`, `nyirendaG a p r 0 = 0`. -/
@[simp]
theorem nyirendaG_zero (a p r : ℕ) : nyirendaG a p r 0 = 0 := by
  simp [nyirendaG]

/-- Under the `nyirendaMulSet` lower-bound condition at `h`, `nyirendaK a p r h ≤ h`. -/
theorem nyirendaK_le_of_cond {a p r h : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p)
    (hcond : ∀ j ∈ Finset.range p, h ≡ j * a [MOD p] → j * (p * r + a) ≤ h) :
    nyirendaK a p r h ≤ h := by
  have hvlt : nyirendaSplitV a p h < p := nyirendaSplitV_lt hp h
  have hmod : h ≡ nyirendaSplitV a p h * a [MOD p] := (nyirendaSplitV_mul_modEq hp hcop h).symm
  simpa [nyirendaK, mul_comm] using hcond (nyirendaSplitV a p h) (Finset.mem_range.mpr hvlt) hmod

/-- When `nyirendaK a p r h ≤ h`, `nyirendaK` and `nyirendaG` sum back to `h`. -/
theorem nyirendaK_add_nyirendaG {a p r h : ℕ} (hle : nyirendaK a p r h ≤ h) :
    nyirendaK a p r h + nyirendaG a p r h = h := by
  dsimp [nyirendaG]
  omega

/-- When `nyirendaK a p r h ≤ h`, `p` divides `nyirendaG a p r h`. -/
theorem p_dvd_nyirendaG {a p r h : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p)
    (hle : nyirendaK a p r h ≤ h) :
    p ∣ nyirendaG a p r h := by
  rw [nyirendaG, ← Nat.modEq_iff_dvd' hle]
  have hv := nyirendaSplitV_mul_modEq hp hcop h
  have hpr : (p * r + a) * nyirendaSplitV a p h ≡ nyirendaSplitV a p h * a [MOD p] := by
    rw [Nat.ModEq, add_mul, mul_assoc, Nat.mul_add_mod, mul_comm a]
  exact hpr.trans hv

/-- Uniqueness of the decomposition `h = (p * r + a) * v + g` with `v < p` and `p ∣ g`. -/
theorem nyirendaSplit_unique {a p r h v g : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p)
    (hv : v < p) (hg : p ∣ g) (heq : (p * r + a) * v + g = h) :
    v = nyirendaSplitV a p h ∧
      (p * r + a) * v = nyirendaK a p r h ∧
      g = nyirendaG a p r h := by
  have hmod : v * a ≡ h [MOD p] := by
    rw [← heq, Nat.ModEq, add_mul, mul_assoc, mul_comm a v]
    obtain ⟨m, rfl⟩ := hg
    rw [add_assoc, Nat.mul_add_mod]
    simp [Nat.add_mod, Nat.mul_mod_right]
  have hv_eq := nyirendaSplitV_unique hp hcop hv hmod
  refine ⟨hv_eq, by simp [nyirendaK, hv_eq], ?_⟩
  rw [nyirendaG, nyirendaK, ← hv_eq, ← heq]
  omega

/-! ### Forward Multiplicity Map `φ` (`lines 100–132`) -/

/-- Forward multiplicity sequence `d_f` of the generalized bijection `φ`. -/
def nyirendaForwardMult (a p r : ℕ) (h : ℕ → ℕ) (f : ℕ) : ℕ :=
  if f = 0 then 0
  else if p * r + a ∣ f then
    nyirendaK a p r (h (f / (p * r + a))) / (p * r + a) + nyirendaG a p r (h f)
  else if p ∣ f then
    nyirendaG a p r (h (f / p)) / p
  else 0

/-- Definitional unfolding of `nyirendaForwardMult`. -/
theorem nyirendaForwardMult_def (a p r : ℕ) (h : ℕ → ℕ) (f : ℕ) :
    nyirendaForwardMult a p r h f =
      if f = 0 then 0
      else if p * r + a ∣ f then
        nyirendaK a p r (h (f / (p * r + a))) / (p * r + a) + nyirendaG a p r (h f)
      else if p ∣ f then
        nyirendaG a p r (h (f / p)) / p
      else 0 :=
  by rfl

/-- At `f = 0`, `nyirendaForwardMult a p r h 0 = 0`. -/
@[simp]
theorem nyirendaForwardMult_zero (a p r : ℕ) (h : ℕ → ℕ) :
    nyirendaForwardMult a p r h 0 = 0 := by
  simp [nyirendaForwardMult]

/-- Evaluation of `nyirendaForwardMult` on nonzero multiples of `p * r + a`. -/
theorem nyirendaForwardMult_of_Q_dvd (a p r : ℕ) (h : ℕ → ℕ) {f : ℕ}
    (hf : 0 < f) (hdvd : p * r + a ∣ f) :
    nyirendaForwardMult a p r h f =
      nyirendaK a p r (h (f / (p * r + a))) / (p * r + a) + nyirendaG a p r (h f) := by
  simp [nyirendaForwardMult, hf.ne', hdvd]

/-- Evaluation of `nyirendaForwardMult` on nonzero multiples of `p` not divisible by `p * r + a`. -/
theorem nyirendaForwardMult_of_p_dvd (a p r : ℕ) (h : ℕ → ℕ) {f : ℕ}
    (hf : 0 < f) (hndvd : ¬ p * r + a ∣ f) (hdvd : p ∣ f) :
    nyirendaForwardMult a p r h f = nyirendaG a p r (h (f / p)) / p := by
  simp [nyirendaForwardMult, hf.ne', hndvd, hdvd]

/-- Evaluation of `nyirendaForwardMult` when neither `p * r + a` nor `p` divides `f`. -/
theorem nyirendaForwardMult_of_not_dvd (a p r : ℕ) (h : ℕ → ℕ) {f : ℕ}
    (hQ : ¬ p * r + a ∣ f) (hp : ¬ p ∣ f) :
    nyirendaForwardMult a p r h f = 0 := by
  simp [nyirendaForwardMult, hQ, hp]

/-- Excluded non-divisible shifts vanish under `nyirendaForwardMult`. -/
theorem nyirendaForwardMult_neg_shift {a p r : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) (h : ℕ → ℕ) {i t j : ℕ}
    (hi : i ∈ Finset.Icc 1 (p - 1)) (hj : j ∈ Finset.Icc 1 (p * r + a))
    (hne : j ≠ (p - i) * r + a)
    (hpos : 0 < ((p : ℤ) ^ 2 * r + p * a) * t + p * j - i * a) :
    nyirendaForwardMult a p r h
      (((p : ℤ) ^ 2 * r + p * a) * t + p * j - i * a).toNat = 0 := by
  set fZ : ℤ := ((p : ℤ) ^ 2 * r + p * a) * t + p * j - i * a
  set f : ℕ := fZ.toNat
  have hfZ : (f : ℤ) = fZ := Int.toNat_of_nonneg hpos.le
  have hi_bounds : 1 ≤ i ∧ i ≤ p - 1 := Finset.mem_Icc.mp hi
  have hj_bounds : 1 ≤ j ∧ j ≤ p * r + a := Finset.mem_Icc.mp hj
  have hQ_pos : 0 < p * r + a := by positivity
  have hcopPQ : Nat.Coprime p (p * r + a) := by
    rw [Nat.coprime_comm]
    simpa [Nat.coprime_add_mul_left_right] using hcop
  have hnot_p : ¬ p ∣ f := by
    intro hpf
    have hzp : (p : ℤ) ∣ fZ := hfZ ▸ Int.natCast_dvd_natCast.mpr hpf
    have hia : (p : ℤ) ∣ (i : ℤ) * a := by
      have hdiff : fZ - ((p : ℤ) ^ 2 * r + p * a) * t - p * j = -(i : ℤ) * a := by
        dsimp [fZ]
        ring
      have hp1 : (p : ℤ) ∣ ((p : ℤ) ^ 2 * r + p * a) * t := ⟨((p : ℤ) * r + a) * t, by ring⟩
      have hp2 : (p : ℤ) ∣ (p : ℤ) * j := dvd_mul_right _ _
      have hneg := (hzp.sub hp1).sub hp2
      rw [hdiff] at hneg
      simpa using hneg.neg_right
    have hnat_ia : p ∣ i * a := Int.ofNat_dvd.mp (by exact_mod_cast hia)
    have hnat_i : p ∣ i := hcop.symm.dvd_of_dvd_mul_right hnat_ia
    have hle : p ≤ i := Nat.le_of_dvd hi_bounds.1 hnat_i
    omega
  have hnot_Q : ¬ p * r + a ∣ f := by
    intro hQf
    have hzQ : ((p * r + a : ℕ) : ℤ) ∣ fZ := hfZ ▸ Int.natCast_dvd_natCast.mpr hQf
    have hM_dvd : ((p * r + a : ℕ) : ℤ) ∣ ((p : ℤ) ^ 2 * r + p * a) * t :=
      ⟨(p : ℤ) * t, by push_cast; ring⟩
    have hsub := hzQ.sub hM_dvd
    have hlin : fZ - ((p : ℤ) ^ 2 * r + p * a) * t =
        (p : ℤ) * (j + i * r) - i * ((p * r + a : ℕ) : ℤ) := by
      dsimp [fZ]
      ring
    rw [hlin] at hsub
    have hQ_rhs : ((p * r + a : ℕ) : ℤ) ∣ (i : ℤ) * ((p * r + a : ℕ) : ℤ) := dvd_mul_left _ _
    have hpj : ((p * r + a : ℕ) : ℤ) ∣ (p : ℤ) * (j + i * r) := by
      simpa using hsub.add hQ_rhs
    have hnat_pj : p * r + a ∣ p * (j + i * r) := Int.ofNat_dvd.mp (by exact_mod_cast hpj)
    have hnat_sum : p * r + a ∣ j + i * r := hcopPQ.symm.dvd_of_dvd_mul_left hnat_pj
    have hj_pos : 0 < j + i * r := Nat.add_pos_left hj_bounds.1 _
    have hj_lt : j + i * r < 2 * (p * r + a) := by
      have hir : i * r ≤ (p - 1) * r := Nat.mul_le_mul_right r hi_bounds.2
      have hp1 : p - 1 + 1 = p := by omega
      nlinarith
    obtain ⟨q, hq⟩ := hnat_sum
    have hq_eq : q = 1 := by nlinarith
    rw [hq_eq, mul_one] at hq
    have hir_le : i * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
    have hp_sub : (p - i) * r = p * r - i * r := Nat.sub_mul p i r
    omega
  exact nyirendaForwardMult_of_not_dvd a p r h hnot_Q hnot_p

/-- Multiples of `p` with remainder `p * j` (`1 ≤ j ≤ p * r + a - 1`) map to `g / p`. -/
theorem nyirendaForwardMult_mul_p_add {a p r : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) (h : ℕ → ℕ) {t j : ℕ} (hj : j ∈ Finset.Icc 1 (p * r + a - 1)) :
    nyirendaForwardMult a p r h ((p ^ 2 * r + p * a) * t + p * j) =
      nyirendaG a p r (h ((p * r + a) * t + j)) / p := by
  have hj_bounds : 1 ≤ j ∧ j ≤ p * r + a - 1 := Finset.mem_Icc.mp hj
  have hj_lt : j < p * r + a := by omega
  have hp_pos : 0 < p := ha.trans hlt
  have hM_eq : (p ^ 2 * r + p * a) * t + p * j = p * ((p * r + a) * t + j) := by ring
  rw [hM_eq]
  have hf_pos : 0 < p * ((p * r + a) * t + j) :=
    Nat.mul_pos hp_pos (Nat.add_pos_right _ hj_bounds.1)
  have hcopPQ : Nat.Coprime p (p * r + a) := by
    rw [Nat.coprime_comm]
    simpa [Nat.coprime_add_mul_left_right] using hcop
  have hnot_Q : ¬ p * r + a ∣ p * ((p * r + a) * t + j) := by
    intro hdvd
    have hdvd' : p * r + a ∣ (p * r + a) * t + j := hcopPQ.symm.dvd_of_dvd_mul_left hdvd
    have hdvd_j : p * r + a ∣ j := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd'
    exact absurd (Nat.le_of_dvd hj_bounds.1 hdvd_j) (not_le_of_gt hj_lt)
  rw [nyirendaForwardMult_of_p_dvd a p r h hf_pos hnot_Q (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hp_pos]

/-- Multiples of `p * r + a` map to `k / (p * r + a) + g`. -/
theorem nyirendaForwardMult_mul_sub {a p r : ℕ} (ha : 0 < a) (hlt : a < p) (h : ℕ → ℕ)
    {t j : ℕ} (hj : j ∈ Finset.Icc 1 p) (hne : ¬ (t = 0 ∧ j = p)) :
    nyirendaForwardMult a p r h ((p ^ 2 * r + p * a) * t + (p - j) * (p * r + a)) =
      nyirendaK a p r (h (p * t + (p - j))) / (p * r + a) +
        nyirendaG a p r (h ((p ^ 2 * r + p * a) * t + (p * r + a) * (p - j))) := by
  have hj_bounds : 1 ≤ j ∧ j ≤ p := Finset.mem_Icc.mp hj
  have hQ_pos : 0 < p * r + a := by positivity
  have hpos_pj : 0 < p * t + (p - j) := by
    by_cases ht : t = 0
    · have hj_ne : j ≠ p := fun hpj ↦ hne ⟨ht, hpj⟩
      omega
    · have : 0 < t := Nat.pos_of_ne_zero ht
      nlinarith
  have hfact : (p ^ 2 * r + p * a) * t + (p - j) * (p * r + a) =
      (p * r + a) * (p * t + (p - j)) := by ring
  have hf_pos : 0 < (p ^ 2 * r + p * a) * t + (p - j) * (p * r + a) := by
    rw [hfact]
    exact Nat.mul_pos hQ_pos hpos_pj
  have hdvd : p * r + a ∣ (p ^ 2 * r + p * a) * t + (p - j) * (p * r + a) :=
    ⟨p * t + (p - j), hfact⟩
  rw [nyirendaForwardMult_of_Q_dvd a p r h hf_pos hdvd, hfact,
    Nat.mul_div_cancel_left _ hQ_pos]
  ring_nf

/-- Unified piecewise formula for multiples of `p`. -/
theorem nyirendaForwardMult_piecewise {a p r : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) (h : ℕ → ℕ) {t j : ℕ} (hj : j < p * r + a) (hne : ¬ (t = 0 ∧ j = 0)) :
    nyirendaForwardMult a p r h ((p ^ 2 * r + p * a) * t + p * j) =
      if j = 0 then
        nyirendaK a p r (h (p * t)) / (p * r + a) + nyirendaG a p r (h ((p ^ 2 * r + p * a) * t))
      else
        nyirendaG a p r (h ((p * r + a) * t + j)) / p := by
  by_cases hj0 : j = 0
  · subst hj0
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht ↦ hne ⟨ht, rfl⟩
    have hp_pos : 0 < p := ha.trans hlt
    have hmul := nyirendaForwardMult_mul_sub ha hlt h (r := r) (t := t) (j := p)
      (Finset.mem_Icc.mpr ⟨hp_pos, le_rfl⟩) (by simp [ht_pos.ne'])
    simpa using hmul
  · simp only [hj0, ↓reduceIte]
    have hj_mem : j ∈ Finset.Icc 1 (p * r + a - 1) :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, by omega⟩
    exact nyirendaForwardMult_mul_p_add ha hcop hlt h hj_mem

/-- If `h` vanishes above `N`, then `nyirendaForwardMult a p r h` vanishes above
`(p ^ 2 * r + p * a) * N`. -/
theorem nyirendaForwardMult_eq_zero_of_gt {a p r N : ℕ} (ha : 0 < a) (hlt : a < p)
    {h : ℕ → ℕ} (hh : ∀ m, N < m → h m = 0) {f : ℕ}
    (hf : (p ^ 2 * r + p * a) * N < f) :
    nyirendaForwardMult a p r h f = 0 := by
  have hp2 : 2 ≤ p := by omega
  have hQpos : 0 < p * r + a := by positivity
  have hf_pos : 0 < f := lt_of_le_of_lt (Nat.zero_le _) hf
  by_cases hQ : p * r + a ∣ f
  · rw [nyirendaForwardMult_of_Q_dvd a p r h hf_pos hQ]
    have hf_gt_N : N < f := by
      have hMN : N ≤ (p ^ 2 * r + p * a) * N := by
        have hM1 : 1 ≤ p ^ 2 * r + p * a := by nlinarith
        exact Nat.le_mul_of_pos_left N hM1
      exact lt_of_le_of_lt hMN hf
    have hdiv_gt : N < f / (p * r + a) := by
      obtain ⟨k, rfl⟩ := hQ
      rw [Nat.mul_div_cancel_left k hQpos]
      have hM : p ^ 2 * r + p * a = (p * r + a) * p := by ring
      rw [hM, mul_assoc] at hf
      have hpk : p * N < k := Nat.lt_of_mul_lt_mul_left hf
      have hNp : N ≤ p * N := Nat.le_mul_of_pos_left N (by omega)
      exact lt_of_le_of_lt hNp hpk
    rw [hh f hf_gt_N, hh _ hdiv_gt, nyirendaK_zero, nyirendaG_zero, Nat.zero_div]
  · by_cases hp : p ∣ f
    · rw [nyirendaForwardMult_of_p_dvd a p r h hf_pos hQ hp]
      have hdiv_gt : N < f / p := by
        obtain ⟨k, rfl⟩ := hp
        rw [Nat.mul_div_cancel_left k (by omega)]
        have hM : p ^ 2 * r + p * a = p * (p * r + a) := by ring
        rw [hM, mul_assoc] at hf
        have hQk : (p * r + a) * N < k := Nat.lt_of_mul_lt_mul_left hf
        have hNQ : N ≤ (p * r + a) * N := Nat.le_mul_of_pos_left N hQpos
        exact lt_of_le_of_lt hNQ hQk
      rw [hh _ hdiv_gt, nyirendaG_zero, Nat.zero_div]
    · exact nyirendaForwardMult_of_not_dvd a p r h hQ hp

/-- Any partition `μ : m.Partition` whose positive multiplicities equal
`nyirendaForwardMult a p r h` belongs to `nyirendaPartSet a p r m`. -/
theorem mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult {a p r m : ℕ}
    (hcop : Nat.Coprime a p) (hlt : a < p) (h : ℕ → ℕ) {μ : m.Partition}
    (hcount : ∀ f, 1 ≤ f → μ.parts.count f = nyirendaForwardMult a p r h f) :
    μ ∈ nyirendaPartSet a p r m := by
  rw [mem_nyirendaPartSet_iff_dvd hcop hlt]
  intro x hx hndvd
  have hx_pos : 1 ≤ x := μ.parts_pos hx
  have hx_cnt : 0 < μ.parts.count x := Multiset.count_pos.mpr hx
  rw [hcount x hx_pos] at hx_cnt
  by_contra hnotQ
  rw [nyirendaForwardMult_of_not_dvd a p r h hnotQ hndvd] at hx_cnt
  exact Nat.lt_irrefl 0 hx_cnt

end Papers.arxiv_2212_13926
