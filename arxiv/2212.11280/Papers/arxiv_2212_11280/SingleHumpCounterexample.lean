module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_11280.SingleHumpBifurcation
import PaperLib.Dynamics.Topological.StretchingAlongPaths
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2212_11280.BifurcationPolynomials

/-! # Antidiagonal `8T`-Periodic Counterexample for Theorem 2.2 (`arXiv:2212.11280v1`)

In `arXiv:2212.11280v1`, Theorem 2.2 (`\label{th2.2}`, lines 1059–1060) states that for symmetric
single-hump `BA` weights (`A₁ = B₁ > 0`), `λ > 2 / A₁`, and even `n ≥ 2`, there are exact two
nontrivial `nT`-periodic coexistence states satisfying `(z 0).1 + (z 0).2 = 2`. This module builds
genuine continuous `1`-periodic weights (`A₁ = B₁ = 1`) and a parameter `λ > 2` (around `2.23626`)
with at least `4` distinct nontrivial `8T`-periodic coexistence states on `(z 0).1 + (z 0).2 = 2`:
the two `2T`-periodic states plus a conjugate pair of minimal-period-`8T` states obtained via
`Dynamics.exists_zero_of_opposite_bdy_signs_rect` and verified integer affine arithmetic. -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Real Set

/-! ### 1. Exact Integer 1D Affine Arithmetic at Scale `10^12` -/
private def aScale : ℤ := 1000000000000
private abbrev aScaleR : ℝ := (aScale : ℝ)
private lemma aScaleR_pos : (0 : ℝ) < aScaleR := by unfold aScaleR aScale; norm_num
private structure Aff where
  a0 : ℤ
  a1 : ℤ
  rad : ℤ
private def Aff.holds (A : Aff) (u v : ℝ) : Prop :=
  |aScaleR * v - ((A.a0 : ℝ) + (A.a1 : ℝ) * u)| ≤ (A.rad : ℝ)
private def Aff.const (c : ℤ) : Aff := ⟨c, 0, 0⟩
private def Aff.add (A B : Aff) : Aff := ⟨A.a0 + B.a0, A.a1 + B.a1, A.rad + B.rad⟩
private def Aff.sub (A B : Aff) : Aff := ⟨A.a0 - B.a0, A.a1 - B.a1, A.rad + B.rad⟩
private def Aff.divInt (A : Aff) (k : ℤ) : Aff :=
  ⟨A.a0 / k, A.a1 / k, (A.rad + k - 1) / k + 2⟩
private def Aff.rNum (A B : Aff) : ℤ :=
  ((A.a1 * B.a1).natAbs : ℤ) + ((A.a0.natAbs : ℤ) + (A.a1.natAbs : ℤ)) * B.rad +
    ((B.a0.natAbs : ℤ) + (B.a1.natAbs : ℤ)) * A.rad + A.rad * B.rad
private def Aff.mul (A B : Aff) : Aff :=
  ⟨(A.a0 * B.a0) / aScale, (A.a0 * B.a1 + A.a1 * B.a0) / aScale, Aff.rNum A B / aScale + 3⟩
private def Aff.expStep (W : Aff) (k : ℤ) (acc : Aff) : Aff :=
  (Aff.const aScale).add ((W.mul acc).divInt k)
private def Aff.expAcc (W : Aff) : Aff :=
  let s := Aff.expStep W
  s 1 (s 2 (s 3 (s 4 (s 5 (s 6 (s 7 (Aff.const aScale)))))))
private def Aff.expSmall (W : Aff) : Aff :=
  let acc := Aff.expAcc W
  ⟨acc.a0, acc.a1, acc.rad + 426⟩
private def Aff.exp (Z : Aff) : Aff :=
  let e0 := Aff.expSmall (Z.divInt 8)
  let e1 := e0.mul e0; let e2 := e1.mul e1; e2.mul e2
private def Aff.lo (A : Aff) : ℤ := A.a0 - (A.a1.natAbs : ℤ) - A.rad
private def Aff.hi (A : Aff) : ℤ := A.a0 + (A.a1.natAbs : ℤ) + A.rad
private lemma int_ediv_dist_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    |(n : ℝ) / (d : ℝ) - ((n / d : ℤ) : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ (n % d : ℤ) := by exact_mod_cast Int.emod_nonneg n hd.ne'
  have h1 : ((n % d : ℤ) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos n hd
  have hdiv : (n : ℝ) / d - (n / d : ℤ) = (n % d : ℤ) / d := by
    have heq : (n : ℝ) = d * (n / d : ℤ) + (n % d : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n d).symm
    field_simp [hdR.ne']; linarith
  rw [hdiv, abs_of_nonneg (div_nonneg h0 hdR.le)]; exact (div_le_one hdR).mpr h1.le
private lemma Aff.holds_const (c : ℤ) (u : ℝ) : (Aff.const c).holds u ((c : ℝ) / aScaleR) := by
  simp [Aff.holds, Aff.const, mul_div_cancel₀ _ aScaleR_pos.ne']
private lemma Aff.holds_add {A B : Aff} {u x y : ℝ} (hA : A.holds u x) (hB : B.holds u y) :
    (A.add B).holds u (x + y) := by
  dsimp only [Aff.holds, Aff.add] at hA hB ⊢; push_cast
  calc |aScaleR * (x + y) - ((A.a0 + B.a0 : ℝ) + (A.a1 + B.a1 : ℝ) * u)|
      = |(aScaleR * x - (A.a0 + A.a1 * u)) + (aScaleR * y - (B.a0 + B.a1 * u))| := by ring_nf
    _ ≤ |aScaleR * x - (A.a0 + A.a1 * u)| + |aScaleR * y - (B.a0 + B.a1 * u)| := abs_add_le _ _
    _ ≤ A.rad + B.rad := add_le_add hA hB
private lemma Aff.holds_sub {A B : Aff} {u x y : ℝ} (hA : A.holds u x) (hB : B.holds u y) :
    (A.sub B).holds u (x - y) := by
  dsimp only [Aff.holds, Aff.sub] at hA hB ⊢; push_cast
  calc |aScaleR * (x - y) - ((A.a0 - B.a0 : ℝ) + (A.a1 - B.a1 : ℝ) * u)|
      = |(aScaleR * x - (A.a0 + A.a1 * u)) - (aScaleR * y - (B.a0 + B.a1 * u))| := by ring_nf
    _ ≤ |aScaleR * x - (A.a0 + A.a1 * u)| + |aScaleR * y - (B.a0 + B.a1 * u)| := abs_sub _ _
    _ ≤ A.rad + B.rad := add_le_add hA hB
private lemma Aff.holds_divInt {A : Aff} {u x : ℝ} (hu : |u| ≤ 1) (hA : A.holds u x)
    {k : ℤ} (hk : 0 < k) : (A.divInt k).holds u (x / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 := int_ediv_dist_le A.a0 hk; have hd1 := int_ediv_dist_le A.a1 hk
  have hceil : (A.rad : ℝ) / k ≤ (((A.rad + k - 1) / k : ℤ) : ℝ) := by
    have hq : A.rad ≤ ((A.rad + k - 1) / k) * k := by
      have hm := Int.emod_lt_of_pos (A.rad + k - 1) hk
      have he := Int.mul_ediv_add_emod (A.rad + k - 1) k
      linarith
    exact (div_le_iff₀ hkR).mpr (by exact_mod_cast hq)
  dsimp only [Aff.holds, Aff.divInt] at hA ⊢; push_cast
  have hsplit : aScaleR * (x / k) - ((A.a0 / k : ℤ) + (A.a1 / k : ℤ) * u) =
      (aScaleR * x - (A.a0 + A.a1 * u)) / k +
      ((A.a0 : ℝ) / k - (A.a0 / k : ℤ)) + ((A.a1 : ℝ) / k - (A.a1 / k : ℤ)) * u := by
    field_simp [hkR.ne']; ring
  rw [hsplit]
  have h1 := abs_add_le ((aScaleR * x - (A.a0 + A.a1 * u)) / k +
    ((A.a0 : ℝ) / k - (A.a0 / k : ℤ))) (((A.a1 : ℝ) / k - (A.a1 / k : ℤ)) * u)
  have h2 := abs_add_le ((aScaleR * x - (A.a0 + A.a1 * u)) / k) ((A.a0 : ℝ) / k - (A.a0 / k : ℤ))
  have h3 : |(aScaleR * x - (A.a0 + A.a1 * u)) / k| ≤ A.rad / k := by
    rw [abs_div, abs_of_pos hkR]; exact div_le_div_of_nonneg_right hA hkR.le
  have h4 : |((A.a1 : ℝ) / k - (A.a1 / k : ℤ)) * u| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg ((A.a1 : ℝ) / k - (A.a1 / k : ℤ))]
  linarith
private lemma Aff.holds_mul {A B : Aff} {u x y : ℝ} (hu : |u| ≤ 1) (hA : A.holds u x)
    (hB : B.holds u y) : (A.mul B).holds u (x * y) := by
  have hS : (0 : ℤ) < aScale := by decide
  have hSR := aScaleR_pos
  set ex := aScaleR * x - (A.a0 + A.a1 * u); set ey := aScaleR * y - (B.a0 + B.a1 * u)
  have hex : |ex| ≤ A.rad := hA; have hey : |ey| ≤ B.rad := hB
  have hAx : |((A.a0 : ℝ) + A.a1 * u)| ≤ |(A.a0 : ℝ)| + |(A.a1 : ℝ)| := by
    calc |((A.a0 : ℝ) + A.a1 * u)| ≤ |(A.a0 : ℝ)| + |(A.a1 : ℝ) * u| := abs_add_le _ _
      _ = |(A.a0 : ℝ)| + |(A.a1 : ℝ)| * |u| := by rw [abs_mul]
      _ ≤ |(A.a0 : ℝ)| + |(A.a1 : ℝ)| := by nlinarith [abs_nonneg (A.a1 : ℝ)]
  have hBy : |((B.a0 : ℝ) + B.a1 * u)| ≤ |(B.a0 : ℝ)| + |(B.a1 : ℝ)| := by
    calc |((B.a0 : ℝ) + B.a1 * u)| ≤ |(B.a0 : ℝ)| + |(B.a1 : ℝ) * u| := abs_add_le _ _
      _ = |(B.a0 : ℝ)| + |(B.a1 : ℝ)| * |u| := by rw [abs_mul]
      _ ≤ |(B.a0 : ℝ)| + |(B.a1 : ℝ)| := by nlinarith [abs_nonneg (B.a1 : ℝ)]
  have hx : aScaleR * x = A.a0 + A.a1 * u + ex := by dsimp [ex]; ring
  have hy : aScaleR * y = B.a0 + B.a1 * u + ey := by dsimp [ey]; ring
  set rem := ((A.a1 : ℝ) * B.a1 * u ^ 2 + (A.a0 + A.a1 * u) * ey +
    (B.a0 + B.a1 * u) * ex + ex * ey) / aScaleR
  have hrem_le : |rem| ≤ (Aff.rNum A B : ℝ) / aScaleR := by
    rw [show |rem| = |(A.a1 : ℝ) * B.a1 * u ^ 2 + (A.a0 + A.a1 * u) * ey +
        (B.a0 + B.a1 * u) * ex + ex * ey| / aScaleR by rw [abs_div, abs_of_pos hSR]]
    refine div_le_div_of_nonneg_right ?_ hSR.le
    have hu2 : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
    have h1 : |(A.a1 : ℝ) * B.a1 * u ^ 2| ≤ |(A.a1 : ℝ) * B.a1| := by
      rw [abs_mul, abs_pow]; nlinarith [abs_nonneg ((A.a1 : ℝ) * B.a1), hu2]
    have h2 : |((A.a0 : ℝ) + A.a1 * u) * ey| ≤ (|(A.a0 : ℝ)| + |(A.a1 : ℝ)|) * B.rad := by
      rw [abs_mul]; exact mul_le_mul hAx hey (abs_nonneg _) (by positivity)
    have h3 : |((B.a0 : ℝ) + B.a1 * u) * ex| ≤ (|(B.a0 : ℝ)| + |(B.a1 : ℝ)|) * A.rad := by
      rw [abs_mul]; exact mul_le_mul hBy hex (abs_nonneg _) (by positivity)
    have h4 : |ex * ey| ≤ (A.rad : ℝ) * B.rad := by
      rw [abs_mul]; exact mul_le_mul hex hey (abs_nonneg _) (le_trans (abs_nonneg _) hex)
    have htr1 := abs_add_le ((A.a1 : ℝ) * B.a1 * u ^ 2 + ((A.a0 : ℝ) + A.a1 * u) * ey +
      ((B.a0 : ℝ) + B.a1 * u) * ex) (ex * ey)
    have htr2 := abs_add_le ((A.a1 : ℝ) * B.a1 * u ^ 2 + ((A.a0 : ℝ) + A.a1 * u) * ey)
      (((B.a0 : ℝ) + B.a1 * u) * ex)
    have htr3 := abs_add_le ((A.a1 : ℝ) * B.a1 * u ^ 2) (((A.a0 : ℝ) + A.a1 * u) * ey)
    have hrN : (Aff.rNum A B : ℝ) = |(A.a1 : ℝ) * B.a1| + (|(A.a0 : ℝ)| + |(A.a1 : ℝ)|) * B.rad +
        (|(B.a0 : ℝ)| + |(B.a1 : ℝ)|) * A.rad + (A.rad : ℝ) * B.rad := by
      simp only [Aff.rNum, ← Int.abs_eq_natAbs]; push_cast; rfl
    linarith
  have hd0 := int_ediv_dist_le (A.a0 * B.a0) hS
  have hd1 := int_ediv_dist_le (A.a0 * B.a1 + A.a1 * B.a0) hS
  have hdr := int_ediv_dist_le (Aff.rNum A B) hS
  have hmul_id : aScaleR * (x * y) = ((A.a0 : ℝ) * B.a0) / aScaleR +
      ((A.a0 : ℝ) * B.a1 + A.a1 * B.a0) / aScaleR * u + rem := by
    have hxy : aScaleR * (aScaleR * (x * y)) = (aScaleR * x) * (aScaleR * y) := by ring
    rw [hx, hy] at hxy; dsimp [rem]; field_simp [hSR.ne']; linear_combination hxy
  have hdiff : aScaleR * (x * y) - (((A.a0 * B.a0 / aScale : ℤ) : ℝ) +
      ((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) * u) =
      (((A.a0 * B.a0 : ℤ) : ℝ) / aScaleR - ((A.a0 * B.a0 / aScale : ℤ) : ℝ)) +
      (((A.a0 * B.a1 + A.a1 * B.a0 : ℤ) : ℝ) / aScaleR -
        (((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) : ℝ)) * u + rem := by
    rw [hmul_id]; push_cast; ring
  dsimp only [Aff.holds, Aff.mul]; push_cast; rw [hdiff]
  have htr1 := abs_add_le (((A.a0 * B.a0 : ℤ) : ℝ) / aScaleR - ((A.a0 * B.a0 / aScale : ℤ) : ℝ) +
    (((A.a0 * B.a1 + A.a1 * B.a0 : ℤ) : ℝ) / aScaleR -
      (((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) : ℝ)) * u) rem
  have htr2 := abs_add_le (((A.a0 * B.a0 : ℤ) : ℝ) / aScaleR - ((A.a0 * B.a0 / aScale : ℤ) : ℝ))
    ((((A.a0 * B.a1 + A.a1 * B.a0 : ℤ) : ℝ) / aScaleR -
      (((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) : ℝ)) * u)
  have htu : |(((A.a0 * B.a1 + A.a1 * B.a0 : ℤ) : ℝ) / aScaleR -
      (((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) : ℝ)) * u| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg (((A.a0 * B.a1 + A.a1 * B.a0 : ℤ) : ℝ) /
      aScaleR - (((A.a0 * B.a1 + A.a1 * B.a0) / aScale : ℤ) : ℝ))]
  have hrr : (Aff.rNum A B : ℝ) / aScaleR ≤ ((Aff.rNum A B / aScale : ℤ) : ℝ) + 1 := by
    linarith [(abs_le.mp hdr).2]
  linarith
private lemma Aff.holds_expSmall {W : Aff} {u w : ℝ} (hu : |u| ≤ 1) (hW : W.holds u w)
    (hw : |w| ≤ 1 / 4) : (Aff.expSmall W).holds u (Real.exp w) := by
  have h1 : (Aff.const aScale).holds u 1 := by
    simpa [div_self aScaleR_pos.ne'] using Aff.holds_const aScale u
  have hstep {A : Aff} {val : ℝ} (hA : A.holds u val) {k : ℤ} (hk : 0 < k) :
      (Aff.expStep W k A).holds u (1 + w * val / (k : ℝ)) :=
    Aff.holds_add h1 (Aff.holds_divInt hu (Aff.holds_mul hu hW hA) hk)
  have hhorner := hstep (hstep (hstep (hstep (hstep (hstep (hstep h1 (by omega : (0 : ℤ) < 7))
    (by omega : (0 : ℤ) < 6)) (by omega : (0 : ℤ) < 5)) (by omega : (0 : ℤ) < 4))
    (by omega : (0 : ℤ) < 3)) (by omega : (0 : ℤ) < 2)) (by omega : (0 : ℤ) < 1)
  set P := ∑ m ∈ Finset.range 8, w ^ m / (m.factorial : ℝ)
  have hP_eq : P = 1 + w * (1 + w * (1 + w * (1 + w * (1 + w * (1 + w *
      (1 + w * 1 / 7) / 6) / 5) / 4) / 3) / 2) / 1 := by
    dsimp [P]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial]; norm_num; ring
  have hP_holds : (Aff.expAcc W).holds u P := by
    change (Aff.expStep W 1 (Aff.expStep W 2 (Aff.expStep W 3 (Aff.expStep W 4
      (Aff.expStep W 5 (Aff.expStep W 6 (Aff.expStep W 7 (Aff.const aScale)))))))).holds u P
    simpa only [Int.cast_ofNat, Int.cast_one, hP_eq] using hhorner
  have hbd := Real.exp_bound (by linarith : |w| ≤ 1) (n := 8) (by omega)
  have hpow : |w| ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg w) hw 8
  have hfac : (0 : ℝ) ≤ ((Nat.succ 8 : ℝ) / ((8 : ℕ).factorial * (8 : ℝ))) := by
    norm_num [Nat.factorial]
  have herr : aScaleR * |Real.exp w - P| ≤ 426 := by
    have hrem : |Real.exp w - P| ≤
        (1 / 4 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) / ((8 : ℕ).factorial * (8 : ℝ))) :=
      hbd.trans (mul_le_mul_of_nonneg_right hpow hfac)
    have hnum : aScaleR *
        ((1 / 4 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) / ((8 : ℕ).factorial * (8 : ℝ)))) ≤ 426 := by
      unfold aScaleR aScale; norm_num [Nat.factorial]
    linarith [mul_le_mul_of_nonneg_left hrem aScaleR_pos.le]
  dsimp only [Aff.holds, Aff.expSmall] at hP_holds ⊢; push_cast at hP_holds ⊢
  set affLin : ℝ := ((W.expAcc.a0 : ℝ) + (W.expAcc.a1 : ℝ) * u)
  calc |aScaleR * Real.exp w - affLin|
      = |aScaleR * (Real.exp w - P) + (aScaleR * P - affLin)| := by ring_nf
    _ ≤ |aScaleR * (Real.exp w - P)| + |aScaleR * P - affLin| := abs_add_le _ _
    _ = aScaleR * |Real.exp w - P| + |aScaleR * P - affLin| := by
          rw [abs_mul, abs_of_pos aScaleR_pos]
    _ ≤ (W.expAcc.rad : ℝ) + 426 := by linarith
private lemma Aff.holds_exp {Z : Aff} {u z : ℝ} (hu : |u| ≤ 1) (hZ : Z.holds u z)
    (hz : |z| ≤ 2) : (Aff.exp Z).holds u (Real.exp z) := by
  have hw : |z / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have he0 := Aff.holds_expSmall hu (Aff.holds_divInt hu hZ (by omega : (0 : ℤ) < 8)) hw
  have he1 := Aff.holds_mul hu he0 he0
  have he2 := Aff.holds_mul hu he1 he1
  have he3 := Aff.holds_mul hu he2 he2
  have hpow : ((Real.exp (z / 8) * Real.exp (z / 8)) *
      (Real.exp (z / 8) * Real.exp (z / 8))) *
      ((Real.exp (z / 8) * Real.exp (z / 8)) *
      (Real.exp (z / 8) * Real.exp (z / 8))) = Real.exp z := by
    simp only [← Real.exp_add]; congr 1; ring
  simpa only [Aff.exp, Int.cast_ofNat, hpow] using he3
private lemma Aff.lo_le_and_le_hi {A : Aff} {u v : ℝ} (hu : |u| ≤ 1) (hA : A.holds u v) :
    (A.lo : ℝ) ≤ aScaleR * v ∧ aScaleR * v ≤ (A.hi : ℝ) := by
  have ha1 : |(A.a1 : ℝ) * u| ≤ |(A.a1 : ℝ)| := by
    rw [abs_mul]; nlinarith [abs_nonneg (A.a1 : ℝ)]
  have h1 := abs_le.mp hA; have h2 := abs_le.mp ha1
  simp only [Aff.lo, Aff.hi, ← Int.abs_eq_natAbs, Int.cast_sub, Int.cast_add, Int.cast_abs]
  exact ⟨by linarith, by linarith⟩
private lemma Aff.abs_le_of_bounds {A : Aff} {u v : ℝ} (hu : |u| ≤ 1) (hA : A.holds u v)
    {M : ℤ} (hM : -M * aScale ≤ A.lo ∧ A.lo ≤ M * aScale ∧
      -M * aScale ≤ A.hi ∧ A.hi ≤ M * aScale) : |v| ≤ (M : ℝ) := by
  obtain ⟨hlo, hhi⟩ := Aff.lo_le_and_le_hi hu hA
  have hlo' : -(M : ℝ) * aScaleR ≤ (A.lo : ℝ) := by
    have h1 : (-M * aScale : ℤ) ≤ A.lo := hM.1
    have h2 : ((-M * aScale : ℤ) : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  have hhi' : (A.hi : ℝ) ≤ (M : ℝ) * aScaleR := by
    have h1 : A.hi ≤ M * aScale := hM.2.2.2
    have h2 : (A.hi : ℝ) ≤ ((M * aScale : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  rw [abs_le]; constructor <;> nlinarith [aScaleR_pos]

/-! ### 2. Certified `n = 8` Orbit Enclosure and Miranda Existence Proof -/
private structure OrbitAff where
  e1 : Aff
  u1 : Aff
  e2 : Aff
  v1 : Aff
  e3 : Aff
  u2 : Aff
  e4 : Aff
  v2 : Aff
  e5 : Aff
  u3 : Aff
  e6 : Aff
  v3 : Aff
  e7 : Aff
  u4 : Aff
  e8 : Aff
  v4 : Aff
  eq1 : Aff
  uq : Aff
  f1 : Aff
  f2 : Aff
  xu1 : Aff
private def evalOrbitAff (X R : Aff) : OrbitAff :=
  let one := Aff.const aScale
  let e1 := (one.sub X).mul R; let u1 := X.mul e1.exp
  let e2 := (u1.sub one).mul R; let v1 := X.mul e2.exp
  let e3 := (one.sub v1).mul R; let u2 := u1.mul e3.exp
  let e4 := (u2.sub one).mul R; let v2 := v1.mul e4.exp
  let e5 := (one.sub v2).mul R; let u3 := u2.mul e5.exp
  let e6 := (u3.sub one).mul R; let v3 := v2.mul e6.exp
  let e7 := (one.sub v3).mul R; let u4 := u3.mul e7.exp
  let e8 := (u4.sub one).mul R; let v4 := v3.mul e8.exp
  let eq1 := (one.sub v1).mul R; let uq := u1.mul eq1.exp
  ⟨e1, u1, e2, v1, e3, u2, e4, v2, e5, u3, e6, v3, e7, u4, e8, v4,
    eq1, uq, u4.sub v4, (uq.add v1).sub (Aff.const (2 * aScale)), X.add u1⟩
private def OrbitAff.expsOk (O : OrbitAff) : Bool :=
  let ok (A : Aff) : Bool :=
    decide (-2 * aScale ≤ A.lo ∧ A.lo ≤ 2 * aScale ∧ -2 * aScale ≤ A.hi ∧ A.hi ≤ 2 * aScale)
  ok O.e1 && ok O.e2 && ok O.e3 && ok O.e4 && ok O.e5 && ok O.e6 && ok O.e7 && ok O.e8 && ok O.eq1
private noncomputable def orbitStep (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := singleHumpMapAB 1 r r p
private noncomputable def ceX (s t : ℝ) : ℝ :=
  ((476423138466 : ℝ) - 29224533 * s - 11004144 * t) / aScaleR
private noncomputable def ceR (s t : ℝ) : ℝ :=
  ((2236264191431 : ℝ) + 14612794 * s + 10324909 * t) / aScaleR
private noncomputable def ceF1 (p : ℝ × ℝ) : ℝ :=
  let q := (orbitStep (ceR p.1 p.2))^[4] (ceX p.1 p.2, ceX p.1 p.2); q.1 - q.2
private noncomputable def ceF2 (p : ℝ × ℝ) : ℝ :=
  let r := ceR p.1 p.2; let x := ceX p.1 p.2
  let q1 := orbitStep r (x, x); q1.1 * exp ((1 - q1.2) * r) + q1.2 - 2
private lemma evalOrbitAff_holds {X R : Aff} {u x r : ℝ} (hu : |u| ≤ 1)
    (hX : X.holds u x) (hR : R.holds u r) (hok : (evalOrbitAff X R).expsOk = true) :
    let O := evalOrbitAff X R; let q1 := orbitStep r (x, x); let q4 := (orbitStep r)^[4] (x, x)
    O.f1.holds u (q4.1 - q4.2) ∧
      O.f2.holds u (q1.1 * exp ((1 - q1.2) * r) + q1.2 - 2) ∧
      O.xu1.holds u (x + q1.1) := by
  simp only [OrbitAff.expsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hk5⟩, hk6⟩, hk7⟩, hk8⟩, hkq⟩ := hok
  have h1 : (Aff.const aScale).holds u 1 := by
    simpa [div_self aScaleR_pos.ne'] using Aff.holds_const aScale u
  have h2 : (Aff.const (2 * aScale)).holds u 2 := by
    have := Aff.holds_const (2 * aScale) u; push_cast at this
    simpa [mul_div_cancel_right₀ _ aScaleR_pos.ne'] using this
  have hstep {A B : Aff} {a b : ℝ} (hA : A.holds u a) (hB : B.holds u b)
      (hbe1 : -2 * aScale ≤ (((Aff.const aScale).sub B).mul R).lo ∧
        (((Aff.const aScale).sub B).mul R).lo ≤ 2 * aScale ∧
        -2 * aScale ≤ (((Aff.const aScale).sub B).mul R).hi ∧
        (((Aff.const aScale).sub B).mul R).hi ≤ 2 * aScale)
      (hbe2 : -2 * aScale ≤ ((((A.mul (((Aff.const aScale).sub B).mul R).exp).sub
          (Aff.const aScale)).mul R).lo) ∧
        ((((A.mul (((Aff.const aScale).sub B).mul R).exp).sub
          (Aff.const aScale)).mul R).lo) ≤ 2 * aScale ∧
        -2 * aScale ≤ ((((A.mul (((Aff.const aScale).sub B).mul R).exp).sub
          (Aff.const aScale)).mul R).hi) ∧
        ((((A.mul (((Aff.const aScale).sub B).mul R).exp).sub
          (Aff.const aScale)).mul R).hi) ≤ 2 * aScale) :
      (A.mul (((Aff.const aScale).sub B).mul R).exp).holds u (orbitStep r (a, b)).1 ∧
      (B.mul (((A.mul (((Aff.const aScale).sub B).mul R).exp).sub
        (Aff.const aScale)).mul R).exp).holds u (orbitStep r (a, b)).2 := by
    have he1 := Aff.holds_mul hu (Aff.holds_sub h1 hB) hR
    have hu1 := Aff.holds_mul hu hA (Aff.holds_exp hu he1 (Aff.abs_le_of_bounds hu he1 hbe1))
    have he2 := Aff.holds_mul hu (Aff.holds_sub hu1 h1) hR
    have hv1 := Aff.holds_mul hu hB (Aff.holds_exp hu he2 (Aff.abs_le_of_bounds hu he2 hbe2))
    exact ⟨by simpa [orbitStep, singleHumpMapAB_apply, alphaShear_apply, betaShear_apply] using hu1,
      by simpa [orbitStep, singleHumpMapAB_apply, alphaShear_apply, betaShear_apply] using hv1⟩
  obtain ⟨hu1, hv1⟩ := hstep hX hX hk1 hk2
  obtain ⟨hu2, hv2⟩ := hstep hu1 hv1 hk3 hk4
  obtain ⟨hu3, hv3⟩ := hstep hu2 hv2 hk5 hk6
  obtain ⟨hu4, hv4⟩ := hstep hu3 hv3 hk7 hk8
  have heq1 := Aff.holds_mul hu (Aff.holds_sub h1 hv1) hR
  have huq := Aff.holds_mul hu hu1 (Aff.holds_exp hu heq1 (Aff.abs_le_of_bounds hu heq1 hkq))
  have hq4 : (orbitStep r)^[4] (x, x) =
      orbitStep r (orbitStep r (orbitStep r (orbitStep r (x, x)))) := rfl
  exact ⟨by simpa [evalOrbitAff, hq4] using Aff.holds_sub hu4 hv4,
    by simpa [evalOrbitAff] using Aff.holds_sub (Aff.holds_add huq hv1) h2,
    by simpa [evalOrbitAff] using Aff.holds_add hX hu1⟩
private def edgeLeftO : OrbitAff :=
  evalOrbitAff ⟨476423138466 + 29224533, -11004144, 0⟩ ⟨2236264191431 - 14612794, 10324909, 0⟩
private def edgeRightO : OrbitAff :=
  evalOrbitAff ⟨476423138466 - 29224533, -11004144, 0⟩ ⟨2236264191431 + 14612794, 10324909, 0⟩
private def edgeBotO : OrbitAff :=
  evalOrbitAff ⟨476423138466 + 11004144, -29224533, 0⟩ ⟨2236264191431 - 10324909, 14612794, 0⟩
private def edgeTopO : OrbitAff :=
  evalOrbitAff ⟨476423138466 - 11004144, -29224533, 0⟩ ⟨2236264191431 + 10324909, 14612794, 0⟩
private def fullBoxO : OrbitAff :=
  evalOrbitAff ⟨476423138466, 0, 29224533 + 11004144⟩ ⟨2236264191431, 0, 14612794 + 10324909⟩
private lemma cert_edge_bounds :
    edgeLeftO.expsOk = true ∧ edgeLeftO.f1.hi < 0 ∧
    edgeRightO.expsOk = true ∧ 0 < edgeRightO.f1.lo ∧
    edgeBotO.expsOk = true ∧ edgeBotO.f2.hi < 0 ∧
    edgeTopO.expsOk = true ∧ 0 < edgeTopO.f2.lo ∧
    fullBoxO.expsOk = true ∧ 2 * aScale < fullBoxO.xu1.lo := by decide +kernel
private lemma exists_ce_root : ∃ r x : ℝ, 2 < r ∧ 0 < x ∧
    (singleHumpMapAB 1 r r)^[4] (x, x) =
      (((singleHumpMapAB 1 r r)^[4] (x, x)).1, ((singleHumpMapAB 1 r r)^[4] (x, x)).1) ∧
    (let q1 := singleHumpMapAB 1 r r (x, x)
     q1.1 * exp ((1 - q1.2) * r) + q1.2 = 2) ∧
    2 < x + (singleHumpMapAB 1 r r (x, x)).1 := by
  obtain ⟨hl_ok, hl_hi, hr_ok, hr_lo, hb_ok, hb_hi, ht_ok, ht_lo, hx_ok, hx_lo⟩ := cert_edge_bounds
  have hcont_step : Continuous (fun p : ℝ × ℝ × ℝ ↦ orbitStep p.1 p.2) := by
    simp_rw [orbitStep, singleHumpMapAB_apply, betaShear_apply, alphaShear_apply]; fun_prop
  have hcont_it (k : ℕ) : Continuous (fun p : ℝ × ℝ ↦ (orbitStep (ceR p.1 p.2))^[k]
      (ceX p.1 p.2, ceX p.1 p.2)) := by
    induction k with
    | zero => simp only [iterate_zero, id_eq]; unfold ceX; fun_prop
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact hcont_step.comp ((show Continuous fun p : ℝ × ℝ ↦ ceR p.1 p.2 by
        unfold ceR; fun_prop).prodMk ih)
  have hcf1 : Continuous ceF1 := (continuous_fst.comp (hcont_it 4)).sub
    (continuous_snd.comp (hcont_it 4))
  have hcf2 : Continuous ceF2 := by
    have hq1 := hcont_it 1
    exact (((continuous_fst.comp hq1).mul (continuous_exp.comp ((continuous_const.sub
      (continuous_snd.comp hq1)).mul (by unfold ceR; fun_prop)))).add
      (continuous_snd.comp hq1)).sub continuous_const
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hf1, hf2⟩ := Dynamics.exists_zero_of_opposite_bdy_signs_rect
    (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1) (by norm_num) (by norm_num)
    hcf1.continuousOn hcf2.continuousOn
    (fun t ht ↦ by
      have htu : |t| ≤ 1 := abs_le.mpr ht
      have hX : (⟨476423138466 + 29224533, -11004144, 0⟩ : Aff).holds t (ceX (-1) t) := by
        simp only [Aff.holds, ceX]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hR : (⟨2236264191431 - 14612794, 10324909, 0⟩ : Aff).holds t (ceR (-1) t) := by
        simp only [Aff.holds, ceR]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hhi := (Aff.lo_le_and_le_hi htu (evalOrbitAff_holds htu hX hR hl_ok).1).2
      have hneg : ((evalOrbitAff ⟨476423138466 + 29224533, -11004144, 0⟩
          ⟨2236264191431 - 14612794, 10324909, 0⟩).f1.hi : ℝ) < 0 :=
        by simpa [edgeLeftO] using (Int.cast_lt (R := ℝ)).mpr hl_hi
      change ceF1 (-1, t) ≤ 0; unfold ceF1; nlinarith [aScaleR_pos])
    (fun t ht ↦ by
      have htu : |t| ≤ 1 := abs_le.mpr ht
      have hX : (⟨476423138466 - 29224533, -11004144, 0⟩ : Aff).holds t (ceX 1 t) := by
        simp only [Aff.holds, ceX]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hR : (⟨2236264191431 + 14612794, 10324909, 0⟩ : Aff).holds t (ceR 1 t) := by
        simp only [Aff.holds, ceR]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hlo := (Aff.lo_le_and_le_hi htu (evalOrbitAff_holds htu hX hR hr_ok).1).1
      have hpos : (0 : ℝ) < ((evalOrbitAff ⟨476423138466 - 29224533, -11004144, 0⟩
          ⟨2236264191431 + 14612794, 10324909, 0⟩).f1.lo : ℝ) :=
        by simpa [edgeRightO] using (Int.cast_lt (R := ℝ)).mpr hr_lo
      change 0 ≤ ceF1 (1, t); unfold ceF1; nlinarith [aScaleR_pos])
    (fun s hs ↦ by
      have hsu : |s| ≤ 1 := abs_le.mpr hs
      have hX : (⟨476423138466 + 11004144, -29224533, 0⟩ : Aff).holds s (ceX s (-1)) := by
        simp only [Aff.holds, ceX]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hR : (⟨2236264191431 - 10324909, 14612794, 0⟩ : Aff).holds s (ceR s (-1)) := by
        simp only [Aff.holds, ceR]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hhi := (Aff.lo_le_and_le_hi hsu (evalOrbitAff_holds hsu hX hR hb_ok).2.1).2
      have hneg : ((evalOrbitAff ⟨476423138466 + 11004144, -29224533, 0⟩
          ⟨2236264191431 - 10324909, 14612794, 0⟩).f2.hi : ℝ) < 0 :=
        by simpa [edgeBotO] using (Int.cast_lt (R := ℝ)).mpr hb_hi
      change ceF2 (s, -1) ≤ 0; unfold ceF2; nlinarith [aScaleR_pos])
    (fun s hs ↦ by
      have hsu : |s| ≤ 1 := abs_le.mpr hs
      have hX : (⟨476423138466 - 11004144, -29224533, 0⟩ : Aff).holds s (ceX s 1) := by
        simp only [Aff.holds, ceX]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hR : (⟨2236264191431 + 10324909, 14612794, 0⟩ : Aff).holds s (ceR s 1) := by
        simp only [Aff.holds, ceR]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']
        push_cast; ring_nf; simp
      have hlo := (Aff.lo_le_and_le_hi hsu (evalOrbitAff_holds hsu hX hR ht_ok).2.1).1
      have hpos : (0 : ℝ) < ((evalOrbitAff ⟨476423138466 - 11004144, -29224533, 0⟩
          ⟨2236264191431 + 10324909, 14612794, 0⟩).f2.lo : ℝ) :=
        by simpa [edgeTopO] using (Int.cast_lt (R := ℝ)).mpr ht_lo
      change 0 ≤ ceF2 (s, 1); unfold ceF2; nlinarith [aScaleR_pos])
  set r := ceR s t; set x := ceX s t
  have hsu : |s| ≤ 1 := abs_le.mpr hs; have htu : |t| ≤ 1 := abs_le.mpr ht
  have hXb : (⟨476423138466, 0, 29224533 + 11004144⟩ : Aff).holds 0 x := by
    dsimp only [Aff.holds, x, ceX]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']; push_cast
    rw [show (476423138466 : ℝ) - 29224533 * s - 11004144 * t - (476423138466 + 0 * 0) =
        -(29224533 * s) + -(11004144 * t) by ring]
    calc |-(29224533 * s) + -(11004144 * t)| ≤ |-(29224533 * s)| + |-(11004144 * t)| :=
          abs_add_le _ _
      _ = 29224533 * |s| + 11004144 * |t| := by simp [abs_mul]
      _ ≤ _ := by linarith
  have hRb : (⟨2236264191431, 0, 14612794 + 10324909⟩ : Aff).holds 0 r := by
    dsimp only [Aff.holds, r, ceR]; rw [mul_div_cancel₀ _ aScaleR_pos.ne']; push_cast
    rw [show (2236264191431 : ℝ) + 14612794 * s + 10324909 * t - (2236264191431 + 0 * 0) =
        14612794 * s + 10324909 * t by ring]
    calc |14612794 * s + 10324909 * t| ≤ |14612794 * s| + |10324909 * t| := abs_add_le _ _
      _ = 14612794 * |s| + 10324909 * |t| := by simp [abs_mul]
      _ ≤ _ := by linarith
  have hxu1_lo :=
    (Aff.lo_le_and_le_hi (by norm_num : |(0 : ℝ)| ≤ 1)
      (evalOrbitAff_holds (u := 0) (by norm_num : |(0 : ℝ)| ≤ 1) hXb hRb hx_ok).2.2).1
  have hxu1_gt : (2 : ℝ) * aScaleR < ((evalOrbitAff ⟨476423138466, 0, 29224533 + 11004144⟩
      ⟨2236264191431, 0, 14612794 + 10324909⟩).xu1.lo : ℝ) := by
    have hlt := (Int.cast_lt (R := ℝ)).mpr hx_lo
    push_cast at hlt; simpa only [fullBoxO] using hlt
  have hr2 : 2 < r := by
    dsimp [r, ceR]; unfold aScaleR aScale; linarith [hs.1, ht.1]
  have hx0 : 0 < x := by
    dsimp [x, ceX]; unfold aScaleR aScale; linarith [hs.2, ht.2]
  have hf1' : ((singleHumpMapAB 1 r r)^[4] (x, x)).1 -
      ((singleHumpMapAB 1 r r)^[4] (x, x)).2 = 0 := hf1
  have hf1_eq : ((singleHumpMapAB 1 r r)^[4] (x, x)).1 =
      ((singleHumpMapAB 1 r r)^[4] (x, x)).2 := sub_eq_zero.mp hf1'
  have hf2' : (singleHumpMapAB 1 r r (x, x)).1 *
      exp ((1 - (singleHumpMapAB 1 r r (x, x)).2) * r) +
      (singleHumpMapAB 1 r r (x, x)).2 - 2 = 0 := hf2
  have hxu1' : (evalOrbitAff ⟨476423138466, 0, 29224533 + 11004144⟩
      ⟨2236264191431, 0, 14612794 + 10324909⟩).xu1.lo ≤
      aScaleR * (x + (singleHumpMapAB 1 r r (x, x)).1) := hxu1_lo
  refine ⟨r, x, hr2, hx0, Prod.ext rfl hf1_eq.symm, sub_eq_zero.mp hf2',
    by nlinarith [aScaleR_pos]⟩

/-! ### 3. Genuine `1`-Periodic Single-Hump `BA` Weights and `4`-State Counterexample -/
private noncomputable def ceBeta (t : ℝ) : ℝ := max 0 (π * sin (2 * π * t))
private noncomputable def ceAlpha (t : ℝ) : ℝ := ceBeta (t - 1 / 2)
private lemma ce_weights_props :
    AdmissibleWeights 1 ceAlpha ceBeta ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (0 : ℝ) (1 / 2) → ceBeta t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (1 / 2 : ℝ) 1 → ceAlpha t = 0) ∧
    (∫ s in (0 : ℝ)..1, ceAlpha s = 1) ∧ (∫ s in (0 : ℝ)..1, ceBeta s = 1) := by
  have hβ_cont : Continuous ceBeta := by unfold ceBeta; fun_prop
  have hα_cont : Continuous ceAlpha := hβ_cont.comp (by fun_prop)
  have hβ_per : Periodic ceBeta 1 := fun t ↦ by
    unfold ceBeta; rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]
  have hα_per : Periodic ceAlpha 1 := fun t ↦ by
    unfold ceAlpha; rw [show t + 1 - 1 / 2 = (t - 1 / 2) + 1 by ring]; exact hβ_per _
  have hβ_supp : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (0 : ℝ) (1 / 2) → ceBeta t = 0 := fun t ht hnot ↦ by
    have hgt : 1 / 2 < t := by by_contra hle; exact hnot ⟨ht.1, le_of_not_gt hle⟩
    have hsin : sin (2 * π * t) ≤ 0 := by
      have h := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π * t - 2 * π)
        (by nlinarith [ht.2, pi_pos]) (by nlinarith [pi_pos])
      rwa [sin_sub_two_pi] at h
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hsin)
  have hα_supp : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (1 / 2 : ℝ) 1 → ceAlpha t = 0 := fun t ht hnot ↦ by
    have hlt : t < 1 / 2 := by by_contra hge; exact hnot ⟨le_of_not_gt hge, ht.2⟩
    have hsin : sin (2 * π * (t - 1 / 2)) ≤ 0 := by
      rw [show 2 * π * (t - 1 / 2) = -(π - 2 * π * t) by ring, sin_neg, neg_nonpos]
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, hlt, pi_pos])
        (by nlinarith [ht.1, pi_pos])
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hsin)
  have hβ_int : ∫ s in (0 : ℝ)..1, ceBeta s = 1 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hβ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hβ_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) 1)).symm
    have h2 : ∫ s in (1 / 2 : ℝ)..1, ceBeta s = 0 := by
      have hcon : ∫ s in (1 / 2 : ℝ)..1, ceBeta s = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · simp only [ceBeta, max_eq_left_iff]
            rw [show (2 : ℝ) * π * (1 / 2) = π by ring, sin_pi, mul_zero]
          · exact hβ_supp s ⟨by linarith, hs.2⟩ fun h ↦ by linarith [h.2]
      simpa using hcon
    have h1 : ∫ s in (0 : ℝ)..(1 / 2), ceBeta s = ∫ s in (0 : ℝ)..(1 / 2), π * sin (2 * π * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        exact max_eq_right (mul_nonneg pi_pos.le
          (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, pi_pos])
            (by nlinarith [hs.2, pi_pos])))
    have hcalc : ∫ s in (0 : ℝ)..(1 / 2), π * sin (2 * π * s) = 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (f := sin) (a := 0) (b := 1 / 2)
          (mul_ne_zero two_ne_zero pi_ne_zero),
        mul_zero, show 2 * π * (1 / 2) = π by ring, integral_sin, cos_zero, cos_pi, smul_eq_mul]
      field_simp [pi_ne_zero]; norm_num
    rw [hsplit, h1, h2, hcalc, add_zero]
  have hα_int : ∫ s in (0 : ℝ)..1, ceAlpha s = 1 := by
    unfold ceAlpha; rw [intervalIntegral.integral_comp_sub_right ceBeta (1 / 2),
      show (0 : ℝ) - 1 / 2 = -(1 / 2) by ring, show (1 : ℝ) - 1 / 2 = -(1 / 2) + 1 by ring,
      hβ_per.intervalIntegral_add_eq (-(1 / 2)) 0, zero_add, hβ_int]
  exact ⟨⟨one_pos, hα_cont, hβ_cont, hα_per, hβ_per, fun t ↦ ⟨le_max_left _ _, le_max_left _ _⟩⟩,
    hβ_supp, hα_supp, hα_int, hβ_int⟩
/-- Counterexample to the exact-two claim in `arXiv:2212.11280v1`, Theorem 2.2 (`\label{th2.2}`,
lines 1059–1060) for even `n ≥ 4`: at `n = 8`, there exist genuine continuous `1`-periodic
single-hump `BA` weights `α, β` with `A₁ = B₁ = 1` and `λ > 2` for which at least `4` distinct
nontrivial `8T`-periodic coexistence states satisfy `(z 0).1 + (z 0).2 = 2`. -/
theorem theorem2_2_even_antidiagonal_counterexample :
    ∃ (T lam t₀ t₁ t₂ t₃ : ℝ) (α β : ℝ → ℝ),
      AdmissibleWeights T α β ∧ 0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < t₃ ∧ t₃ ≤ T ∧
      (∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0) ∧
      (∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) ∧
      0 < ∫ s in 0..T, α s ∧ (∫ s in 0..T, α s = ∫ s in 0..T, β s) ∧
      2 / ∫ s in 0..T, α s < lam ∧
      ∃ S : Finset (ℝ → ℝ × ℝ), S.card = 4 ∧
        ∀ z ∈ S, IsNontrivialCoexistenceState (((8 : ℕ) : ℝ) * T) lam α β z ∧
          (z 0).1 + (z 0).2 = 2 := by
  classical
  obtain ⟨r, x, hr2, hx0, hdiag4, hsum2, hnot2T⟩ := exists_ce_root
  obtain ⟨hw, hβ_supp, hα_supp, hα_int, hβ_int⟩ := ce_weights_props
  have hr_pos : 0 < r := by linarith
  have hA_pos : 0 < ∫ s in (0 : ℝ)..1, ceAlpha s := by rw [hα_int]; exact one_pos
  have hAB : ∫ s in (0 : ℝ)..1, ceAlpha s = ∫ s in (0 : ℝ)..1, ceBeta s := by rw [hα_int, hβ_int]
  have hlam : 2 / ∫ s in (0 : ℝ)..1, ceAlpha s < r := by rw [hα_int, div_one]; exact hr2
  have hP_eq (p : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2) :
      volterraPoincareMap 1 r ceAlpha ceBeta p = singleHumpMapBA 1 r r p := by
    rw [volterraPoincareMap_eq_singleHumpMapBA hr_pos.le hw le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
      le_rfl (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hβ_supp hα_supp hp, hα_int, hβ_int,
      singleHumpMapBA_eq_one_mul, mul_one]
  have hP_it (k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
      (volterraPoincareMap 1 r ceAlpha ceBeta)^[k] p = (singleHumpMapBA 1 r r)^[k] p := by
    induction k generalizing p with | zero => rfl | succ m ih =>
      rw [iterate_succ_apply, iterate_succ_apply, hP_eq p hp,
        ih ((bijOn_singleHumpMapBA_posQuadrant 1 r r).mapsTo hp)]
  have hAB8 : (singleHumpMapAB 1 r r)^[8] (x, x) = (x, x) := by
    set P := singleHumpMapAB 1 r r; set Q := singleHumpMapBA (-1) r r
    have hPQ : LeftInverse P Q := fun q ↦ by simpa using singleHumpMapAB_neg_comp_BA (-1) r r q
    have hrev (k : ℕ) (p : ℝ × ℝ) : Q^[k] p = Prod.swap (P^[k] (Prod.swap p)) := by
      induction k with | zero => rfl | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih]
        simpa [P, Q, Prod.swap_swap] using
          (swap_singleHumpMapAB_swap (-1) r r (P^[m] p.swap).swap).symm
    have h4eq : P^[4] (x, x) = Q^[4] (x, x) := by
      have hs : (P^[4] (x, x)).1 = (P^[4] (x, x)).2 := (congrArg Prod.snd hdiag4).symm
      rw [hrev]; change P^[4] (x, x) = Prod.swap (P^[4] (x, x))
      exact Prod.ext hs hs.symm
    rw [show (8 : ℕ) = 4 + 4 by omega, iterate_add_apply, h4eq]
    have hinv (k : ℕ) (p : ℝ × ℝ) : P^[k] (Q^[k] p) = p := by
      induction k generalizing p with | zero => rfl | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply, ih (Q p), hPQ p]
    exact hinv 4 (x, x)
  set q₀ := singleHumpMapBA 1 r r (alphaShear 1 r (x, x))
  have hq₀_eq : q₀ = ((singleHumpMapAB 1 r r (x, x)).1 *
      exp ((1 - (singleHumpMapAB 1 r r (x, x)).2) * r), (singleHumpMapAB 1 r r (x, x)).2) := by
    change alphaShear 1 r (betaShear 1 r (alphaShear 1 r (x, x))) = _
    simp only [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply, mul_one]
  have hq₀_sum : q₀.1 + q₀.2 = 2 := by rw [hq₀_eq]; exact hsum2
  have hq₀_pos : 0 < q₀.1 ∧ 0 < q₀.2 :=
    (bijOn_singleHumpMapBA_posQuadrant 1 r r).mapsTo ⟨mul_pos hx0 (exp_pos _), hx0⟩
  have hq₀_fix8 : (singleHumpMapBA 1 r r)^[8] q₀ = q₀ := by
    have h1 := alphaShear_iterate_singleHumpMapAB 1 r r 8 (x, x); rw [hAB8] at h1
    have h2 := congrArg (singleHumpMapBA 1 r r) h1.symm
    rwa [← iterate_succ_apply' (singleHumpMapBA 1 r r) 8,
      iterate_succ_apply (singleHumpMapBA 1 r r) 8] at h2
  have hq₀_not2 : (singleHumpMapBA 1 r r)^[2] q₀ ≠ q₀ := by
    intro h2
    have h2' : (singleHumpMapBA 1 r r)^[2] (alphaShear 1 r (x, x)) = alphaShear 1 r (x, x) := by
      have hi : Injective (singleHumpMapBA 1 r r) :=
        (show LeftInverse (singleHumpMapAB (-1) r r) (singleHumpMapBA 1 r r) from
          singleHumpMapAB_neg_comp_BA 1 r r).injective
      exact hi (by rwa [← iterate_succ_apply' (singleHumpMapBA 1 r r) 2,
        iterate_succ_apply (singleHumpMapBA 1 r r) 2])
    have hab2 : (singleHumpMapAB 1 r r)^[2] (x, x) = (x, x) :=
      (show LeftInverse (alphaShear (-1) r) (alphaShear 1 r) from
        alphaShear_inv 1 r).injective (by rw [alphaShear_iterate_singleHumpMapAB, h2'])
    have h1 := ((singleHumpMapAB_sq_fixed_iff one_ne_zero hr_pos.ne' hr_pos.ne'
      ⟨hx0, hx0⟩).mp hab2).1
    have hu1 : (singleHumpMapAB 1 r r (x, x)).1 = x * exp ((1 - x) * r) := by
      simp [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply]
    rw [hu1] at hnot2T; linarith [show x * exp ((1 - x) * 1 * r) = x * exp ((1 - x) * r) by
      ring_nf]
  have hq₀_ne1 : q₀ ≠ (1, 1) := fun h ↦ hq₀_not2 (by
    rw [h]; change singleHumpMapBA 1 r r (singleHumpMapBA 1 r r (1, 1)) = (1, 1)
    simp [singleHumpMapBA_apply, alphaShear_apply, betaShear_apply])
  set q₁ := q₀.swap
  have hq₁_ne : q₁ ≠ q₀ := fun h ↦ by
    have hfst : q₀.2 = q₀.1 := congrArg Prod.fst h
    exact hq₀_ne1 (Prod.ext (by linarith) (by linarith))
  have hq₁_pos : 0 < q₁.1 ∧ 0 < q₁.2 := ⟨hq₀_pos.2, hq₀_pos.1⟩
  have hq₁_sum : q₁.1 + q₁.2 = 2 := by dsimp [q₁]; linarith
  have hBA_rev (k : ℕ) (p : ℝ × ℝ) :
      ((singleHumpMapBA 1 r r)^[k] p = p) → (singleHumpMapBA 1 r r)^[k] p.swap = p.swap := by
    intro hk
    have hAB_rev : (singleHumpMapAB (-1) r r)^[k] p = p := by
      have hi (m : ℕ) (q : ℝ × ℝ) : (singleHumpMapAB (-1) r r)^[m] ((singleHumpMapBA 1 r r)^[m] q) =
          q := by
        induction m generalizing q with | zero => rfl | succ j ih =>
          rw [iterate_succ_apply', iterate_succ_apply, ih, singleHumpMapAB_neg_comp_BA]
      simpa [hi, eq_comm] using congrArg (singleHumpMapAB (-1) r r)^[k] hk
    have hsw (m : ℕ) (q : ℝ × ℝ) :
        Prod.swap ((singleHumpMapAB (-1) r r)^[m] q) = (singleHumpMapBA 1 r r)^[m] q.swap := by
      induction m with | zero => rfl | succ j ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
        simpa [Prod.swap_swap] using
          swap_singleHumpMapAB_swap 1 r r ((singleHumpMapAB (-1) r r)^[j] q).swap
    rw [← hsw k p, hAB_rev]
  have hq₁_fix8 : (singleHumpMapBA 1 r r)^[8] q₁ = q₁ := hBA_rev 8 q₀ hq₀_fix8
  have hq₁_not2 : (singleHumpMapBA 1 r r)^[2] q₁ ≠ q₁ := fun h ↦
    hq₀_not2 (by simpa [q₁, Prod.swap_swap] using hBA_rev 2 q₁ h)
  have hlam' : 2 / √((∫ s in (0 : ℝ)..1, ceAlpha s) * ∫ s in (0 : ℝ)..1, ceBeta s) < r := by
    rwa [← hAB, sqrt_mul_self hA_pos.le]
  obtain ⟨_, h2card⟩ := singleHumpBA_twoT_ncard hw le_rfl (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hβ_supp hα_supp hA_pos (hAB ▸ hA_pos) hlam'
  have h2anti := (singleHumpBA_twoT_antidiagonal hw le_rfl (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hβ_supp hα_supp hA_pos hAB hlam).1
  obtain ⟨z₁, z₂, hz12, hpair⟩ := Set.ncard_eq_two.mp (h2anti ▸ h2card)
  have hm₁ : z₁ ∈ {z | IsNontrivialCoexistenceState (2 * 1) r ceAlpha ceBeta z ∧
      (z 0).1 + (z 0).2 = 2} := hpair ▸ Or.inl rfl
  have hm₂ : z₂ ∈ {z | IsNontrivialCoexistenceState (2 * 1) r ceAlpha ceBeta z ∧
      (z 0).1 + (z 0).2 = 2} := hpair ▸ Or.inr rfl
  have hper2to8 {z : ℝ → ℝ × ℝ} (hz : IsNontrivialCoexistenceState (2 * 1) r ceAlpha ceBeta z) :
      IsNontrivialCoexistenceState (((8 : ℕ) : ℝ) * 1) r ceAlpha ceBeta z := by
    refine ⟨⟨⟨fun t ↦ ?_, hz.1.1.2⟩, hz.1.2⟩, hz.2⟩
    rw [show ((8 : ℕ) : ℝ) * 1 = ((4 : ℕ) : ℝ) * (2 * 1) by norm_num]
    exact hz.1.1.1.nat_mul 4 t
  have h2T_fix {z : ℝ → ℝ × ℝ} (hz : IsNontrivialCoexistenceState (2 * 1) r ceAlpha ceBeta z) :
      (singleHumpMapBA 1 r r)^[2] (z 0) = z 0 := by
    have hfl : z = fun t ↦ volterraFlow r ceAlpha ceBeta 0 t (z 0) :=
      funext fun t ↦ eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.1.2 hz.1.1.2 0 t
    have hcz : IsCoexistenceState (((2 : ℕ) : ℝ) * 1) r ceAlpha ceBeta
        (fun t ↦ volterraFlow r ceAlpha ceBeta 0 t (z 0)) := by
      simpa [← hfl] using hz.1
    rw [← hP_it 2 (hz.1.2 0)]
    exact (isCoexistenceState_volterraFlow_iff_iterate_eq hr_pos.le hw (by omega : 1 ≤ 2)
      (hz.1.2 0)).mp hcz
  let w₀ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow r ceAlpha ceBeta 0 t q₀
  let w₁ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow r ceAlpha ceBeta 0 t q₁
  have hw₀0 : w₀ 0 = q₀ := volterraFlow_init r ceAlpha ceBeta 0 hq₀_pos
  have hw₁0 : w₁ 0 = q₁ := volterraFlow_init r ceAlpha ceBeta 0 hq₁_pos
  have hw₀_coex : IsNontrivialCoexistenceState (((8 : ℕ) : ℝ) * 1) r ceAlpha ceBeta w₀ := by
    refine ⟨(isCoexistenceState_volterraFlow_iff_iterate_eq hr_pos.le hw (by omega : 1 ≤ 8)
      hq₀_pos).mpr (by rw [hP_it 8 hq₀_pos, hq₀_fix8]), by rw [hw₀0]; exact hq₀_ne1⟩
  have hw₁_coex : IsNontrivialCoexistenceState (((8 : ℕ) : ℝ) * 1) r ceAlpha ceBeta w₁ := by
    refine ⟨(isCoexistenceState_volterraFlow_iff_iterate_eq hr_pos.le hw (by omega : 1 ≤ 8)
      hq₁_pos).mpr (by rw [hP_it 8 hq₁_pos, hq₁_fix8]), fun h ↦ hq₀_ne1 <| Prod.ext
        (congrArg Prod.snd (by simpa [q₁, hw₁0] using h))
        (congrArg Prod.fst (by simpa [q₁, hw₁0] using h))⟩
  have hne_w01 : w₀ ≠ w₁ := fun h ↦ hq₁_ne (by rw [← hw₁0, ← hw₀0, h])
  have hne_w0z1 : w₀ ≠ z₁ := fun h ↦ hq₀_not2 (by rw [← hw₀0, h]; exact h2T_fix hm₁.1)
  have hne_w0z2 : w₀ ≠ z₂ := fun h ↦ hq₀_not2 (by rw [← hw₀0, h]; exact h2T_fix hm₂.1)
  have hne_w1z1 : w₁ ≠ z₁ := fun h ↦ hq₁_not2 (by rw [← hw₁0, h]; exact h2T_fix hm₁.1)
  have hne_w1z2 : w₁ ≠ z₂ := fun h ↦ hq₁_not2 (by rw [← hw₁0, h]; exact h2T_fix hm₂.1)
  refine ⟨1, r, 0, 1 / 2, 1 / 2, 1, ceAlpha, ceBeta, hw, le_rfl, by norm_num, le_rfl,
    by norm_num, le_rfl, hβ_supp, hα_supp, hA_pos, hAB, hlam,
    ({w₀, w₁, z₁, z₂} : Finset (ℝ → ℝ × ℝ)), ?_, fun z hz ↦ ?_⟩
  · simp [Finset.card_insert_of_notMem, hne_w01, hne_w0z1, hne_w0z2, hne_w1z1, hne_w1z2, hz12]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨hw₀_coex, by rw [hw₀0]; exact hq₀_sum⟩
    · exact ⟨hw₁_coex, by rw [hw₁0]; exact hq₁_sum⟩
    · exact ⟨hper2to8 hm₁.1, hm₁.2⟩
    · exact ⟨hper2to8 hm₂.1, hm₂.2⟩

end Papers.arxiv_2212_11280
