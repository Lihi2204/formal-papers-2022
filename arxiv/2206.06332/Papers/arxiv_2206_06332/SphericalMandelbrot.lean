module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Boily, Dominic Rochon, "On the
   Algebraic Foundation of the Mandelbulb", arXiv:2206.06332 (v1),
   https://arxiv.org/abs/2206.06332, DOI: https://doi.org/10.1142/S0218348X23500627. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06332.SphericalProduct

/-!
# The Spherical Mandelbrot Set and the Generalized Mandelbulb

Sections 4.1 and 4.2 of Boily and Rochon, *On the Algebraic Foundation of the Mandelbulb*
(`arXiv:2206.06332v1`), defining spherical powers `spₙ(q)`, spherical polynomials, the spherical
Mandelbrot set $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}$ (degree $2$), and the generalized
Mandelbulb $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^m$ (degree $m \ge 2$), together with norm
identities, escape-growth lemmas, bounding spheres, and escape-time characterizations.

## Main declarations

* `Papers.arxiv_2206_06332.sphericalPow`: spherical power $sp_n(q)$ (Definition 5).
* `Papers.arxiv_2206_06332.norm_sphericalPow`: $\|sp_n(q)\| = \|q\|^n$ (`\label{mnormspher}`).
* `Papers.arxiv_2206_06332.SphericalPolynomial`: spherical polynomials (Definition 6).
* `Papers.arxiv_2206_06332.sphericalQuadMap`,
  `Papers.arxiv_2206_06332.sphericalMandelbrotSet`: $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}$
  (Definition 7).
* `Papers.arxiv_2206_06332.norm_iterate_sphericalQuadMap_ge`,
  `Papers.arxiv_2206_06332.norm_le_two_of_mem_sphericalMandelbrotSet`,
  `Papers.arxiv_2206_06332.norm_iterate_sphericalQuadMap_add_ge`,
  `Papers.arxiv_2206_06332.mem_sphericalMandelbrotSet_iff`:
  `\label{prealableborne}`, `\label{norm2}`, `\label{lemma}`, and `\label{theo:borne}`.
* `Papers.arxiv_2206_06332.sphericalMultibrotMap`,
  `Papers.arxiv_2206_06332.sphericalMultibrotSet`: $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^m$
  (Definition 8).
* `Papers.arxiv_2206_06332.norm_iterate_sphericalMultibrotMap_ge`,
  `Papers.arxiv_2206_06332.norm_le_of_mem_sphericalMultibrotSet`,
  `Papers.arxiv_2206_06332.norm_iterate_sphericalMultibrotMap_add_ge`,
  `Papers.arxiv_2206_06332.mem_sphericalMultibrotSet_iff`:
  `\label{mprealableborne}`, `\label{mnorm}`, `\label{mlemma}`, and the escape-time iff
  characterization for $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^m$ ($m \ge 2$).

## Source correspondence

* `Article_Final_05.tex` (`\label{sec:mandelbrot}`, §4.1–4.2):
  - Definition 5: `sphericalPow`.
  - Definition 6: `SphericalPolynomial`, `SphericalPolynomial.eval`, `sphericalQuadPoly`,
    `sphericalMultibrotPoly`.
  - Definition 7: `sphericalQuadMap`, `sphericalMandelbrotSet`.
  - Theorem 8 (`\label{mnormspher}`): `norm_sphericalPow`.
  - Lemma 1 (`\label{prealableborne}`): `norm_iterate_sphericalQuadMap_ge`.
  - Theorem 9 (`\label{norm2}`): `norm_le_two_of_mem_sphericalMandelbrotSet`.
  - Lemma 2 (`\label{lemma}`): `norm_iterate_sphericalQuadMap_add_ge`.
  - Theorem 10 (`\label{theo:borne}`): `mem_sphericalMandelbrotSet_iff`.
  - Definition 8: `sphericalMultibrotMap`, `sphericalMultibrotSet`.
  - Lemma 3 (`\label{mprealableborne}`): `norm_iterate_sphericalMultibrotMap_ge`.
  - Theorem 11 (`\label{mnorm}`): `norm_le_of_mem_sphericalMultibrotSet`.
  - Lemma 4 (`\label{mlemma}`): `norm_iterate_sphericalMultibrotMap_add_ge`.
  - Theorem 12: `mem_sphericalMultibrotSet_iff`.

Note: `norm_iterate_sphericalMultibrotMap_add_ge` (Lemma 4) is proved directly via Bernoulli's
inequality, avoiding an algebraic factoring slip in an intermediate step of the source proof;
the statement itself holds unconditionally for `m ≥ 2` (see `README.md` and
`VariationsAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2206_06332

open Filter
open scoped Quaternion

/-! ### 1. Spherical Powers and Spherical Polynomials -/

/-- Spherical `n`-th power `spₙ(q)` of a pure quaternion `q`:
`ρ^n (i sin(nφ) cos(nθ) + j sin(nφ) sin(nθ) + k cos(nφ))`. -/
noncomputable def sphericalPow (n : ℕ) (q : PureQuat) : PureQuat :=
  fromSpherical (sphericalRho q ^ n) ((n : ℝ) * sphericalTheta q) ((n : ℝ) * sphericalPhi q)

/-- Definitional formula for `sphericalPow`. -/
theorem sphericalPow_def (n : ℕ) (q : PureQuat) :
    sphericalPow n q =
      fromSpherical (sphericalRho q ^ n) ((n : ℝ) * sphericalTheta q)
        ((n : ℝ) * sphericalPhi q) := by
  rfl

@[simp]
theorem sphericalPow_zero (q : PureQuat) : sphericalPow 0 q = pureK := by
  ext <;> simp [sphericalPow_def]

@[simp]
theorem sphericalPow_one (q : PureQuat) : sphericalPow 1 q = q := by
  rw [sphericalPow_def]
  simp only [pow_one, Nat.cast_one, one_mul, fromSpherical_toSpherical]

theorem sphericalPow_two (q : PureQuat) : sphericalPow 2 q = q ×ₛ q := by
  rw [sphericalPow_def, sphericalMul_def, sq, Nat.cast_ofNat, ← two_mul, ← two_mul]

@[simp]
theorem sphericalPow_zero_right {n : ℕ} (hn : n ≠ 0) : sphericalPow n 0 = 0 := by
  rw [sphericalPow_def, sphericalRho_zero, zero_pow hn, fromSpherical_zero_left]

/-- Theorem 8 (`\label{mnormspher}`): for every `n : ℕ` and pure quaternion `q`,
`‖spₙ(q)‖ = ‖q‖ ^ n`. -/
theorem norm_sphericalPow (n : ℕ) (q : PureQuat) :
    ‖(sphericalPow n q : ℍ)‖ = ‖(q : ℍ)‖ ^ n := by
  rw [sphericalPow_def, norm_fromSpherical_of_nonneg (pow_nonneg (sphericalRho_nonneg q) n),
    sphericalRho_def]

/-- A spherical polynomial of degree `n` over `PureQuat`:
`P(q) = aₙ ×ₛ spₙ(q) + ... + a₁ ×ₛ q + a₀` with `aₙ ≠ 0`. -/
structure SphericalPolynomial where
  /-- Degree of the spherical polynomial. -/
  degree : ℕ
  /-- Coefficients `a₀, ..., aₙ ∈ Im ℍ` indexed by `Fin (degree + 1)`. -/
  coeffs : Fin (degree + 1) → PureQuat
  /-- Nonvanishing of the leading coefficient `aₙ`. -/
  leading_ne_zero : coeffs (Fin.last degree) ≠ 0

/-- Evaluate a `SphericalPolynomial` at `q : PureQuat`. -/
noncomputable def SphericalPolynomial.eval (P : SphericalPolynomial) (q : PureQuat) : PureQuat :=
  ∑ k : Fin (P.degree + 1), P.coeffs k ×ₛ sphericalPow k.1 q

/-- Definitional formula for `SphericalPolynomial.eval`. -/
theorem SphericalPolynomial.eval_def (P : SphericalPolynomial) (q : PureQuat) :
    P.eval q = ∑ k : Fin (P.degree + 1), P.coeffs k ×ₛ sphericalPow k.1 q := by
  rfl

/-! ### 2. Generalized Spherical Mandelbrot Sets `ℳ_{Im ℍ}` and `ℳ_{Im ℍ}^m` -/

/-- The quadratic spherical map `Q_c(q) = sp₂(q) + c` on `PureQuat`. -/
noncomputable def sphericalQuadMap (c q : PureQuat) : PureQuat :=
  sphericalPow 2 q + c

/-- Definitional formula for `sphericalQuadMap`. -/
theorem sphericalQuadMap_def (c q : PureQuat) :
    sphericalQuadMap c q = sphericalPow 2 q + c := by
  rfl

@[simp]
theorem sphericalQuadMap_zero_right (c : PureQuat) : sphericalQuadMap c 0 = c := by
  simp [sphericalQuadMap_def]

/-- The spherical Mandelbrot set `ℳ_{Im ℍ} = {c ∈ Im ℍ | {Q_c^[n] 0}_{n ∈ ℕ} is bounded}`. -/
def sphericalMandelbrotSet : Set PureQuat :=
  {c : PureQuat | Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalQuadMap c)^[n] 0)}

/-- Definitional formula for `sphericalMandelbrotSet`. -/
theorem sphericalMandelbrotSet_def :
    sphericalMandelbrotSet =
      {c : PureQuat | Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalQuadMap c)^[n] 0)} := by
  rfl

@[simp]
theorem mem_sphericalMandelbrotSet_iff_isBounded {c : PureQuat} :
    c ∈ sphericalMandelbrotSet ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalQuadMap c)^[n] 0) :=
  Iff.rfl

/-- The degree-`m` spherical map `Q_{m,c}(q) = spₘ(q) + c` on `PureQuat`. -/
noncomputable def sphericalMultibrotMap (m : ℕ) (c q : PureQuat) : PureQuat :=
  sphericalPow m q + c

/-- Definitional formula for `sphericalMultibrotMap`. -/
theorem sphericalMultibrotMap_def (m : ℕ) (c q : PureQuat) :
    sphericalMultibrotMap m c q = sphericalPow m q + c := by
  rfl

theorem sphericalMultibrotMap_two (c q : PureQuat) :
    sphericalMultibrotMap 2 c q = sphericalQuadMap c q := by
  rfl

theorem sphericalMultibrotMap_two_eq (c : PureQuat) :
    sphericalMultibrotMap 2 c = sphericalQuadMap c := by
  rfl

@[simp]
theorem sphericalMultibrotMap_zero_right {m : ℕ} (hm : m ≠ 0) (c : PureQuat) :
    sphericalMultibrotMap m c 0 = c := by
  simp [sphericalMultibrotMap_def, hm]

/-- The degree-`m` spherical Mandelbrot set (Mandelbulb for `m = 8`):
`ℳ_{Im ℍ}^m = {c ∈ Im ℍ | {Q_{m,c}^[n] 0}_{n ∈ ℕ} is bounded}`. -/
def sphericalMultibrotSet (m : ℕ) : Set PureQuat :=
  {c : PureQuat | Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalMultibrotMap m c)^[n] 0)}

/-- Definitional formula for `sphericalMultibrotSet`. -/
theorem sphericalMultibrotSet_def (m : ℕ) :
    sphericalMultibrotSet m =
      {c : PureQuat |
        Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalMultibrotMap m c)^[n] 0)} := by
  rfl

@[simp]
theorem mem_sphericalMultibrotSet_iff_isBounded {m : ℕ} {c : PureQuat} :
    c ∈ sphericalMultibrotSet m ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalMultibrotMap m c)^[n] 0) :=
  Iff.rfl

theorem sphericalMultibrotSet_two : sphericalMultibrotSet 2 = sphericalMandelbrotSet := by rfl

/-- `Q_{m,c}` realized as a `SphericalPolynomial` of degree `m`. -/
def sphericalMultibrotPoly (m : ℕ) (c : PureQuat) : SphericalPolynomial where
  degree := m
  coeffs k := if k.1 = m then pureK else if k.1 = 0 then c else 0
  leading_ne_zero := by
    simp only [Fin.val_last, ↓reduceIte]
    intro h
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) h
    simp at hk

/-- Evaluation of `sphericalMultibrotPoly m c` matches `sphericalMultibrotMap m c` for `m ≥ 1`. -/
theorem eval_sphericalMultibrotPoly {m : ℕ} (hm : 1 ≤ m) (c q : PureQuat) :
    (sphericalMultibrotPoly m c).eval q = sphericalMultibrotMap m c q := by
  rw [SphericalPolynomial.eval_def, sphericalMultibrotMap_def]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one] at *
  change (∑ k : Fin (d + 1 + 1),
      (sphericalMultibrotPoly (d + 1) c).coeffs k ×ₛ sphericalPow k.1 q) =
    sphericalPow (d + 1) q + c
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hrest :
      (∑ i : Fin d,
          (sphericalMultibrotPoly (d + 1) c).coeffs i.succ.castSucc ×ₛ
            sphericalPow i.succ.castSucc.1 q) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [sphericalMultibrotPoly, i.isLt.ne]
  have hlast : (sphericalMultibrotPoly (d + 1) c).coeffs (Fin.last (d + 1)) ×ₛ
      sphericalPow (Fin.last (d + 1)).1 q = sphericalPow (d + 1) q := by
    simp [sphericalMultibrotPoly]
  have hzero : (sphericalMultibrotPoly (d + 1) c).coeffs (0 : Fin (d + 1)).castSucc ×ₛ
      sphericalPow (0 : Fin (d + 1)).castSucc.1 q = c := by
    simp [sphericalMultibrotPoly]
  rw [hlast, hzero, hrest, add_zero, add_comm]

/-- `Q_c` realized as a `SphericalPolynomial` of degree `2`. -/
def sphericalQuadPoly (c : PureQuat) : SphericalPolynomial :=
  sphericalMultibrotPoly 2 c

/-- Evaluation of `sphericalQuadPoly c` matches `sphericalQuadMap c`. -/
theorem eval_sphericalQuadPoly (c q : PureQuat) :
    (sphericalQuadPoly c).eval q = sphericalQuadMap c q :=
  eval_sphericalMultibrotPoly (by decide) c q

/-! ### 3. Escape Bounds and Exact Characterizations for `ℳ_{Im ℍ}^m` and `ℳ_{Im ℍ}` -/

private lemma norm_sphericalMultibrotMap_sub_ge (m : ℕ) (c q : PureQuat) :
    ‖(q : ℍ)‖ ^ m - ‖(c : ℍ)‖ ≤ ‖(sphericalMultibrotMap m c q : ℍ)‖ := by
  have htri : ‖(sphericalPow m q : ℍ)‖ - ‖(c : ℍ)‖ ≤
      ‖(sphericalPow m q : ℍ) + (c : ℍ)‖ := by
    have h := norm_add_le ((sphericalPow m q : ℍ) + (c : ℍ)) (-(c : ℍ))
    rw [add_neg_cancel_right, norm_neg] at h
    linarith
  rw [norm_sphericalPow] at htri
  exact htri

private lemma rpow_inv_sub_one_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ((2 : ℝ) ^ (1 / ((m : ℝ) - 1))) ^ (m - 1) = 2 := by
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, hcast,
    one_div_mul_cancel hm_sub_pos.ne', Real.rpow_one]

private lemma rpow_inv_sub_one_pow_m {m : ℕ} (hm : 2 ≤ m) :
    ((2 : ℝ) ^ (1 / ((m : ℝ) - 1))) ^ m = 2 * (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) := by
  have hsplit : m = (m - 1) + 1 := by omega
  calc ((2 : ℝ) ^ (1 / ((m : ℝ) - 1))) ^ m
      = ((2 : ℝ) ^ (1 / ((m : ℝ) - 1))) ^ ((m - 1) + 1) := by nth_rw 2 [hsplit]
    _ = ((2 : ℝ) ^ (1 / ((m : ℝ) - 1))) ^ (m - 1) * (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) :=
        pow_succ _ _
    _ = 2 * (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) := by rw [rpow_inv_sub_one_pow_sub_one hm]

private lemma one_lt_rpow_inv_sub_one {m : ℕ} (hm : 2 ≤ m) :
    1 < (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) := by
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hm_sub_pos)

/-- Lemma 3 (`\label{mprealableborne}`): for `m ≥ 2` and `‖c‖^(m-1) > 2`, every iterate `n ≥ 1`
satisfies `‖Q_{m,c}^[n] 0‖ ≥ ‖c‖ (‖c‖^(m-1) - 1)^(n-1)`. -/
theorem norm_iterate_sphericalMultibrotMap_ge {m : ℕ} (hm : 2 ≤ m) {c : PureQuat}
    (hc : 2 < ‖(c : ℍ)‖ ^ (m - 1)) :
    ∀ {n : ℕ}, 1 ≤ n →
      ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (n - 1) ≤
        ‖((sphericalMultibrotMap m c)^[n] 0 : ℍ)‖ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp [sphericalMultibrotMap_zero_right (by omega : m ≠ 0)]
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply']
    have htri := norm_sphericalMultibrotMap_sub_ge m c ((sphericalMultibrotMap m c)^[k] 0)
    have hpow_le : (‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1)) ^ m ≤
        ‖((sphericalMultibrotMap m c)^[k] 0 : ℍ)‖ ^ m :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)) ih m
    have hbase_ge : 1 ≤ (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) :=
      one_le_pow₀ (by linarith)
    have hpow_ge : (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) ≤
        ((‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1)) ^ m :=
      le_self_pow₀ hbase_ge (by omega)
    have hc_pow : ‖(c : ℍ)‖ ^ m = ‖(c : ℍ)‖ * ‖(c : ℍ)‖ ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ']
    have hstep : ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ k ≤
        (‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1)) ^ m - ‖(c : ℍ)‖ := by
      rw [mul_pow, hc_pow]
      have h1 : ‖(c : ℍ)‖ * ‖(c : ℍ)‖ ^ (m - 1) * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) ≤
          ‖(c : ℍ)‖ * ‖(c : ℍ)‖ ^ (m - 1) * ((‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1)) ^ m :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      have h2 : ‖(c : ℍ)‖ ≤ ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) :=
        le_mul_of_one_le_right (norm_nonneg _) hbase_ge
      have hk_eq : k = (k - 1) + 1 := by omega
      calc ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ k
          = ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ ((k - 1) + 1) := by rw [← hk_eq]
        _ = ‖(c : ℍ)‖ * ‖(c : ℍ)‖ ^ (m - 1) * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) -
              ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1) := by rw [pow_succ]; ring
        _ ≤ ‖(c : ℍ)‖ * ‖(c : ℍ)‖ ^ (m - 1) * ((‖(c : ℍ)‖ ^ (m - 1) - 1) ^ (k - 1)) ^ m -
              ‖(c : ℍ)‖ := by linarith
    linarith

/-- Lemma 1 (`\label{prealableborne}`): for `‖c‖ > 2` and `n ≥ 1`,
`‖Q_c^[n] 0‖ ≥ ‖c‖ (‖c‖ - 1)^(n-1)`. -/
theorem norm_iterate_sphericalQuadMap_ge {c : PureQuat} (hc : 2 < ‖(c : ℍ)‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖(c : ℍ)‖ * (‖(c : ℍ)‖ - 1) ^ (n - 1) ≤ ‖((sphericalQuadMap c)^[n] 0 : ℍ)‖ := by
  have h := norm_iterate_sphericalMultibrotMap_ge (m := 2) (by decide) (by simpa using hc) hn
  rw [sphericalMultibrotMap_two_eq] at h
  simpa using h

/-- Theorem 11 (`\label{mnorm}`): for `m ≥ 2`, every `c ∈ ℳ_{Im ℍ}^m` satisfies
`‖c‖ ≤ 2^(1/(m-1))`. -/
theorem norm_le_of_mem_sphericalMultibrotSet {m : ℕ} (hm : 2 ≤ m) {c : PureQuat}
    (hc : c ∈ sphericalMultibrotSet m) :
    ‖(c : ℍ)‖ ≤ (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) := by
  by_contra hgt
  push Not at hgt
  set R : ℝ := (2 : ℝ) ^ (1 / ((m : ℝ) - 1))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos zero_lt_two _
  have hc_pow_gt : 2 < ‖(c : ℍ)‖ ^ (m - 1) := by
    have hpow := pow_lt_pow_left₀ hgt hR_pos.le (by omega : m - 1 ≠ 0)
    rwa [rpow_inv_sub_one_pow_sub_one hm] at hpow
  have hc_pos : 0 < ‖(c : ℍ)‖ := hR_pos.trans hgt
  have htend : Tendsto (fun k : ℕ ↦ ‖(c : ℍ)‖ * (‖(c : ℍ)‖ ^ (m - 1) - 1) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop hc_pos
  rw [mem_sphericalMultibrotSet_iff_isBounded, Metric.isBounded_iff_subset_closedBall 0] at hc
  obtain ⟨B, hB⟩ := hc
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend (B + 1)).exists
  have hge := norm_iterate_sphericalMultibrotMap_ge hm hc_pow_gt (n := k + 1) (by omega)
  have hle : ‖((sphericalMultibrotMap m c)^[k + 1] 0 : ℍ)‖ ≤ B := by
    have hmem := hB ⟨k + 1, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  rw [Nat.add_sub_cancel] at hge
  linarith

/-- Theorem 9 (`\label{norm2}`): every `c ∈ ℳ_{Im ℍ}` satisfies `‖c‖ ≤ 2`. -/
theorem norm_le_two_of_mem_sphericalMandelbrotSet {c : PureQuat}
    (hc : c ∈ sphericalMandelbrotSet) :
    ‖(c : ℍ)‖ ≤ 2 := by
  have h := norm_le_of_mem_sphericalMultibrotSet (m := 2) (by decide) hc
  norm_num at h
  exact h

/-- Lemma 4 (`\label{mlemma}`): for `m ≥ 2`, if `‖c‖ ≤ 2^(1/(m-1))` and
`‖Q_{m,c}^[n] 0‖ = 2^(1/(m-1)) + δ` with `δ > 0` and `n ≥ 1`, then for all `k ≥ 1`,
`‖Q_{m,c}^[n+k] 0‖ ≥ 2^(1/(m-1)) + (2m)^k δ`. -/
theorem norm_iterate_sphericalMultibrotMap_add_ge {m : ℕ} (hm : 2 ≤ m) {c : PureQuat} {δ : ℝ}
    (hδ : 0 < δ) (hc : ‖(c : ℍ)‖ ≤ (2 : ℝ) ^ (1 / ((m : ℝ) - 1))) {n : ℕ} (_hn : 1 ≤ n)
    (hinit : ‖((sphericalMultibrotMap m c)^[n] 0 : ℍ)‖ = (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) + δ) :
    ∀ {k : ℕ}, 1 ≤ k →
      (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) + (2 * (m : ℝ)) ^ k * δ ≤
        ‖((sphericalMultibrotMap m c)^[n + k] 0 : ℍ)‖ := by
  set R : ℝ := (2 : ℝ) ^ (1 / ((m : ℝ) - 1))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos zero_lt_two _
  have hstep_gen : ∀ (q : PureQuat) (t : ℝ), 0 < t → R + t ≤ ‖(q : ℍ)‖ →
      R + (2 * (m : ℝ)) * t ≤ ‖(sphericalMultibrotMap m c q : ℍ)‖ := by
    intro q t ht hq
    have htri := norm_sphericalMultibrotMap_sub_ge m c q
    have hpow_le : (R + t) ^ m ≤ ‖(q : ℍ)‖ ^ m := pow_le_pow_left₀ (by linarith) hq m
    have hbern : 1 + (m : ℝ) * (t / R) ≤ (1 + t / R) ^ m := by
      have htR : -2 ≤ t / R := by
        have : 0 ≤ t / R := div_nonneg ht.le hR_pos.le
        linarith
      exact one_add_mul_le_pow htR m
    have hRt : R + t = R * (1 + t / R) := by
      field_simp [hR_pos.ne']
    have hpow_est : 2 * R + 2 * (m : ℝ) * t ≤ (R + t) ^ m := by
      rw [hRt, mul_pow, rpow_inv_sub_one_pow_m hm]
      calc 2 * R + 2 * (m : ℝ) * t
          = (2 * R) * (1 + (m : ℝ) * (t / R)) := by field_simp [hR_pos.ne']
        _ ≤ (2 * R) * (1 + t / R) ^ m := mul_le_mul_of_nonneg_left hbern (by positivity)
    linarith
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply', pow_one]
    exact hstep_gen ((sphericalMultibrotMap m c)^[n] 0) δ hδ hinit.ge
  | succ j hj ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    have h2m_pos : 0 < (2 * (m : ℝ)) ^ j * δ := by positivity
    have hge := hstep_gen ((sphericalMultibrotMap m c)^[n + j] 0) ((2 * (m : ℝ)) ^ j * δ)
      h2m_pos ih
    rw [pow_succ']
    linarith

/-- Lemma 2 (`\label{lemma}`): if `δ > 0`, `‖c‖ ≤ 2`, and `‖Q_c^[m] 0‖ = 2 + δ` for `m ≥ 1`,
then `‖Q_c^[m + n] 0‖ ≥ 2 + 4^n δ` for all `n ≥ 1`. -/
theorem norm_iterate_sphericalQuadMap_add_ge {c : PureQuat} {δ : ℝ} (hδ : 0 < δ)
    (hc : ‖(c : ℍ)‖ ≤ 2) {m : ℕ} (hm : 1 ≤ m)
    (hinit : ‖((sphericalQuadMap c)^[m] 0 : ℍ)‖ = 2 + δ) :
    ∀ {n : ℕ}, 1 ≤ n → 2 + 4 ^ n * δ ≤ ‖((sphericalQuadMap c)^[m + n] 0 : ℍ)‖ := by
  intro n hn
  have hc' : ‖(c : ℍ)‖ ≤ (2 : ℝ) ^ (1 / ((2 : ℝ) - 1)) := by norm_num; exact hc
  have hinit' : ‖((sphericalMultibrotMap 2 c)^[m] 0 : ℍ)‖ =
      (2 : ℝ) ^ (1 / ((2 : ℝ) - 1)) + δ := by
    rw [sphericalMultibrotMap_two_eq, hinit]
    norm_num
  have h := norm_iterate_sphericalMultibrotMap_add_ge (m := 2) (by decide) hδ hc' hm hinit' hn
  rw [sphericalMultibrotMap_two_eq] at h
  norm_num at h
  exact h

/-- Theorem 12 (`\label{sec:mandelbrot}`): for `m ≥ 2`, `c ∈ ℳ_{Im ℍ}^m` if and only if
`‖Q_{m,c}^[n] 0‖ ≤ 2^(1/(m-1))` for all `n ∈ ℕ`. -/
theorem mem_sphericalMultibrotSet_iff {m : ℕ} (hm : 2 ≤ m) {c : PureQuat} :
    c ∈ sphericalMultibrotSet m ↔
      ∀ n : ℕ, ‖((sphericalMultibrotMap m c)^[n] 0 : ℍ)‖ ≤ (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) := by
  set R : ℝ := (2 : ℝ) ^ (1 / ((m : ℝ) - 1))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos zero_lt_two _
  constructor
  · intro hc n
    have hc_le : ‖(c : ℍ)‖ ≤ R := norm_le_of_mem_sphericalMultibrotSet hm hc
    by_contra hgt
    push Not at hgt
    have hn_ge1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hgt
        linarith
      · exact hpos
    set δ : ℝ := ‖((sphericalMultibrotMap m c)^[n] 0 : ℍ)‖ - R
    have hδ : 0 < δ := sub_pos.mpr hgt
    have hinit : ‖((sphericalMultibrotMap m c)^[n] 0 : ℍ)‖ = R + δ := by
      dsimp [δ]; ring
    have h2m_gt1 : 1 < (2 * (m : ℝ)) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have htend : Tendsto (fun k : ℕ ↦ R + (2 * (m : ℝ)) ^ k * δ) atTop atTop :=
      tendsto_const_nhds.add_atTop ((tendsto_pow_atTop_atTop_of_one_lt h2m_gt1).atTop_mul_const hδ)
    rw [mem_sphericalMultibrotSet_iff_isBounded, Metric.isBounded_iff_subset_closedBall 0] at hc
    obtain ⟨B, hB⟩ := hc
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend (B + 1))
    set k := max k0 1
    have hk_ge1 : 1 ≤ k := le_max_right _ _
    have hk_bound : B + 1 ≤ R + (2 * (m : ℝ)) ^ k * δ := hk0 k (le_max_left _ _)
    have hiter_ge := norm_iterate_sphericalMultibrotMap_add_ge hm hδ hc_le hn_ge1 hinit hk_ge1
    have hiter_le : ‖((sphericalMultibrotMap m c)^[n + k] 0 : ℍ)‖ ≤ B := by
      have hmem := hB ⟨n + k, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    linarith
  · intro hle
    rw [mem_sphericalMultibrotSet_iff_isBounded, Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hle n

/-- Theorem 10 (`\label{theo:borne}`): a pure quaternion `c` belongs to the spherical Mandelbrot
set `ℳ_{Im ℍ}` if and only if `‖Q_c^[n] 0‖ ≤ 2` for all `n ∈ ℕ`. -/
theorem mem_sphericalMandelbrotSet_iff {c : PureQuat} :
    c ∈ sphericalMandelbrotSet ↔ ∀ n : ℕ, ‖((sphericalQuadMap c)^[n] 0 : ℍ)‖ ≤ 2 := by
  have h := mem_sphericalMultibrotSet_iff (m := 2) (by decide) (c := c)
  rw [sphericalMultibrotSet_two, sphericalMultibrotMap_two_eq] at h
  have h2 : (2 : ℝ) ^ (1 / ((2 : ℕ) - (1 : ℝ))) = 2 := by norm_num
  simpa only [h2] using h

end Papers.arxiv_2206_06332
