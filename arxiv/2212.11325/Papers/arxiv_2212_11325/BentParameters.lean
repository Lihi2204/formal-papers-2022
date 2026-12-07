module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, "Bent functions and
   strongly regular graphs", arXiv:2212.11325 (v2), https://arxiv.org/abs/2212.11325v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Papers.arxiv_2212_11325.StronglyRegular

/-!
# Strongly Regular Graph Parameter Dichotomy and Quadric Bent Function Families

Formalizes the parameter dichotomy for strongly regular Cayley graphs of bent Boolean functions,
the hyperbolic and elliptic quadric bent families on $\mathbb{Z}_2^{2m}$ and their canonical
Mathlib `QuadraticForm` realizations, their identification with complements of affine polar graphs
$VO^{\pm}(2m, 2)$, the low-dimensional parameter table for $n \in \{2, 4, 6, 8, 10\}$, and
genuine-carrier counterexamples for the two typographical parameter entries in Valentino Smaldore,
*Bent functions and strongly regular graphs* (`arXiv:2212.11325v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11325.bent_cayleyEigenvalue_abs_eq`,
  `Papers.arxiv_2212_11325.bent_srgEig_eq`,
  `Papers.arxiv_2212_11325.bent_lambda_mu_from_spectrum`,
  `Papers.arxiv_2212_11325.bent_boolCayleyGraph_srg_dichotomy`:
  non-principal Cayley eigenvalue magnitudes, SRG spectral parameter recovery, and exclusive
  dichotomy between the two $\mathrm{srg}(2^n, (2^n \pm 2^{n/2})/2, (2^n \pm 2^{n/2} - 2^{n-1})/2,
  (2^n \pm 2^{n/2} - 2^{n-1})/2)$ parameter branches for bent functions with $f(0) = 0$.
* `Papers.arxiv_2212_11325.hyperbolicQuadric`, `Papers.arxiv_2212_11325.ellipticQuadric`,
  `Papers.arxiv_2212_11325.hyperbolicQuadraticForm`,
  `Papers.arxiv_2212_11325.ellipticQuadraticForm`,
  `Papers.arxiv_2212_11325.zmodWalshTransform_hyperbolicQuadric`,
  `Papers.arxiv_2212_11325.zmodWalshTransform_ellipticQuadric`,
  `Papers.arxiv_2212_11325.isBent_hyperbolicQuadric`,
  `Papers.arxiv_2212_11325.isBent_ellipticQuadric`,
  `Papers.arxiv_2212_11325.card_boolSupport_hyperbolicQuadric`,
  `Papers.arxiv_2212_11325.card_boolSupport_ellipticQuadric`,
  `Papers.arxiv_2212_11325.isSRGWith_boolCayleyGraph_hyperbolicQuadric`,
  `Papers.arxiv_2212_11325.isSRGWith_boolCayleyGraph_ellipticQuadric`:
  general $2m$-variable hyperbolic and elliptic quadrics over $\mathbb{Z}_2$, canonical
  `QuadraticForm (ZMod 2) (Fin (2 * m) → ZMod 2)` lifts, exact Walsh spectra, bentness, support
  cardinalities, and strongly regular Cayley graph parameters.
* `Papers.arxiv_2212_11325.affinePolarGraph`,
  `Papers.arxiv_2212_11325.affinePolarQuadraticGraph`,
  `Papers.arxiv_2212_11325.compl_affinePolarGraph_eq_boolCayleyGraph`,
  `Papers.arxiv_2212_11325.isSRGWith_compl_affinePolarGraph_ellipticQuadric`,
  `Papers.arxiv_2212_11325.isSRGWith_compl_affinePolarGraph_hyperbolicQuadric`,
  `Papers.arxiv_2212_11325.isSRGWith_compl_affinePolarQuadraticGraph_elliptic`,
  `Papers.arxiv_2212_11325.isSRGWith_compl_affinePolarQuadraticGraph_hyperbolic`:
  affine polar graphs on $\mathbb{Z}_2^n$ and the identity $(VO^{\mp}(2m, 2))^c = G_Q$.
* `Papers.arxiv_2212_11325.boolCayleyGraph_ellipticQuadric_one_eq_top`,
  `Papers.arxiv_2212_11325.example_n2_elliptic_srg` through
  `Papers.arxiv_2212_11325.example_n10_hyperbolic_srg`,
  `Papers.arxiv_2212_11325.not_isSRGWith_complete_fin2_four_three_one_one`,
  `Papers.arxiv_2212_11325.not_isSRGWith_sixteen_ten_two_two`:
  explicit SRG instantiations for $n = 2, 4, 6, 8, 10$ and refutations of
  $\mathrm{srg}(4, 3, 1, 1)$ on $K_4$ and $\mathrm{srg}(16, 10, 2, 2)$.

## Source correspondence

* `main.tex` lines 152–162: `bent_cayleyEigenvalue_abs_eq`,
  `bent_srgEig_eq`, `bent_lambda_mu_from_spectrum`, `bent_boolCayleyGraph_srg_dichotomy`.
* `main.tex` lines 164–189: `hyperbolicQuadric`, `ellipticQuadric`,
  `affinePolarGraph`, `compl_affinePolarGraph_eq_boolCayleyGraph`, `example_n2_elliptic_srg`
  through `example_n10_hyperbolic_srg`, `not_isSRGWith_complete_fin2_four_three_one_one`,
  `not_isSRGWith_sixteen_ten_two_two`.

## Formalization Notes

* Loopless simple-graph parameter dichotomy (`main.tex` lines 152–158) requires $f(0) = 0$ (and
  $1 \le n$ so $2^{n-1} \in \mathbb{N}$); see `bent_loop_counterexample_fin4` in
  `StronglyRegular.lean`.
* In the low-dimensional parameter list (`main.tex` lines 168 and 173), $\mathrm{srg}(4, 3, 1, 1)$
  for $K_4$ ($n = 2$) and $\mathrm{srg}(16, 10, 2, 2)$ ($n = 4$) are typographical slips for
  $\mathrm{srg}(4, 3, 2, 2)$ and $\mathrm{srg}(16, 6, 2, 2)$, refuted by
  `not_isSRGWith_complete_fin2_four_three_one_one` and `not_isSRGWith_sixteen_ten_two_two`.
-/

public section

namespace Papers.arxiv_2212_11325

section ParameterDichotomy

private lemma zmod2_zero_or_one_bp (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmodWalshTransform_fin_sum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    BooleanFunction.zmodWalshTransform f w =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (f x + dotProduct x w) := by
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  rw [BooleanFunction.zmodWalshTransform_apply, BooleanFunction.zmodFourier_apply, Fintype.card_fin]
  congr 1
  have huniv : (@Finset.univ (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube) = Finset.univ :=
    by rw [hinst]
  rw [huniv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [BooleanFunction.zmod2Sign_add]

private lemma two_pow_mul_zmodWalshTransform_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f 0 =
      (2 : ℝ) ^ n - 2 * ((boolSupport f).card : ℝ) := by
  rw [zmodWalshTransform_fin_sum, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hterm : ∀ x : Fin n → ZMod 2,
      BooleanFunction.zmod2Sign (f x + dotProduct x 0) =
        1 - 2 * (if x ∈ boolSupport f then (1 : ℝ) else 0) := fun x ↦ by
    rw [dotProduct_zero, add_zero]
    rcases zmod2_zero_or_one_bp (f x) with h0 | h1
    · simp [h0, mem_boolSupport_iff]
    · simp [h1, mem_boolSupport_iff]; norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  simp [Fintype.card_fin]

/-- For $n \ge 1$ and any bent Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$, the principal
Cayley eigenvalue equals $|\Omega_f|$ and every non-principal Cayley eigenvalue has magnitude
$2^{n/2 - 1}$. -/
theorem bent_cayleyEigenvalue_abs_eq {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    ((cayleyEigenvalue f 0 : ℚ) : ℝ) = (boolSupport f).card ∧
      ∀ {w : Fin n → ZMod 2}, w ≠ 0 →
        |((cayleyEigenvalue f w : ℚ) : ℝ)| = (2 : ℝ) ^ (n / 2 - 1) := by
  obtain ⟨m, rfl⟩ := hf.even
  have hm : 1 ≤ m := by omega
  obtain ⟨hw0, hwnz⟩ := cayleyEigenvalue_eq_walsh f
  have hz0 := two_pow_mul_zmodWalshTransform_zero f
  refine ⟨by linarith, fun {w} hw ↦ ?_⟩
  have hbent := (BooleanFunction.isZModBent_iff.mp ((isBent_iff_isZModBent f).mp hf)) w
  rw [Fintype.card_fin] at hbent
  have hrpow : (2 : ℝ) ^ (m + m) * (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2) =
      2 * (2 : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (m + m), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((m + m : ℕ) : ℝ) + -((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hmul : |(2 : ℝ) ^ (m + m) * BooleanFunction.zmodWalshTransform f w| =
      2 * (2 : ℝ) ^ (m - 1) := by
    rw [abs_mul, abs_of_pos (by positivity), hbent, hrpow]
  rw [show (m + m) / 2 - 1 = m - 1 by omega, hwnz w hw, abs_div, abs_neg, hmul,
    show |(2 : ℝ)| = 2 by norm_num]
  ring

/-- Spectral discriminant and non-principal SRG eigenvalues $\pm 2^{n/2 - 1}$ for the Cayley graph
parameters $(2^n, |\Omega_f|, |\Omega_f| - 2^{n-2}, |\Omega_f| - 2^{n-2})$ of a bent function with
$f(0) = 0$ and $n \ge 1$. -/
theorem bent_srgEig_eq {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hf0 : f 0 = 0) :
    let k := (boolSupport f).card
    let c := k - 2 ^ (n - 2)
    SimpleGraph.srgDiscriminant k c c = ((2 : ℝ) ^ (n / 2)) ^ 2 ∧
      SimpleGraph.srgEigPos k c c = (2 : ℝ) ^ (n / 2 - 1) ∧
      SimpleGraph.srgEigNeg k c c = -(2 : ℝ) ^ (n / 2 - 1) := by
  obtain ⟨m, rfl⟩ := hf.even
  have hm : 1 ≤ m := by omega
  have hle := (isSRGWith_boolCayleyGraph_of_isBent_of_one_le hn hf hf0).1
  dsimp only
  have hsub : ((boolSupport f).card : ℝ) - (((boolSupport f).card - 2 ^ (m + m - 2) : ℕ) : ℝ) =
      (2 : ℝ) ^ (m + m - 2) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hdisc : SimpleGraph.srgDiscriminant (boolSupport f).card
      ((boolSupport f).card - 2 ^ (m + m - 2)) ((boolSupport f).card - 2 ^ (m + m - 2)) =
      ((2 : ℝ) ^ ((m + m) / 2)) ^ 2 := by
    rw [SimpleGraph.srgDiscriminant_def, sub_self, zero_pow (by decide), zero_add, hsub,
      show (m + m) / 2 = m by omega, ← pow_mul,
      show (4 : ℝ) * (2 : ℝ) ^ (m + m - 2) = (2 : ℝ) ^ (m * 2) by
        rw [show m * 2 = 2 + (m + m - 2) by omega, pow_add]; norm_num]
  have hsqrt : Real.sqrt (((2 : ℝ) ^ ((m + m) / 2)) ^ 2) = 2 * (2 : ℝ) ^ ((m + m) / 2 - 1) := by
    rw [show (m + m) / 2 = m by omega, Real.sqrt_sq (by positivity)]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  refine ⟨hdisc, ?_, ?_⟩
  · rw [SimpleGraph.srgEigPos_def, hdisc, hsqrt]; ring
  · rw [SimpleGraph.srgEigNeg_def, hdisc, hsqrt]; ring

/-- Spectral recovery of the common-neighbor parameter $c = k + \theta_1 \theta_2 = k - 2^{n-2}$
and the fundamental SRG relation $k(k - c - 1) = c(2^n - k - 1)$ from the eigenvalues
$\theta_1 = 2^{n/2 - 1}$ and $\theta_2 = -2^{n/2 - 1}$ of a bent Boolean Cayley graph. -/
theorem bent_lambda_mu_from_spectrum {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hf0 : f 0 = 0) :
    let k := (boolSupport f).card
    let c := k - 2 ^ (n - 2)
    ((c : ℝ) = (k : ℝ) + SimpleGraph.srgEigPos k c c + SimpleGraph.srgEigNeg k c c +
        SimpleGraph.srgEigPos k c c * SimpleGraph.srgEigNeg k c c ∧
      (c : ℝ) = (k : ℝ) - (2 : ℝ) ^ (n - 2)) ∧
      (k : ℤ) * ((k : ℤ) - (c : ℤ) - 1) = (c : ℤ) * ((2 : ℤ) ^ n - (k : ℤ) - 1) := by
  obtain ⟨hdisc, hpos_eig, hneg_eig⟩ := bent_srgEig_eq hn hf hf0
  obtain ⟨hle, hSRG⟩ := isSRGWith_boolCayleyGraph_of_isBent_of_one_le hn hf hf0
  have hΔ : 0 ≤ SimpleGraph.srgDiscriminant (boolSupport f).card
      ((boolSupport f).card - 2 ^ (n - 2)) ((boolSupport f).card - 2 ^ (n - 2)) := by
    rw [hdisc]; positivity
  have hrec := (srg_lambda_mu_from_srgEig hΔ).1
  have hcast : (((boolSupport f).card - 2 ^ (n - 2) : ℕ) : ℝ) =
      ((boolSupport f).card : ℝ) - (2 : ℝ) ^ (n - 2) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  have hfund := srg_fundamental_eq (boolCayleyGraph f) hSRG
  rw [Nat.cast_pow, Nat.cast_ofNat] at hfund
  exact ⟨⟨hrec, hcast⟩, hfund⟩

private lemma bent_arith_guards {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    2 ^ (n / 2) + 2 ^ (n - 1) ≤ 2 ^ n ∧
      2 ∣ 2 ^ n + 2 ^ (n / 2) ∧
      2 ∣ 2 ^ n - 2 ^ (n / 2) ∧
      2 ∣ 2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1) ∧
      2 ∣ 2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  have hle1 : 2 ^ m ≤ 2 ^ (m + m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2n : 2 ^ (m + m) = 2 * 2 ^ (m + m - 1) := by
    conv_lhs => rw [show m + m = (m + m - 1) + 1 by omega, pow_succ']
  have hd_m : 2 ∣ 2 ^ m :=
    ⟨2 ^ (m - 1), by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']⟩
  have hd_n1 : 2 ∣ 2 ^ (m + m - 1) := ⟨2 ^ (m + m - 2), by
    conv_lhs => rw [show m + m - 1 = (m + m - 2) + 1 by omega, pow_succ']⟩
  have hd_n : 2 ∣ 2 ^ (m + m) := ⟨2 ^ (m + m - 1), h2n⟩
  refine ⟨by omega, dvd_add hd_n hd_m, Nat.dvd_sub hd_n hd_m,
    Nat.dvd_sub (dvd_add hd_n hd_m) hd_n1, Nat.dvd_sub (Nat.dvd_sub hd_n hd_m) hd_n1⟩

/-- Helper turning an explicit support cardinality `(2^n + 2^(n/2)) / 2` of a bent function with
$f(0) = 0$ into the positive-branch strongly regular Cayley graph parameters. -/
theorem isSRGWith_boolCayleyGraph_of_card_eq_add {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) (hf0 : f 0 = 0)
    (hk : (boolSupport f).card = (2 ^ n + 2 ^ (n / 2)) / 2) :
    (boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n + 2 ^ (n / 2)) / 2)
      ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
      ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2) := by
  obtain ⟨m, rfl⟩ := hf.even
  have hm : 1 ≤ m := by omega
  obtain ⟨_, hd_add, _, _, _⟩ := bent_arith_guards hn ⟨m, rfl⟩
  have h2n1 : 2 ^ (m + m - 1) = 2 * 2 ^ (m + m - 2) := by
    conv_lhs => rw [show m + m - 1 = (m + m - 2) + 1 by omega, pow_succ']
  have h2k : 2 * (boolSupport f).card = 2 ^ (m + m) + 2 ^ ((m + m) / 2) := by
    rw [hk]; exact Nat.mul_div_cancel' hd_add
  have hc : (boolSupport f).card - 2 ^ (m + m - 2) =
      (2 ^ (m + m) + 2 ^ ((m + m) / 2) - 2 ^ (m + m - 1)) / 2 := by omega
  have hG := (isSRGWith_boolCayleyGraph_of_isBent_of_one_le hn hf hf0).2
  rwa [hc, hk] at hG

/-- Helper turning an explicit support cardinality `(2^n - 2^(n/2)) / 2` of a bent function with
$f(0) = 0$ into the negative-branch strongly regular Cayley graph parameters. -/
theorem isSRGWith_boolCayleyGraph_of_card_eq_sub {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) (hf0 : f 0 = 0)
    (hk : (boolSupport f).card = (2 ^ n - 2 ^ (n / 2)) / 2) :
    (boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n - 2 ^ (n / 2)) / 2)
      ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
      ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2) := by
  obtain ⟨m, rfl⟩ := hf.even
  have hm : 1 ≤ m := by omega
  obtain ⟨hle_sum, _, hd_sub, _, _⟩ := bent_arith_guards hn ⟨m, rfl⟩
  have h2n1 : 2 ^ (m + m - 1) = 2 * 2 ^ (m + m - 2) := by
    conv_lhs => rw [show m + m - 1 = (m + m - 2) + 1 by omega, pow_succ']
  have h2k : 2 * (boolSupport f).card = 2 ^ (m + m) - 2 ^ ((m + m) / 2) := by
    rw [hk]; exact Nat.mul_div_cancel' hd_sub
  have hc : (boolSupport f).card - 2 ^ (m + m - 2) =
      (2 ^ (m + m) - 2 ^ ((m + m) / 2) - 2 ^ (m + m - 1)) / 2 := by omega
  have hG := (isSRGWith_boolCayleyGraph_of_isBent_of_one_le hn hf hf0).2
  rwa [hc, hk] at hG

/-- Parameter dichotomy for the Cayley graph of a bent Boolean function $f : \mathbb{Z}_2^n \to
\mathbb{Z}_2$ with $n \ge 1$ and $f(0) = 0$: all subtraction and halving operations are exact in
$\mathbb{N}$, and `boolCayleyGraph f` satisfies `SimpleGraph.IsSRGWith` for **exclusively** one of
the two parameter tuples $(2^n, (2^n \pm 2^{n/2})/2, (2^n \pm 2^{n/2} - 2^{n-1})/2,
(2^n \pm 2^{n/2} - 2^{n-1})/2)$. -/
theorem bent_boolCayleyGraph_srg_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) (hf0 : f 0 = 0) :
    2 ^ (n / 2) + 2 ^ (n - 1) ≤ 2 ^ n ∧
      2 ∣ 2 ^ n + 2 ^ (n / 2) ∧
      2 ∣ 2 ^ n - 2 ^ (n / 2) ∧
      2 ∣ 2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1) ∧
      2 ∣ 2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1) ∧
      Xor
        ((boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n + 2 ^ (n / 2)) / 2)
          ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
          ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2))
        ((boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n - 2 ^ (n / 2)) / 2)
          ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
          ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bent_arith_guards hn hf.even
  have hnot_both :
      ¬ (((boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n + 2 ^ (n / 2)) / 2)
            ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
            ((2 ^ n + 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)) ∧
          ((boolCayleyGraph f).IsSRGWith (2 ^ n) ((2 ^ n - 2 ^ (n / 2)) / 2)
            ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2)
            ((2 ^ n - 2 ^ (n / 2) - 2 ^ (n - 1)) / 2))) := fun ⟨hG₁, hG₂⟩ ↦ by
    have hdeg := (hG₁.regular 0).symm.trans (hG₂.regular 0)
    have hpos : 0 < 2 ^ (n / 2) := Nat.two_pow_pos (n / 2)
    have hle_pow : 2 ^ (n / 2) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 2)
    have heq : 2 ^ n + 2 ^ (n / 2) = 2 ^ n - 2 ^ (n / 2) := by
      calc 2 ^ n + 2 ^ (n / 2) = 2 * ((2 ^ n + 2 ^ (n / 2)) / 2) := (Nat.mul_div_cancel' h2).symm
        _ = 2 * ((2 ^ n - 2 ^ (n / 2)) / 2) := by rw [hdeg]
        _ = 2 ^ n - 2 ^ (n / 2) := Nat.mul_div_cancel' h3
    omega
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rcases bent_two_mul_card_boolSupport_eq hf with hadd | hsub
  · have hk : (boolSupport f).card = (2 ^ n + 2 ^ (n / 2)) / 2 := by omega
    have hG₁ := isSRGWith_boolCayleyGraph_of_card_eq_add hn hf hf0 hk
    exact Or.inl ⟨hG₁, fun hG₂ ↦ hnot_both ⟨hG₁, hG₂⟩⟩
  · have hk : (boolSupport f).card = (2 ^ n - 2 ^ (n / 2)) / 2 := by omega
    have hG₂ := isSRGWith_boolCayleyGraph_of_card_eq_sub hn hf hf0 hk
    exact Or.inr ⟨hG₂, fun hG₁ ↦ hnot_both ⟨hG₁, hG₂⟩⟩

end ParameterDichotomy

section QuadricFamilies

/-- Standard hyperbolic quadratic form $Q^+(x) = \sum_{i=0}^{m-1} x_{2i} x_{2i+1}$ on
$\mathbb{Z}_2^{2m}$. -/
def hyperbolicQuadric (m : ℕ) (x : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

lemma hyperbolicQuadric_def (m : ℕ) :
    hyperbolicQuadric m =
      fun x ↦ ∑ i : Fin m, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by rfl

@[simp, grind =]
lemma hyperbolicQuadric_apply (m : ℕ) (x : Fin (2 * m) → ZMod 2) :
    hyperbolicQuadric m x =
      ∑ i : Fin m, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by rfl

/-- `hyperbolicQuadric m` vanishes at the origin. -/
theorem hyperbolicQuadric_zero (m : ℕ) : hyperbolicQuadric m 0 = 0 := by simp

/-- Standard elliptic quadratic form $Q^-(x) = x_0^2 + x_0 x_1 + x_1^2 + \sum_{i=1}^{m-1} x_{2i}
x_{2i+1} = Q^+(x) + x_0 + x_1$ on $\mathbb{Z}_2^{2m}$ for $m \ge 1$ (and $0$ when $m = 0$). -/
def ellipticQuadric (m : ℕ) (x : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  if h : 1 ≤ m then hyperbolicQuadric m x + x ⟨0, by omega⟩ + x ⟨1, by omega⟩ else 0

lemma ellipticQuadric_def (m : ℕ) :
    ellipticQuadric m = fun x ↦
      if h : 1 ≤ m then hyperbolicQuadric m x + x ⟨0, by omega⟩ + x ⟨1, by omega⟩ else 0 := by rfl

/-- Evaluation of `ellipticQuadric m` for $m \ge 1$. -/
@[simp]
theorem ellipticQuadric_apply_of_one_le {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    ellipticQuadric m x = hyperbolicQuadric m x + x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
  simp [ellipticQuadric, hm]

/-- `ellipticQuadric m` vanishes at the origin. -/
@[simp]
theorem ellipticQuadric_zero (m : ℕ) : ellipticQuadric m 0 = 0 := by simp [ellipticQuadric]

private def splitLastTwoEquiv (m : ℕ) :
    ((Fin (2 * m) → ZMod 2) × ZMod 2 × ZMod 2) ≃ (Fin (2 * (m + 1)) → ZMod 2) where
  toFun p k :=
    if hk : k.val < 2 * m then p.1 ⟨k.val, hk⟩
    else if k.val = 2 * m then p.2.1 else p.2.2
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, x ⟨2 * m, by omega⟩, x ⟨2 * m + 1, by omega⟩)
  left_inv := fun ⟨u, y₀, y₁⟩ ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp [i.isLt]
    · simp
    · have h1 : ¬ 2 * m + 1 < 2 * m := by omega
      simp [h1]
  right_inv x := by
    ext k; dsimp only
    split_ifs with hk heq
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega

private lemma sum_fin_two_mul_succ {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : Fin (2 * (m + 1)) → M) :
    ∑ k : Fin (2 * (m + 1)), g k =
      (∑ i : Fin (2 * m), g ⟨i.val, by omega⟩) + g ⟨2 * m, by omega⟩ +
        g ⟨2 * m + 1, by omega⟩ := by
  let e : Fin (2 * m + 1 + 1) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
  rw [← e.sum_comp g, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [e, finCongr_apply]
  rfl

private lemma hyperbolicQuadric_split (m : ℕ) (u : Fin (2 * m) → ZMod 2) (y₀ y₁ : ZMod 2) :
    hyperbolicQuadric (m + 1) (splitLastTwoEquiv m (u, y₀, y₁)) =
      hyperbolicQuadric m u + y₀ * y₁ := by
  rw [hyperbolicQuadric_apply, Fin.sum_univ_castSucc, hyperbolicQuadric_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : 2 * i.val < 2 * m := by omega
    have h1 : 2 * i.val + 1 < 2 * m := by omega
    simp [splitLastTwoEquiv, Fin.val_castSucc, h0, h1]
  · have h1 : ¬ 2 * m + 1 < 2 * m := by omega
    simp [splitLastTwoEquiv, Fin.val_last, h1]

private lemma dotProduct_splitLastTwo (m : ℕ) (u : Fin (2 * m) → ZMod 2) (y₀ y₁ : ZMod 2)
    (w : Fin (2 * (m + 1)) → ZMod 2) :
    dotProduct (splitLastTwoEquiv m (u, y₀, y₁)) w =
      dotProduct u (fun i ↦ w ⟨i.val, by omega⟩) +
        (y₀ * w ⟨2 * m, by omega⟩ + y₁ * w ⟨2 * m + 1, by omega⟩) := by
  simp only [dotProduct]
  rw [sum_fin_two_mul_succ, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [splitLastTwoEquiv, i.isLt]
  · have h1 : ¬ 2 * m + 1 < 2 * m := by omega
    simp [splitLastTwoEquiv, h1]

private lemma sum_zmod2Sign_binary_quadric (a b : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, BooleanFunction.zmod2Sign (p.1 * p.2 + (p.1 * a + p.2 * b))) =
      2 * BooleanFunction.zmod2Sign (a * b) := by
  rw [Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  simp_rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_zero_or_one_bp a with rfl | rfl <;>
    rcases zmod2_zero_or_one_bp b with rfl | rfl <;> simp [h11] <;> norm_num

private lemma sum_zmod2Sign_hyperbolicQuadric :
    ∀ (m : ℕ) (w : Fin (2 * m) → ZMod 2),
      (∑ x : Fin (2 * m) → ZMod 2,
          BooleanFunction.zmod2Sign (hyperbolicQuadric m x + dotProduct x w)) =
        (2 : ℝ) ^ m * BooleanFunction.zmod2Sign (hyperbolicQuadric m w)
  | 0, w => by
    have huniv : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} :=
      Finset.card_eq_one.mp (by simp) |>.choose_spec.trans (by
        congr 1; exact Subsingleton.elim _ _)
    rw [huniv, Finset.sum_singleton]
    simp
  | m + 1, w => by
    rw [← (splitLastTwoEquiv m).sum_comp]
    have hterm : ∀ p : (Fin (2 * m) → ZMod 2) × ZMod 2 × ZMod 2,
        BooleanFunction.zmod2Sign
            (hyperbolicQuadric (m + 1) (splitLastTwoEquiv m p) +
              dotProduct (splitLastTwoEquiv m p) w) =
          BooleanFunction.zmod2Sign
              (hyperbolicQuadric m p.1 + dotProduct p.1 (fun i ↦ w ⟨i.val, by omega⟩)) *
            BooleanFunction.zmod2Sign
              (p.2.1 * p.2.2 +
                (p.2.1 * w ⟨2 * m, by omega⟩ + p.2.2 * w ⟨2 * m + 1, by omega⟩)) := by
      rintro ⟨u, y₀, y₁⟩
      rw [hyperbolicQuadric_split, dotProduct_splitLastTwo, ← BooleanFunction.zmod2Sign_add]
      congr 1; ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum,
      sum_zmod2Sign_hyperbolicQuadric m (fun i ↦ w ⟨i.val, by omega⟩),
      sum_zmod2Sign_binary_quadric]
    have hw_split : hyperbolicQuadric (m + 1) w =
        hyperbolicQuadric m (fun i ↦ w ⟨i.val, by omega⟩) +
          w ⟨2 * m, by omega⟩ * w ⟨2 * m + 1, by omega⟩ := by
      conv_lhs => rw [← (splitLastTwoEquiv m).right_inv w]
      exact hyperbolicQuadric_split m _ _ _
    rw [hw_split, BooleanFunction.zmod2Sign_add, pow_succ]
    ring

/-- Exact self-dual Walsh spectrum of the hyperbolic quadric:
$\widehat{Q^+}(w) = 2^{-m} (-1)^{Q^+(w)}$ for every $w \in \mathbb{Z}_2^{2m}$. -/
theorem zmodWalshTransform_hyperbolicQuadric (m : ℕ) (w : Fin (2 * m) → ZMod 2) :
    BooleanFunction.zmodWalshTransform (hyperbolicQuadric m) w =
      ((2 : ℝ) ^ m)⁻¹ * BooleanFunction.zmod2Sign (hyperbolicQuadric m w) := by
  rw [zmodWalshTransform_fin_sum, sum_zmod2Sign_hyperbolicQuadric,
    show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul], mul_inv]
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpos]

private lemma abs_zmod2Sign (z : ZMod 2) : |BooleanFunction.zmod2Sign z| = 1 := by
  rcases zmod2_zero_or_one_bp z with rfl | rfl <;> simp

/-- The hyperbolic quadric $Q^+ : \mathbb{Z}_2^{2m} \to \mathbb{Z}_2$ is bent for every $m$. -/
theorem isBent_hyperbolicQuadric (m : ℕ) : IsBent (hyperbolicQuadric m) := by
  rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff, Fintype.card_fin]
  intro w
  rw [zmodWalshTransform_hyperbolicQuadric, abs_mul, abs_zmod2Sign, mul_one,
    abs_of_pos (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

/-- Support cardinality of the hyperbolic quadric:
$|\Omega_{Q^+}| = (2^{2m} - 2^m) / 2$ for every $m$. -/
theorem card_boolSupport_hyperbolicQuadric (m : ℕ) :
    (boolSupport (hyperbolicQuadric m)).card = (2 ^ (2 * m) - 2 ^ m) / 2 := by
  have hw0 := two_pow_mul_zmodWalshTransform_zero (hyperbolicQuadric m)
  rw [zmodWalshTransform_hyperbolicQuadric, hyperbolicQuadric_zero,
    BooleanFunction.zmod2Sign_zero, mul_one,
    show (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ m by
      rw [show 2 * m = m + m by omega, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity),
        mul_one]] at hw0
  have hle : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2card : 2 * (boolSupport (hyperbolicQuadric m)).card = 2 ^ (2 * m) - 2 ^ m := by
    have hcast : (((2 ^ (2 * m) - 2 ^ m : ℕ)) : ℝ) = (2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ m := by
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast (by linarith : 2 * ((boolSupport (hyperbolicQuadric m)).card : ℝ) =
      (2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ m).trans hcast.symm
  omega

/-- For $m \ge 1$, `boolCayleyGraph (hyperbolicQuadric m)` realizes the negative-branch strongly
regular graph parameters
$\mathrm{srg}(2^{2m}, (2^{2m} - 2^m)/2, (2^{2m} - 2^m - 2^{2m-1})/2,
(2^{2m} - 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_boolCayleyGraph_hyperbolicQuadric {m : ℕ} (hm : 1 ≤ m) :
    (boolCayleyGraph (hyperbolicQuadric m)).IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) - 2 ^ m) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2) := by
  have h := isSRGWith_boolCayleyGraph_of_card_eq_sub (by omega : 1 ≤ 2 * m)
    (isBent_hyperbolicQuadric m) (hyperbolicQuadric_zero m)
    (by simpa [Nat.mul_div_right m (by decide : 0 < 2)] using card_boolSupport_hyperbolicQuadric m)
  simpa [Nat.mul_div_right m (by decide : 0 < 2)] using h

private lemma ellipticQuadric_eq_shift_hyperbolicQuadric {m : ℕ} (hm : 1 ≤ m)
    (x : Fin (2 * m) → ZMod 2) :
    ellipticQuadric m x =
      hyperbolicQuadric m
        (x + (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)) + 1 := by
  let a : Fin (2 * m) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  have h10 : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by simpa using congrArg Fin.val h
  have hshift : hyperbolicQuadric m (x + a) =
      hyperbolicQuadric m x + (x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + 1) := by
    rw [hyperbolicQuadric_apply, hyperbolicQuadric_apply]
    have hterm : ∀ i : Fin m,
        (x + a) ⟨2 * i.val, by omega⟩ * (x + a) ⟨2 * i.val + 1, by omega⟩ =
          x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ +
            if i = ⟨0, hm⟩ then x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + 1 else 0 := fun i ↦ by
      by_cases hi : i = ⟨0, hm⟩
      · subst hi
        have ha0 : a ⟨0, by omega⟩ = 1 := by simp [a, h10.symm]
        have ha1 : a ⟨1, by omega⟩ = 1 := by simp [a, h10]
        simp only [↓reduceIte, Nat.mul_zero, zero_add, Pi.add_apply, ha0, ha1]
        ring
      · have hival : 1 ≤ i.val := by
          rcases Nat.eq_zero_or_pos i.val with h0 | hp
          · exact absurd (Fin.ext h0) hi
          · exact hp
        have hne00 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hne01 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hne10 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hne11 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [hi, a, hne00, hne01, hne10, hne11]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  change ellipticQuadric m x = hyperbolicQuadric m (x + a) + 1
  rw [hshift, ellipticQuadric_apply_of_one_le hm]
  calc hyperbolicQuadric m x + x ⟨0, by omega⟩ + x ⟨1, by omega⟩
      = hyperbolicQuadric m x + x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + (1 + 1) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
    _ = hyperbolicQuadric m x + (x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + 1) + 1 := by ring

/-- Exact Walsh spectrum of the elliptic quadric for $m \ge 1$:
$\widehat{Q^-}(w) = -2^{-m} (-1)^{Q^-(w)}$ for every $w \in \mathbb{Z}_2^{2m}$. -/
theorem zmodWalshTransform_ellipticQuadric {m : ℕ} (hm : 1 ≤ m) (w : Fin (2 * m) → ZMod 2) :
    BooleanFunction.zmodWalshTransform (ellipticQuadric m) w =
      -((2 : ℝ) ^ m)⁻¹ * BooleanFunction.zmod2Sign (ellipticQuadric m w) := by
  let a : Fin (2 * m) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  have hself : ∀ v : Fin (2 * m) → ZMod 2, v + v = 0 :=
    fun v ↦ funext fun i ↦ CharTwo.add_self_eq_zero (v i)
  have haw : dotProduct a w = w ⟨0, by omega⟩ + w ⟨1, by omega⟩ := by
    simp [a, add_dotProduct]
  rw [zmodWalshTransform_fin_sum]
  have hsum : (∑ x : Fin (2 * m) → ZMod 2,
      BooleanFunction.zmod2Sign (ellipticQuadric m x + dotProduct x w)) =
      -BooleanFunction.zmod2Sign (dotProduct a w) *
        ∑ y : Fin (2 * m) → ZMod 2,
          BooleanFunction.zmod2Sign (hyperbolicQuadric m y + dotProduct y w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ ↦ x + a) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun y _ ↦ ⟨y + a, Finset.mem_univ _, by rw [add_assoc, hself, add_zero]⟩) fun x _ ↦ ?_
    have hx_eq : x = (x + a) + a := by rw [add_assoc, hself, add_zero]
    rw [ellipticQuadric_eq_shift_hyperbolicQuadric hm x]
    conv_lhs => rw [show dotProduct x w = dotProduct (x + a) w + dotProduct a w by
      conv_lhs => rw [hx_eq, add_dotProduct]]
    change BooleanFunction.zmod2Sign
        (hyperbolicQuadric m (x + a) + 1 + (dotProduct (x + a) w + dotProduct a w)) = _
    rw [show hyperbolicQuadric m (x + a) + 1 + (dotProduct (x + a) w + dotProduct a w) =
      1 + dotProduct a w + (hyperbolicQuadric m (x + a) + dotProduct (x + a) w) by ring,
      BooleanFunction.zmod2Sign_add, BooleanFunction.zmod2Sign_add,
      BooleanFunction.zmod2Sign_one]
    ring
  rw [hsum, sum_zmod2Sign_hyperbolicQuadric]
  have hell_w : ellipticQuadric m w = dotProduct a w + hyperbolicQuadric m w := by
    rw [ellipticQuadric_apply_of_one_le hm, haw]; ring
  rw [hell_w, BooleanFunction.zmod2Sign_add,
    show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul], mul_inv]
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpos]

/-- The elliptic quadric $Q^- : \mathbb{Z}_2^{2m} \to \mathbb{Z}_2$ is bent for every $m \ge 1$. -/
theorem isBent_ellipticQuadric {m : ℕ} (hm : 1 ≤ m) : IsBent (ellipticQuadric m) := by
  rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff, Fintype.card_fin]
  intro w
  rw [zmodWalshTransform_ellipticQuadric hm, abs_mul, abs_neg, abs_zmod2Sign, mul_one,
    abs_of_pos (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

/-- Support cardinality of the elliptic quadric for $m \ge 1$:
$|\Omega_{Q^-}| = (2^{2m} + 2^m) / 2$. -/
theorem card_boolSupport_ellipticQuadric {m : ℕ} (hm : 1 ≤ m) :
    (boolSupport (ellipticQuadric m)).card = (2 ^ (2 * m) + 2 ^ m) / 2 := by
  have hw0 := two_pow_mul_zmodWalshTransform_zero (ellipticQuadric m)
  rw [zmodWalshTransform_ellipticQuadric hm, ellipticQuadric_zero,
    BooleanFunction.zmod2Sign_zero, mul_one, mul_neg,
    show (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ m by
      rw [show 2 * m = m + m by omega, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity),
        mul_one]] at hw0
  have h2card : 2 * (boolSupport (ellipticQuadric m)).card = 2 ^ (2 * m) + 2 ^ m := by
    exact_mod_cast (by linarith : 2 * ((boolSupport (ellipticQuadric m)).card : ℝ) =
      (2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ m)
  omega

/-- For $m \ge 1$, `boolCayleyGraph (ellipticQuadric m)` realizes the positive-branch strongly
regular graph parameters
$\mathrm{srg}(2^{2m}, (2^{2m} + 2^m)/2, (2^{2m} + 2^m - 2^{2m-1})/2,
(2^{2m} + 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_boolCayleyGraph_ellipticQuadric {m : ℕ} (hm : 1 ≤ m) :
    (boolCayleyGraph (ellipticQuadric m)).IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) + 2 ^ m) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2) := by
  have h := isSRGWith_boolCayleyGraph_of_card_eq_add (by omega : 1 ≤ 2 * m)
    (isBent_ellipticQuadric hm) (ellipticQuadric_zero m)
    (by simpa [Nat.mul_div_right m (by decide : 0 < 2)] using
      card_boolSupport_ellipticQuadric hm)
  simpa [Nat.mul_div_right m (by decide : 0 < 2)] using h

/-- Upper-triangular Gram matrix realizing the hyperbolic quadratic form $Q^+$ on
$\mathbb{Z}_2^{2m}$, with $1$ in entries $(2k, 2k + 1)$ for $0 \le k < m$ and $0$ elsewhere. -/
def hyperbolicQuadricMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) :=
  Matrix.of fun i j ↦ if ∃ k : Fin m, i.val = 2 * k.val ∧ j.val = 2 * k.val + 1 then 1 else 0

/-- Definitional unfolding of `hyperbolicQuadricMatrix`. -/
lemma hyperbolicQuadricMatrix_def (m : ℕ) :
    hyperbolicQuadricMatrix m =
      Matrix.of fun i j ↦
        if ∃ k : Fin m, i.val = 2 * k.val ∧ j.val = 2 * k.val + 1 then 1 else 0 := by rfl

/-- Entry evaluation of `hyperbolicQuadricMatrix`. -/
@[simp]
lemma hyperbolicQuadricMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    hyperbolicQuadricMatrix m i j =
      if ∃ k : Fin m, i.val = 2 * k.val ∧ j.val = 2 * k.val + 1 then 1 else 0 := by rfl

/-- Canonical Mathlib `QuadraticForm` realization of the hyperbolic quadric $Q^+$ on
$\mathbb{Z}_2^{2m}$. -/
def hyperbolicQuadraticForm (m : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  (hyperbolicQuadricMatrix m).toQuadraticForm'

/-- Definitional unfolding of `hyperbolicQuadraticForm`. -/
lemma hyperbolicQuadraticForm_def (m : ℕ) :
    hyperbolicQuadraticForm m = (hyperbolicQuadricMatrix m).toQuadraticForm' := by rfl

private lemma toQuadraticForm'_apply_zmod2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    M.toQuadraticForm' x = dotProduct x (M.mulVec x) := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- Evaluating the canonical Mathlib `QuadraticForm` `hyperbolicQuadraticForm m` recovers
`hyperbolicQuadric m`. -/
@[simp]
theorem hyperbolicQuadraticForm_apply (m : ℕ) (x : Fin (2 * m) → ZMod 2) :
    hyperbolicQuadraticForm m x = hyperbolicQuadric m x := by
  rw [hyperbolicQuadraticForm, toQuadraticForm'_apply_zmod2, hyperbolicQuadric_apply]
  simp only [dotProduct, Matrix.mulVec]
  have hrow_even : ∀ k : Fin m,
      ∑ j : Fin (2 * m), hyperbolicQuadricMatrix m ⟨2 * k.val, by omega⟩ j * x j =
        x ⟨2 * k.val + 1, by omega⟩ := fun k ↦ by
    rw [Finset.sum_eq_single ⟨2 * k.val + 1, by omega⟩]
    · rw [hyperbolicQuadricMatrix_apply]
      split_ifs with hno
      · exact one_mul _
      · exact absurd ⟨k, rfl, rfl⟩ hno
    · intro j _ hj
      simp only [hyperbolicQuadricMatrix_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      rintro ⟨k', hk1, hk2⟩
      exact absurd (Fin.ext (by dsimp; omega) : j = ⟨2 * k.val + 1, by omega⟩) hj
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hrow_odd : ∀ i : Fin (2 * m), i.val % 2 ≠ 0 →
      ∑ j : Fin (2 * m), hyperbolicQuadricMatrix m i j * x j = 0 := fun i hi ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnex : ¬ ∃ k' : Fin m, i.val = 2 * k'.val ∧ j.val = 2 * k'.val + 1 := by
      rintro ⟨k', hk1, _⟩
      omega
    simp [hyperbolicQuadricMatrix_apply, hnex]
  let evens : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ i.val % 2 = 0
  have hsub : (∑ i : Fin (2 * m),
      x i * ∑ j : Fin (2 * m), hyperbolicQuadricMatrix m i j * x j) =
      ∑ i ∈ evens, x i * ∑ j : Fin (2 * m), hyperbolicQuadricMatrix m i j * x j := by
    refine (Finset.sum_subset (Finset.subset_univ evens) fun i _ hi ↦ ?_).symm
    have hmod : i.val % 2 ≠ 0 := by simpa [evens] using hi
    rw [hrow_odd i hmod, mul_zero]
  rw [hsub]
  refine (Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨2 * k.val, by omega⟩ : Fin (2 * m)))
    (fun k _ ↦ by simp [evens])
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi ↦ ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, by
      have hmod : i.val % 2 = 0 := by simpa [evens] using hi
      ext; dsimp; omega⟩)
    (fun k _ ↦ by rw [hrow_even k])).symm

/-- Upper-triangular Gram matrix realizing the elliptic quadratic form $Q^-$ on $\mathbb{Z}_2^{2m}$
by adding diagonal entries at $(0, 0)$ and $(1, 1)$ when $m \ge 1$. -/
def ellipticQuadricMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) :=
  hyperbolicQuadricMatrix m +
    if h : 1 ≤ m then
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 + Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
    else 0

/-- Definitional unfolding of `ellipticQuadricMatrix`. -/
lemma ellipticQuadricMatrix_def (m : ℕ) :
    ellipticQuadricMatrix m =
      hyperbolicQuadricMatrix m +
        if h : 1 ≤ m then
          Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
            Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
        else 0 := by rfl

/-- Canonical Mathlib `QuadraticForm` realization of the elliptic quadric $Q^-$ on
$\mathbb{Z}_2^{2m}$. -/
def ellipticQuadraticForm (m : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  (ellipticQuadricMatrix m).toQuadraticForm'

/-- Definitional unfolding of `ellipticQuadraticForm`. -/
lemma ellipticQuadraticForm_def (m : ℕ) :
    ellipticQuadraticForm m = (ellipticQuadricMatrix m).toQuadraticForm' := by rfl

private lemma dotProduct_single_mulVec_zmod2 {n : ℕ} (a : Fin n) (x : Fin n → ZMod 2) :
    dotProduct x ((Matrix.single a a (1 : ZMod 2)).mulVec x) = x a := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul]
      rcases zmod2_zero_or_one_bp (x a) with hxa | hxa <;> simp [hxa]
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    have hzero : (∑ j : Fin n, Matrix.single a a (1 : ZMod 2) i j * x j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi.symm]
    rw [hzero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Evaluating the canonical Mathlib `QuadraticForm` `ellipticQuadraticForm m` recovers
`ellipticQuadric m`. -/
@[simp]
theorem ellipticQuadraticForm_apply (m : ℕ) (x : Fin (2 * m) → ZMod 2) :
    ellipticQuadraticForm m x = ellipticQuadric m x := by
  by_cases hm : 1 ≤ m
  · rw [ellipticQuadraticForm, toQuadraticForm'_apply_zmod2, ellipticQuadricMatrix]
    simp only [hm, ↓reduceDIte]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      ← toQuadraticForm'_apply_zmod2, ← hyperbolicQuadraticForm_def,
      hyperbolicQuadraticForm_apply, dotProduct_single_mulVec_zmod2,
      dotProduct_single_mulVec_zmod2, ellipticQuadric_apply_of_one_le hm]
    ring
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [ellipticQuadraticForm, ellipticQuadricMatrix, hm, ↓reduceDIte, add_zero,
      ← hyperbolicQuadraticForm_def, hyperbolicQuadraticForm_apply, ellipticQuadric_def]
    simp [hyperbolicQuadric_apply]

end QuadricFamilies

section AffinePolarGraphs

/-- Affine polar graph on $\mathbb{Z}_2^n$ defined by a function $Q : \mathbb{Z}_2^n \to
\mathbb{Z}_2$: distinct points $u \neq v$ are adjacent if and only if $Q(u - v) = 0$. -/
def affinePolarGraph {n : ℕ} (Q : (Fin n → ZMod 2) → ZMod 2) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.fromRel fun u v ↦ u ≠ v ∧ Q (u - v) = 0

lemma affinePolarGraph_def {n : ℕ} (Q : (Fin n → ZMod 2) → ZMod 2) :
    affinePolarGraph Q = SimpleGraph.fromRel fun u v ↦ u ≠ v ∧ Q (u - v) = 0 := by rfl

private lemma sub_eq_add_zmod2_vec {n : ℕ} (u v : Fin n → ZMod 2) : u - v = u + v :=
  funext fun i ↦ by simp [sub_eq_add_neg, CharTwo.neg_eq]

/-- Adjacency characterization for `affinePolarGraph Q`. -/
@[simp]
theorem affinePolarGraph_adj {n : ℕ} (Q : (Fin n → ZMod 2) → ZMod 2) (u v : Fin n → ZMod 2) :
    (affinePolarGraph Q).Adj u v ↔ u ≠ v ∧ Q (u - v) = 0 := by
  rw [affinePolarGraph_def, SimpleGraph.fromRel_adj]
  have hsymm : v - u = u - v := by rw [sub_eq_add_zmod2_vec, sub_eq_add_zmod2_vec, add_comm]
  rw [hsymm]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.elim And.right And.right⟩,
    fun ⟨hne, hQ⟩ ↦ ⟨hne, Or.inl ⟨hne, hQ⟩⟩⟩

/-- Adjacency in `affinePolarGraph Q` is decidable. -/
instance instDecidableRelAffinePolarGraphAdj {n : ℕ} (Q : (Fin n → ZMod 2) → ZMod 2) :
    DecidableRel (affinePolarGraph Q).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ Q (u - v) = 0) (affinePolarGraph_adj Q u v).symm

/-- Over $\mathbb{Z}_2^n$, the graph complement of `affinePolarGraph Q` coincides with
`boolCayleyGraph Q`. -/
@[simp]
theorem compl_affinePolarGraph_eq_boolCayleyGraph {n : ℕ} (Q : (Fin n → ZMod 2) → ZMod 2) :
    (affinePolarGraph Q)ᶜ = boolCayleyGraph Q := by
  ext u v
  rw [SimpleGraph.compl_adj, affinePolarGraph_adj, boolCayleyGraph_adj, sub_eq_add_zmod2_vec]
  constructor
  · rintro ⟨hne, hn⟩
    refine ⟨hne, ?_⟩
    have hne0 : Q (u + v) ≠ 0 := fun h0 ↦ hn ⟨hne, h0⟩
    rcases zmod2_zero_or_one_bp (Q (u + v)) with h0 | h1
    · exact absurd h0 hne0
    · exact h1
  · rintro ⟨hne, h1⟩
    exact ⟨hne, fun ⟨_, h0⟩ ↦ zero_ne_one (h0.symm.trans h1)⟩

private lemma isSRGWith_congr_simpleGraph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) {v k ℓ μ : ℕ}
    (hG : G₁.IsSRGWith v k ℓ μ) : G₂.IsSRGWith v k ℓ μ := by
  subst h; convert hG

/-- For $m \ge 1$, the complement $(VO^-(2m, 2))^c$ of the elliptic affine polar graph is a
strongly regular graph with parameters
$\mathrm{srg}(2^{2m}, (2^{2m} + 2^m)/2, (2^{2m} + 2^m - 2^{2m-1})/2,
(2^{2m} + 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_compl_affinePolarGraph_ellipticQuadric {m : ℕ} (hm : 1 ≤ m) :
    (affinePolarGraph (ellipticQuadric m))ᶜ.IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) + 2 ^ m) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2) :=
  isSRGWith_congr_simpleGraph (compl_affinePolarGraph_eq_boolCayleyGraph (ellipticQuadric m)).symm
    (isSRGWith_boolCayleyGraph_ellipticQuadric hm)

/-- For $m \ge 1$, the complement $(VO^+(2m, 2))^c$ of the hyperbolic affine polar graph is a
strongly regular graph with parameters
$\mathrm{srg}(2^{2m}, (2^{2m} - 2^m)/2, (2^{2m} - 2^m - 2^{2m-1})/2,
(2^{2m} - 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_compl_affinePolarGraph_hyperbolicQuadric {m : ℕ} (hm : 1 ≤ m) :
    (affinePolarGraph (hyperbolicQuadric m))ᶜ.IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) - 2 ^ m) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2) :=
  isSRGWith_congr_simpleGraph
    (compl_affinePolarGraph_eq_boolCayleyGraph (hyperbolicQuadric m)).symm
    (isSRGWith_boolCayleyGraph_hyperbolicQuadric hm)

/-- Affine polar graph on $\mathbb{Z}_2^n$ induced by a Mathlib `QuadraticForm`: distinct points
$u \neq v$ are adjacent if and only if $Q(u - v) = 0$. -/
def affinePolarQuadraticGraph {n : ℕ} (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) :
    SimpleGraph (Fin n → ZMod 2) :=
  affinePolarGraph (fun x ↦ Q x)

/-- Definitional unfolding of `affinePolarQuadraticGraph`. -/
lemma affinePolarQuadraticGraph_def {n : ℕ} (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) :
    affinePolarQuadraticGraph Q = affinePolarGraph (fun x ↦ Q x) := by rfl

/-- Adjacency in `affinePolarQuadraticGraph Q` is decidable. -/
instance instDecidableRelAffinePolarQuadraticGraphAdj {n : ℕ}
    (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) :
    DecidableRel (affinePolarQuadraticGraph Q).Adj :=
  inferInstanceAs (DecidableRel (affinePolarGraph (fun x ↦ Q x)).Adj)

/-- Adjacency characterization for `affinePolarQuadraticGraph Q`. -/
@[simp]
theorem affinePolarQuadraticGraph_adj {n : ℕ}
    (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) (u v : Fin n → ZMod 2) :
    (affinePolarQuadraticGraph Q).Adj u v ↔ u ≠ v ∧ Q (u - v) = 0 :=
  affinePolarGraph_adj (fun x ↦ Q x) u v

/-- The affine polar graph of `hyperbolicQuadraticForm m` coincides with
`affinePolarGraph (hyperbolicQuadric m)`. -/
@[simp]
theorem affinePolarQuadraticGraph_hyperbolic_eq (m : ℕ) :
    affinePolarQuadraticGraph (hyperbolicQuadraticForm m) =
      affinePolarGraph (hyperbolicQuadric m) := by
  rw [affinePolarQuadraticGraph_def]
  congr 1
  ext x
  exact hyperbolicQuadraticForm_apply m x

/-- The affine polar graph of `ellipticQuadraticForm m` coincides with
`affinePolarGraph (ellipticQuadric m)`. -/
@[simp]
theorem affinePolarQuadraticGraph_elliptic_eq (m : ℕ) :
    affinePolarQuadraticGraph (ellipticQuadraticForm m) =
      affinePolarGraph (ellipticQuadric m) := by
  rw [affinePolarQuadraticGraph_def]
  congr 1
  ext x
  exact ellipticQuadraticForm_apply m x

/-- For $m \ge 1$, the complement $(VO^-(2m, 2))^c$ of the affine polar graph of
`ellipticQuadraticForm m` is strongly regular with parameters
$\mathrm{srg}(2^{2m}, (2^{2m} + 2^m)/2, (2^{2m} + 2^m - 2^{2m-1})/2,
(2^{2m} + 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_compl_affinePolarQuadraticGraph_elliptic {m : ℕ} (hm : 1 ≤ m) :
    (affinePolarQuadraticGraph (ellipticQuadraticForm m))ᶜ.IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) + 2 ^ m) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - 1)) / 2) :=
  isSRGWith_congr_simpleGraph
    (congrArg (fun G : SimpleGraph (Fin (2 * m) → ZMod 2) ↦ Gᶜ)
      (affinePolarQuadraticGraph_elliptic_eq m)).symm
    (isSRGWith_compl_affinePolarGraph_ellipticQuadric hm)

/-- For $m \ge 1$, the complement $(VO^+(2m, 2))^c$ of the affine polar graph of
`hyperbolicQuadraticForm m` is strongly regular with parameters
$\mathrm{srg}(2^{2m}, (2^{2m} - 2^m)/2, (2^{2m} - 2^m - 2^{2m-1})/2,
(2^{2m} - 2^m - 2^{2m-1})/2)$. -/
theorem isSRGWith_compl_affinePolarQuadraticGraph_hyperbolic {m : ℕ} (hm : 1 ≤ m) :
    (affinePolarQuadraticGraph (hyperbolicQuadraticForm m))ᶜ.IsSRGWith (2 ^ (2 * m))
      ((2 ^ (2 * m) - 2 ^ m) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2)
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - 1)) / 2) :=
  isSRGWith_congr_simpleGraph
    (congrArg (fun G : SimpleGraph (Fin (2 * m) → ZMod 2) ↦ Gᶜ)
      (affinePolarQuadraticGraph_hyperbolic_eq m)).symm
    (isSRGWith_compl_affinePolarGraph_hyperbolicQuadric hm)

end AffinePolarGraphs

section LowDimensionalExamples

/-- At $n = 2$ ($m = 1$), the elliptic quadric $Q^-(x_0, x_1) = x_0 x_1 + x_0 + x_1$ vanishes only
at $0$, so its Boolean Cayley graph is the complete graph $K_4$ (`⊤`). -/
theorem boolCayleyGraph_ellipticQuadric_one_eq_top :
    boolCayleyGraph (ellipticQuadric 1) = ⊤ := by
  ext u v
  rw [boolCayleyGraph_adj, SimpleGraph.top_adj]
  refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
  revert u v huv
  decide

/-- At $n = 2$ ($m = 1$), the elliptic quadric Cayley graph $K_4$ satisfies the repaired complete
graph parameters $\mathrm{srg}(4, 3, 2, 2)$. -/
theorem example_n2_elliptic_srg :
    (boolCayleyGraph (ellipticQuadric 1)).IsSRGWith 4 3 2 2 := by
  simpa using isSRGWith_boolCayleyGraph_ellipticQuadric (m := 1) (by decide)

/-- At $n = 2$ ($m = 1$), the hyperbolic quadric Cayley graph satisfies $\mathrm{srg}(4, 1, 0, 0)$
(two disconnected edges). -/
theorem example_n2_hyperbolic_srg :
    (boolCayleyGraph (hyperbolicQuadric 1)).IsSRGWith 4 1 0 0 := by
  simpa using isSRGWith_boolCayleyGraph_hyperbolicQuadric (m := 1) (by decide)

/-- At $n = 4$ ($m = 2$), the elliptic quadric Cayley graph satisfies
$\mathrm{srg}(16, 10, 6, 6)$. -/
theorem example_n4_elliptic_srg :
    (boolCayleyGraph (ellipticQuadric 2)).IsSRGWith 16 10 6 6 := by
  simpa using isSRGWith_boolCayleyGraph_ellipticQuadric (m := 2) (by decide)

/-- At $n = 4$ ($m = 2$), the hyperbolic quadric Cayley graph satisfies the repaired negative-branch
parameters $\mathrm{srg}(16, 6, 2, 2)$. -/
theorem example_n4_hyperbolic_srg :
    (boolCayleyGraph (hyperbolicQuadric 2)).IsSRGWith 16 6 2 2 := by
  simpa using isSRGWith_boolCayleyGraph_hyperbolicQuadric (m := 2) (by decide)

/-- At $n = 6$ ($m = 3$), the elliptic quadric Cayley graph satisfies
$\mathrm{srg}(64, 36, 20, 20)$. -/
theorem example_n6_elliptic_srg :
    (boolCayleyGraph (ellipticQuadric 3)).IsSRGWith 64 36 20 20 := by
  simpa using isSRGWith_boolCayleyGraph_ellipticQuadric (m := 3) (by decide)

/-- At $n = 6$ ($m = 3$), the hyperbolic quadric Cayley graph satisfies
$\mathrm{srg}(64, 28, 12, 12)$. -/
theorem example_n6_hyperbolic_srg :
    (boolCayleyGraph (hyperbolicQuadric 3)).IsSRGWith 64 28 12 12 := by
  simpa using isSRGWith_boolCayleyGraph_hyperbolicQuadric (m := 3) (by decide)

/-- At $n = 8$ ($m = 4$), the elliptic quadric Cayley graph satisfies
$\mathrm{srg}(256, 136, 72, 72)$. -/
theorem example_n8_elliptic_srg :
    (boolCayleyGraph (ellipticQuadric 4)).IsSRGWith 256 136 72 72 := by
  simpa using isSRGWith_boolCayleyGraph_ellipticQuadric (m := 4) (by decide)

/-- At $n = 8$ ($m = 4$), the hyperbolic quadric Cayley graph satisfies
$\mathrm{srg}(256, 120, 56, 56)$. -/
theorem example_n8_hyperbolic_srg :
    (boolCayleyGraph (hyperbolicQuadric 4)).IsSRGWith 256 120 56 56 := by
  simpa using isSRGWith_boolCayleyGraph_hyperbolicQuadric (m := 4) (by decide)

/-- At $n = 10$ ($m = 5$), the elliptic quadric Cayley graph satisfies
$\mathrm{srg}(1024, 528, 272, 272)$. -/
theorem example_n10_elliptic_srg :
    (boolCayleyGraph (ellipticQuadric 5)).IsSRGWith 1024 528 272 272 := by
  simpa using isSRGWith_boolCayleyGraph_ellipticQuadric (m := 5) (by decide)

/-- At $n = 10$ ($m = 5$), the hyperbolic quadric Cayley graph satisfies
$\mathrm{srg}(1024, 496, 240, 240)$. -/
theorem example_n10_hyperbolic_srg :
    (boolCayleyGraph (hyperbolicQuadric 5)).IsSRGWith 1024 496 240 240 := by
  simpa using isSRGWith_boolCayleyGraph_hyperbolicQuadric (m := 5) (by decide)

/-- The complete graph $K_4$ (`⊤` on $\mathbb{Z}_2^2$) does not have parameters
$\mathrm{srg}(4, 3, 1, 1)$ (every edge in $K_4$ lies in $2$ triangles, not $1$). -/
theorem not_isSRGWith_complete_fin2_four_three_one_one :
    ¬ (⊤ : SimpleGraph (Fin 2 → ZMod 2)).IsSRGWith 4 3 1 1 := fun hG ↦ by
  have hp := SimpleGraph.IsSRGWith.param_eq ⊤ hG (by decide)
  norm_num at hp

/-- No simple graph on $\mathbb{Z}_2^4$ satisfies $\mathrm{srg}(16, 10, 2, 2)$, since
$10 \cdot (10 - 2 - 1) = 70 \neq 10 = 2 \cdot (16 - 10 - 1)$. -/
theorem not_isSRGWith_sixteen_ten_two_two :
    ¬ ∃ (G : SimpleGraph (Fin 4 → ZMod 2)) (_ : DecidableRel G.Adj), G.IsSRGWith 16 10 2 2 := by
  rintro ⟨G, _, hG⟩
  have hp := SimpleGraph.IsSRGWith.param_eq G hG (by decide)
  norm_num at hp

end LowDimensionalExamples

end Papers.arxiv_2212_11325
