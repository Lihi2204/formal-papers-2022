module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Uysal, Ilker Inam, Engin Ozkan, "A
   Short Note on the Pell-Lucas-Eisenstein Series", arXiv:2207.06762,
   https://arxiv.org/abs/2207.06762, DOI: https://doi.org/10.1142/S1793557122502199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2207_06762.PellLucas
public import Papers.arxiv_2207_06762.Series

/-!
# Weierstrass Convergence, Bounds, and Non-Vanishing of the Pell–Lucas–Eisenstein Series

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the domain membership, absolute and uniform convergence, Riemann zeta majorants, and
non-vanishing results for the Pell–Lucas–Eisenstein series $Q_m(z)$ studied in Mine Uysal,
Ilker Inam, and Engin Özkan, *A Short Note on the Pell-Lucas-Eisenstein Series*
(`arXiv:2207.06762v1`, `main.tex`), built on the canonical
two-sided integer Pell–Lucas sequence `Int.pellLucas`:

1. **Domain membership**: non-vanishing of $Q_j z + Q_{j - 1}$ off $\mathbb{R}$ and inclusion of
   $\mathbb{C} \setminus \mathbb{R}$, the upper half-plane $\mathbb{H}$, $z = 0$, and $z = 2$ in
   `pellLucasDomain`.
2. **Absolute convergence and $\zeta(m)$ majorants**: termwise upper bounds
   $\|(Q_j z + Q_{j - 1})^{-m}\| \le |\mathrm{Im}(z)|^{-m} |j|^{-m}$, summability for $m > 1$
   and $\mathrm{Im}(z) \ne 0$, and the majorant
   $\|Q_m(z)\| \le \|(2 z - 2)^{-m}\| + 2 |\mathrm{Im}(z)|^{-m} \mathrm{Re}(\zeta(m))$.
3. **Uniform convergence on horizontal strips**: Weierstrass $M$-test uniform convergence of the
   partial sums of $Q_m(z)$ on $\{z \in \mathbb{C} \mid |\mathrm{Im}(z)| \ge \delta\}$ for every
   $\delta > 0$ and $m > 1$.
4. **Sharpness and non-vanishing**: a witness $\tau \in \mathbb{H}$ with
   $\|\zeta(2)\| < \|Q_2(\tau)\|$ and non-vanishing $Q_2(4i) \ne 0$ via negative real parts.
-/

public section

namespace Papers.arxiv_2207_06762

/-! ### Domain membership for `pellLucasDomain` -/

/-- For every $j \in \mathbb{Z}$ and every $z \in \mathbb{C}$ with $\mathrm{Im}(z) \ne 0$,
the linear denominator $Q_j z + Q_{j - 1}$ is nonzero. -/
theorem pellLucasDenom_ne_zero_of_im_ne_zero (j : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    pellLucasDenom j z ≠ 0 := by
  intro h
  have hle := abs_mul_im_le_norm_pellLucasDenom j z
  rw [h, norm_zero] at hle
  have hq : (2 : ℝ) ≤ |(Int.pellLucas j : ℝ)| := by exact_mod_cast two_le_abs_pellLucas j
  have hpos : 0 < |(Int.pellLucas j : ℝ)| * |z.im| := mul_pos (by linarith) (abs_pos.mpr hz)
  linarith

/-- Every complex number $z \in \mathbb{C}$ with $\mathrm{Im}(z) \ne 0$ belongs to
`pellLucasDomain`. -/
theorem mem_pellLucasDomain_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff]
  refine ⟨fun j ↦ pellLucasDenom_ne_zero_of_im_ne_zero j hz, ?_, ?_⟩
  · intro h; rw [h, Complex.ofReal_im] at hz; exact hz rfl
  · intro h; rw [h, Complex.ofReal_im] at hz; exact hz rfl

/-- Every element $\tau$ of the upper half-plane $\mathbb{H}$ lies in `pellLucasDomain`. -/
theorem coe_mem_pellLucasDomain (τ : UpperHalfPlane) :
    (τ : ℂ) ∈ pellLucasDomain :=
  mem_pellLucasDomain_of_im_ne_zero (ne_of_gt τ.im_pos)

private lemma one_sub_sqrt_two_ne_zero : (1 - Real.sqrt 2 : ℝ) ≠ 0 := by
  intro h
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 = 1 := by linarith
  rw [h1] at hsq
  norm_num at hsq

/-- The origin $0 \in \mathbb{C}$ lies in `pellLucasDomain`. -/
theorem zero_mem_pellLucasDomain : (0 : ℂ) ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · simp only [pellLucasDenom_apply, mul_zero, zero_add, ne_eq, Int.cast_eq_zero]
    exact pellLucas_ne_zero (j - 1)
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    exact one_sub_sqrt_two_ne_zero hre.symm
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith

/-- The point $2 \in \mathbb{C}$ lies in `pellLucasDomain`. -/
theorem two_mem_pellLucasDomain : (2 : ℂ) ∈ pellLucasDomain := by
  rw [mem_pellLucasDomain_iff]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [pellLucasDenom_two, ne_eq, Int.cast_eq_zero]
    exact pellLucas_ne_zero (j + 1)
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.re_ofNat, Complex.ofReal_re] at hre
    have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.re_ofNat, Complex.ofReal_re] at hre
    exact one_sub_sqrt_two_ne_zero (by linarith)

/-! ### Termwise bounds, absolute convergence, and Riemann zeta majorants -/

private lemma norm_pellLucasEisensteinTerm_natCast (m : ℕ) (z : ℂ) (j : ℤ) :
    ‖pellLucasEisensteinTerm (m : ℤ) z j‖ = (‖pellLucasDenom j z‖ ^ m)⁻¹ := by
  rw [pellLucasEisensteinTerm_apply, norm_zpow, zpow_neg, zpow_natCast]

/-- Termwise norm bound $\|(Q_j z + Q_{j - 1})^{-m}\| \le |\mathrm{Im}(z)|^{-m} |j|^{-m}$
for $m \in \mathbb{N}$, $\mathrm{Im}(z) \ne 0$, and $j \ne 0$. -/
theorem norm_pellLucasEisensteinTerm_le_of_im_ne_zero (m : ℕ) {z : ℂ} (hz : z.im ≠ 0)
    {j : ℤ} (hj : j ≠ 0) :
    ‖pellLucasEisensteinTerm m z j‖ ≤ |z.im|⁻¹ ^ m * ((j.natAbs : ℝ) ^ m)⁻¹ := by
  rw [norm_pellLucasEisensteinTerm_natCast]
  have hjpos : 0 < (j.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hj)
  have himpos : 0 < |z.im| := abs_pos.mpr hz
  have hprodpos : 0 < (j.natAbs : ℝ) * |z.im| := mul_pos hjpos himpos
  have hq : (j.natAbs : ℝ) ≤ |(Int.pellLucas j : ℝ)| := by
    have hnat : (j.natAbs : ℝ) ≤ ((Int.pellLucas j).natAbs : ℝ) :=
      Nat.cast_le.mpr (natAbs_le_natAbs_pellLucas j)
    conv_rhs at hnat => rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hnat
  have hbase : (j.natAbs : ℝ) * |z.im| ≤ ‖pellLucasDenom j z‖ :=
    (mul_le_mul_of_nonneg_right hq himpos.le).trans (abs_mul_im_le_norm_pellLucasDenom j z)
  calc
    (‖pellLucasDenom j z‖ ^ m)⁻¹ ≤ (((j.natAbs : ℝ) * |z.im|) ^ m)⁻¹ :=
      inv_anti₀ (pow_pos hprodpos m) (pow_le_pow_left₀ hprodpos.le hbase m)
    _ = |z.im|⁻¹ ^ m * ((j.natAbs : ℝ) ^ m)⁻¹ := by
      rw [mul_pow, mul_inv, mul_comm, inv_pow]

private lemma norm_pellLucasEisensteinTerm_le_of_one_lt {m : ℤ} (hm : 1 < m) {z : ℂ}
    (hz : z.im ≠ 0) {j : ℤ} (hj : j ≠ 0) :
    ‖pellLucasEisensteinTerm m z j‖ ≤ |z.im|⁻¹ ^ m.toNat * ((j.natAbs : ℝ) ^ m.toNat)⁻¹ := by
  have hmk : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hterm : pellLucasEisensteinTerm m z j = pellLucasEisensteinTerm (m.toNat : ℤ) z j := by
    rw [hmk]
  rw [hterm]
  exact norm_pellLucasEisensteinTerm_le_of_im_ne_zero m.toNat hz hj

private lemma summable_int_of_nat {f : ℤ → ℝ}
    (hpos : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)))
    (hneg : Summable (fun n : ℕ ↦ f (Int.negSucc n))) : Summable f := by
  have hnat : HasSum (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inl n)))
      (∑' n : ℕ, f (n : ℤ)) := ((summable_nat_add_iff 1).mp hpos).hasSum
  have hneg' : HasSum (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inr n)))
      (∑' n : ℕ, f (Int.negSucc n)) := hneg.hasSum
  exact Equiv.intEquivNatSumNat.symm.summable_iff.mp (hnat.sum hneg').summable

private lemma tsum_int_eq_add_tsum_nat {f : ℤ → ℝ} (hf : Summable f) :
    (∑' j : ℤ, f j) =
      f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) := by
  have hsum := Equiv.intEquivNatSumNat.symm.summable_iff.mpr hf
  have hnat : Summable (fun n : ℕ ↦ f (n : ℤ)) := hsum.comp_injective Sum.inl_injective
  have hneg : Summable (fun n : ℕ ↦ f (Int.negSucc n)) := hsum.comp_injective Sum.inr_injective
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, Summable.tsum_sum hnat hneg]
  change (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) = _
  rw [hnat.tsum_eq_zero_add]
  rfl

private lemma summable_inv_pow_nat {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) := by
  simpa only [Real.rpow_natCast] using Real.summable_nat_rpow_inv.mpr (Nat.one_lt_cast.mpr hk)

private lemma summable_inv_pow_succ {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ k)⁻¹) :=
  (summable_nat_add_iff 1).mpr (summable_inv_pow_nat hk)

private lemma summable_scaled_inv_pow_int (c0 c1 : ℝ) {k : ℕ} (hk : 1 < k) :
    Summable (fun j : ℤ ↦ if j = 0 then c0 else c1 * ((j.natAbs : ℝ) ^ k)⁻¹) := by
  apply summable_int_of_nat
  · have hne : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) ≠ 0 := fun n ↦ by omega
    have hnat : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := fun n ↦ Int.natAbs_natCast (n + 1)
    simp only [hne, ↓reduceIte, hnat]
    exact (summable_inv_pow_succ hk).mul_left c1
  · have hne : ∀ n : ℕ, Int.negSucc n ≠ 0 := fun n ↦ Int.negSucc_ne_zero n
    have hnat : ∀ n : ℕ, (Int.negSucc n).natAbs = n + 1 := fun _ ↦ rfl
    simp only [hne, ↓reduceIte, hnat]
    exact (summable_inv_pow_succ hk).mul_left c1

/-- Absolute summability of the Pell–Lucas–Eisenstein series for integer weights $m > 1$ and
$\mathrm{Im}(z) \ne 0$. -/
theorem summable_norm_pellLucasEisensteinTerm_of_im_ne_zero {m : ℤ} (hm : 1 < m) {z : ℂ}
    (hz : z.im ≠ 0) : Summable (fun j : ℤ ↦ ‖pellLucasEisensteinTerm m z j‖) := by
  have hk : 1 < m.toNat := by omega
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_scaled_inv_pow_int ‖pellLucasEisensteinTerm m z 0‖ (|z.im|⁻¹ ^ m.toNat) hk)
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte]; exact norm_pellLucasEisensteinTerm_le_of_one_lt hm hz hj

/-- Summability of the Pell–Lucas–Eisenstein series for integer weights $m > 1$ and
$\mathrm{Im}(z) \ne 0$. -/
theorem summable_pellLucasEisensteinTerm_of_im_ne_zero {m : ℤ} (hm : 1 < m) {z : ℂ}
    (hz : z.im ≠ 0) : Summable (pellLucasEisensteinTerm m z) :=
  (summable_norm_pellLucasEisensteinTerm_of_im_ne_zero hm hz).of_norm

private lemma re_riemannZeta_int_eq_tsum {m : ℤ} (hm : 1 < m) :
    (riemannZeta m).re = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ m.toNat)⁻¹ := by
  have hk : 1 < m.toNat := by omega
  have hmk : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hre : 1 < (m : ℂ).re := by rw [Complex.intCast_re]; exact_mod_cast hm
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hterm : ∀ n : ℕ, 1 / (n : ℂ) ^ (m : ℂ) = ((((n : ℝ) ^ m.toNat)⁻¹ : ℝ) : ℂ) := by
    intro n
    have hpow : (n : ℂ) ^ (m : ℂ) = (n : ℂ) ^ m.toNat := by
      conv_lhs => rw [← hmk]
      rw [Int.cast_natCast, Complex.cpow_natCast]
    rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, one_div, ← Complex.ofReal_inv]
  have hsumC : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ (m : ℂ)) := by
    simp_rw [hterm]
    exact Complex.ofRealCLM.summable (summable_inv_pow_nat hk)
  rw [Complex.re_tsum hsumC]
  simp_rw [hterm, Complex.ofReal_re]
  rw [(summable_inv_pow_nat hk).tsum_eq_zero_add]
  have hzero : (((0 : ℕ) : ℝ) ^ m.toNat)⁻¹ = 0 := by simp [zero_pow (by omega : m.toNat ≠ 0)]
  rw [hzero, zero_add]

/-- Upper bound for the sum of norms of the Pell–Lucas–Eisenstein summands in terms of
$\mathrm{Re}(\zeta(m))$. -/
theorem tsum_norm_pellLucasEisensteinTerm_le_zeta {m : ℤ} (hm : 1 < m) {z : ℂ}
    (hz : z.im ≠ 0) :
    (∑' j : ℤ, ‖pellLucasEisensteinTerm m z j‖) ≤
      ‖pellLucasEisensteinTerm m z 0‖ + 2 * |z.im|⁻¹ ^ m.toNat * (riemannZeta m).re := by
  have hk : 1 < m.toNat := by omega
  have hsum := summable_norm_pellLucasEisensteinTerm_of_im_ne_zero hm hz
  rw [tsum_int_eq_add_tsum_nat hsum, re_riemannZeta_int_eq_tsum hm]
  have hpos_le :
      (∑' n : ℕ, ‖pellLucasEisensteinTerm m z ((n + 1 : ℕ) : ℤ)‖) ≤
        |z.im|⁻¹ ^ m.toNat * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ m.toNat)⁻¹ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr
      (hsum.comp_injective Nat.cast_injective)) ((summable_inv_pow_succ hk).mul_left _)
    have hnat : ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := Int.natAbs_natCast (n + 1)
    simpa only [hnat] using
      norm_pellLucasEisensteinTerm_le_of_one_lt hm hz (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)
  have hneg_le :
      (∑' n : ℕ, ‖pellLucasEisensteinTerm m z (Int.negSucc n)‖) ≤
        |z.im|⁻¹ ^ m.toNat * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ m.toNat)⁻¹ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (hsum.comp_injective (fun a b h ↦ Int.negSucc.inj h))
      ((summable_inv_pow_succ hk).mul_left _)
    exact norm_pellLucasEisensteinTerm_le_of_one_lt hm hz (Int.negSucc_ne_zero n)
  linarith

/-- Norm bound $\|Q_m(z)\| \le \|(2 z - 2)^{-m}\| + 2 |\mathrm{Im}(z)|^{-m} \mathrm{Re}(\zeta(m))$
for integer weights $m > 1$ and $\mathrm{Im}(z) \ne 0$. -/
theorem norm_pellLucasEisenstein_le_zeta {m : ℤ} (hm : 1 < m) {z : ℂ} (hz : z.im ≠ 0) :
    ‖pellLucasEisenstein m z‖ ≤
      ‖pellLucasEisensteinTerm m z 0‖ + 2 * |z.im|⁻¹ ^ m.toNat * (riemannZeta m).re := by
  rw [pellLucasEisenstein_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_pellLucasEisensteinTerm_of_im_ne_zero hm hz)).trans
    (tsum_norm_pellLucasEisensteinTerm_le_zeta hm hz)

/-- Summability of the Pell–Lucas–Eisenstein series on the upper half-plane $\mathbb{H}$ for
integer weights $m > 1$. -/
theorem summable_pellLucasEisensteinTerm_upperHalfPlane {m : ℤ} (hm : 1 < m)
    (τ : UpperHalfPlane) : Summable (pellLucasEisensteinTerm m (τ : ℂ)) :=
  summable_pellLucasEisensteinTerm_of_im_ne_zero hm (ne_of_gt τ.im_pos)

/-- Upper half-plane norm bound
$\|Q_m(\tau)\| \le \|(2 \tau - 2)^{-m}\| + 2 \mathrm{Im}(\tau)^{-m} \mathrm{Re}(\zeta(m))$
for integer weights $m > 1$. -/
theorem norm_pellLucasEisensteinUpper_le_zeta {m : ℤ} (hm : 1 < m) (τ : UpperHalfPlane) :
    ‖pellLucasEisensteinUpper m τ‖ ≤
      ‖pellLucasEisensteinTerm m (τ : ℂ) 0‖ + 2 * τ.im⁻¹ ^ m.toNat * (riemannZeta m).re := by
  rw [pellLucasEisensteinUpper_apply]
  have habs : |(τ : ℂ).im| = τ.im := abs_of_pos τ.im_pos
  have h := norm_pellLucasEisenstein_le_zeta hm (ne_of_gt τ.im_pos)
  rwa [habs] at h

/-! ### Uniform convergence on horizontal strips -/

private lemma norm_pellLucasEisensteinTerm_zero_le {m : ℤ} (hm : 1 < m) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : δ ≤ |z.im|) :
    ‖pellLucasEisensteinTerm m z 0‖ ≤ (2 * δ)⁻¹ ^ m.toNat := by
  have hmk : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hterm : pellLucasEisensteinTerm m z 0 = pellLucasEisensteinTerm (m.toNat : ℤ) z 0 := by
    rw [hmk]
  rw [hterm, norm_pellLucasEisensteinTerm_natCast]
  have hq : (2 : ℝ) ≤ |(Int.pellLucas 0 : ℝ)| := by exact_mod_cast two_le_abs_pellLucas 0
  have hbase : 2 * δ ≤ ‖pellLucasDenom 0 z‖ :=
    (mul_le_mul hq hz hδ.le (by positivity)).trans (abs_mul_im_le_norm_pellLucasDenom 0 z)
  calc
    (‖pellLucasDenom 0 z‖ ^ m.toNat)⁻¹ ≤ ((2 * δ) ^ m.toNat)⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) m.toNat) (pow_le_pow_left₀ (by positivity) hbase m.toNat)
    _ = (2 * δ)⁻¹ ^ m.toNat := (inv_pow (2 * δ) m.toNat).symm

/-- Uniform convergence of the partial sums of $Q_m(z)$ on
$\{z \in \mathbb{C} \mid |\mathrm{Im}(z)| \ge \delta\}$ for every $\delta > 0$ and $m > 1$. -/
theorem tendstoUniformlyOn_pellLucasEisenstein_of_le_abs_im {m : ℤ} (hm : 1 < m) {δ : ℝ}
    (hδ : 0 < δ) :
    TendstoUniformlyOn
      (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ j ∈ s, pellLucasEisensteinTerm m z j)
      (pellLucasEisenstein m) Filter.atTop {z : ℂ | δ ≤ |z.im|} := by
  have hk : 1 < m.toNat := by omega
  let u : ℤ → ℝ := fun j ↦
    if j = 0 then (2 * δ)⁻¹ ^ m.toNat else δ⁻¹ ^ m.toNat * ((j.natAbs : ℝ) ^ m.toNat)⁻¹
  have hu : Summable u := summable_scaled_inv_pow_int ((2 * δ)⁻¹ ^ m.toNat) (δ⁻¹ ^ m.toNat) hk
  have heq : (fun z : ℂ ↦ ∑' j : ℤ, pellLucasEisensteinTerm m z j) = pellLucasEisenstein m :=
    funext fun z ↦ (pellLucasEisenstein_def m z).symm
  rw [← heq]
  refine tendstoUniformlyOn_tsum hu (fun j z hz ↦ ?_)
  have him : 0 < |z.im| := lt_of_lt_of_le hδ hz
  by_cases hj : j = 0
  · subst hj; simp only [u, ↓reduceIte]; exact norm_pellLucasEisensteinTerm_zero_le hm hδ hz
  · simp only [u, hj, ↓reduceIte]
    have hpow : |z.im|⁻¹ ^ m.toNat ≤ δ⁻¹ ^ m.toNat :=
      pow_le_pow_left₀ (inv_nonneg.mpr him.le) (inv_anti₀ hδ hz) m.toNat
    exact (norm_pellLucasEisensteinTerm_le_of_one_lt hm (abs_pos.mp him) hj).trans
      (mul_le_mul_of_nonneg_right hpow (by positivity))

/-! ### Sharpness witness and non-vanishing at weight $2$ -/

private noncomputable def sharpnessWitness : UpperHalfPlane :=
  ⟨-1 + (1 / 100 : ℝ) * Complex.I, by norm_num⟩

private lemma sharpnessWitness_coe :
    (sharpnessWitness : ℂ) = -1 + (1 / 100 : ℝ) * Complex.I := rfl

private lemma pellLucasDenom_one_sharpness :
    pellLucasDenom 1 (sharpnessWitness : ℂ) = (1 / 50 : ℝ) * Complex.I := by
  rw [pellLucasDenom_apply, sharpnessWitness_coe]
  have h1 : (Int.pellLucas 1 : ℂ) = 2 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.pellLucas_natCast, Nat.pellLucas_one]
    norm_num
  have h0 : (Int.pellLucas (1 - 1) : ℂ) = 2 := by
    rw [sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Int.pellLucas_natCast,
      Nat.pellLucas_zero]
    norm_num
  rw [h1, h0]; push_cast; ring

private lemma norm_term_two_one_sharpness :
    ‖pellLucasEisensteinTerm 2 (sharpnessWitness : ℂ) 1‖ = 2500 := by
  rw [pellLucasEisensteinTerm_apply, pellLucasDenom_one_sharpness]
  have hval : (((1 / 50 : ℝ) : ℂ) * Complex.I) ^ (-2 : ℤ) = -2500 := by
    calc
      (((1 / 50 : ℝ) : ℂ) * Complex.I) ^ (-2 : ℤ)
        = ((((1 / 50 : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
      _ = (((1 / 2500 : ℝ) : ℂ) * Complex.I ^ 2)⁻¹ := by congr 1; push_cast; ring
      _ = -2500 := by rw [Complex.I_sq]; norm_num
  rw [hval]; norm_num

private lemma nat_le_abs_pellLucas_sub_diff {j : ℤ} (hj : j ≠ 1) :
    max 2 j.natAbs ≤ (Int.pellLucas (j - 1) - Int.pellLucas j).natAbs := by
  cases j with
  | ofNat m =>
    cases m with
    | zero =>
      rw [Int.ofNat_eq_natCast]
      have hm1 : Int.pellLucas (((0 : ℕ) : ℤ) - 1) = -2 := by simp
      rw [hm1, Int.pellLucas_natCast 0, Nat.pellLucas_zero]
      decide
    | succ k =>
      cases k with
      | zero => exact absurd rfl hj
      | succ r =>
        have h1 : ((r + 2 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) := by omega
        rw [Int.ofNat_eq_natCast, h1, Int.pellLucas_natCast, Int.pellLucas_natCast,
          Nat.pellLucas_add_two]
        have hq : r + 1 ≤ Nat.pellLucas (r + 1) := by
          have h : ((r + 1 : ℕ) : ℤ).natAbs ≤ (Int.pellLucas ((r + 1 : ℕ) : ℤ)).natAbs :=
            natAbs_le_natAbs_pellLucas ((r + 1 : ℕ) : ℤ)
          rwa [Int.natAbs_natCast, Int.pellLucas_natCast, Int.natAbs_natCast] at h
        have h2 : 2 ≤ Nat.pellLucas r := two_le_pellLucasNat r
        omega
  | negSucc k =>
    have h1 : Int.negSucc k - 1 = -((k + 2 : ℕ) : ℤ) := by omega
    have h0 : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [h1, h0, Int.pellLucas_neg_natCast (k + 2), Int.pellLucas_neg_natCast (k + 1),
      Nat.pellLucas_add_two]
    have hsign : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; norm_num
    have hsign1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    rw [hsign, hsign1]
    have hfac :
        (-1 : ℤ) ^ k * ((2 * Nat.pellLucas (k + 1) + Nat.pellLucas k : ℕ) : ℤ) -
          -((-1 : ℤ) ^ k) * ((Nat.pellLucas (k + 1) : ℕ) : ℤ) =
        (-1 : ℤ) ^ k * (((3 * Nat.pellLucas (k + 1) + Nat.pellLucas k : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hfac, Int.natAbs_mul, Int.natAbs_pow]
    simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]
    have hq : k + 1 ≤ Nat.pellLucas (k + 1) := by
      have h : ((k + 1 : ℕ) : ℤ).natAbs ≤ (Int.pellLucas ((k + 1 : ℕ) : ℤ)).natAbs :=
        natAbs_le_natAbs_pellLucas ((k + 1 : ℕ) : ℤ)
      rwa [Int.natAbs_natCast, Int.pellLucas_natCast, Int.natAbs_natCast] at h
    have h2 : 2 ≤ Nat.pellLucas k := two_le_pellLucasNat k
    omega

private lemma le_norm_pellLucasDenom_sharpness {j : ℤ} (hj : j ≠ 1) :
    max (2 : ℝ) (j.natAbs : ℝ) ≤ ‖pellLucasDenom j (sharpnessWitness : ℂ)‖ := by
  have hre : (pellLucasDenom j (sharpnessWitness : ℂ)).re =
      ((Int.pellLucas (j - 1) - Int.pellLucas j : ℤ) : ℝ) := by
    rw [pellLucasDenom_apply, sharpnessWitness_coe]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.neg_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Int.cast_sub]
    ring
  have hnat : max (2 : ℝ) (j.natAbs : ℝ) ≤
      ((Int.pellLucas (j - 1) - Int.pellLucas j).natAbs : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (nat_le_abs_pellLucas_sub_diff hj)
    simpa only [Nat.cast_max, Nat.cast_ofNat] using h
  calc
    max (2 : ℝ) (j.natAbs : ℝ) ≤ ((Int.pellLucas (j - 1) - Int.pellLucas j).natAbs : ℝ) := hnat
    _ = |((Int.pellLucas (j - 1) - Int.pellLucas j : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    _ = |(pellLucasDenom j (sharpnessWitness : ℂ)).re| := by rw [hre]
    _ ≤ ‖pellLucasDenom j (sharpnessWitness : ℂ)‖ := Complex.abs_re_le_norm _

private lemma hasSum_inv_mul_succ : HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) 1 := by
  have hdiff : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ = (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := by
    intro k; field_simp; ring
  simp_rw [hdiff]
  have htel : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹))
      Filter.atTop (nhds (1 - 0)) := by
    have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) = 1 - ((N : ℝ) + 1)⁻¹ := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    exact Filter.Tendsto.sub tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at htel
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) 1).mpr htel
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  linarith [inv_anti₀ hk1 (by linarith : (k + 1 : ℝ) ≤ (k + 2 : ℝ))]

private lemma norm_riemannZeta_two_le_two :
    ‖riemannZeta 2‖ ≤ 2 ∧ (riemannZeta 2).re ≤ 2 := by
  have hsum_inv : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := summable_inv_pow_nat (by norm_num)
  have hshift2 : (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) = 1 + ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [hsum_inv.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_inv).tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
      zero_add, Nat.cast_one, one_pow, inv_one, Nat.cast_add, Nat.cast_ofNat, add_assoc]
    norm_num
  have htail : (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 := by
    rw [← hasSum_inv_mul_succ.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff 2).mpr hsum_inv) hasSum_inv_mul_succ.summable
    apply inv_anti₀ (by positivity)
    push_cast; nlinarith
  have htsum_le : (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by linarith
  have hzeta_eq : riemannZeta (2 : ℂ) = ∑' n : ℕ, ((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_two]
    push_cast
    exact one_div ((n : ℂ) ^ 2)
  refine ⟨?_, ?_⟩
  · rw [hzeta_eq]
    calc
      ‖∑' n : ℕ, ((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)‖
        ≤ ∑' n : ℕ, ‖((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (Complex.ofRealCLM.summable hsum_inv).norm
      _ = ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := tsum_congr fun n ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      _ ≤ 2 := htsum_le
  · rw [hsum_inv.tsum_eq_zero_add] at htsum_le
    have h2nat : (2 : ℤ).toNat = 2 := rfl
    have hre2 : (riemannZeta 2).re = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      simpa only [h2nat, Int.cast_ofNat] using re_riemannZeta_int_eq_tsum (m := 2) (by norm_num)
    rw [hre2]; linarith

private lemma norm_rem_le_of_denom_bound {z : ℂ}
    (hden : ∀ j : ℤ, j ≠ 1 → max (2 : ℝ) (j.natAbs : ℝ) ≤ ‖pellLucasDenom j z‖)
    (hnorm_sum : Summable (fun j : ℤ ↦ ‖pellLucasEisensteinTerm 2 z j‖)) :
    ‖∑' j : ℤ, (if j = 1 then 0 else pellLucasEisensteinTerm 2 z j)‖ ≤
      1 / 4 + 2 * (riemannZeta 2).re := by
  let g : ℤ → ℝ := fun j ↦ ‖if j = 1 then 0 else pellLucasEisensteinTerm 2 z j‖
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      by_cases hj : j = 1 <;> simp [g, hj]) hnorm_sum
  have hg_le : ∀ {j : ℤ} (hj1 : j ≠ 1) (hj0 : j ≠ 0), g j ≤ ((j.natAbs : ℝ) ^ 2)⁻¹ := by
    intro j hj1 hj0
    simp only [g, hj1, ↓reduceIte, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      norm_pellLucasEisensteinTerm_natCast 2 z j]
    have hjpos : (0 : ℝ) < (j.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hj0)
    exact inv_anti₀ (pow_pos hjpos 2)
      (pow_le_pow_left₀ hjpos.le ((le_max_right _ _).trans (hden j hj1)) 2)
  have hg0 : g 0 ≤ 1 / 4 := by
    simp only [g, zero_ne_one, ↓reduceIte, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      norm_pellLucasEisensteinTerm_natCast 2 z 0]
    have hpow : (2 : ℝ) ^ 2 ≤ ‖pellLucasDenom 0 z‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ((le_max_left _ _).trans (hden 0 zero_ne_one)) 2
    exact (inv_anti₀ (by norm_num) hpow).trans (by norm_num)
  have hpos_le : (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr (hg_sum.comp_injective Nat.cast_injective))
      (summable_inv_pow_succ (by norm_num))
    cases n with
    | zero => simp [g]
    | succ k =>
      have hne1 : ((k + 2 : ℕ) : ℤ) ≠ 1 := by omega
      have hne0 : ((k + 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hnat : ((k + 2 : ℕ) : ℤ).natAbs = k + 2 := Int.natAbs_natCast (k + 2)
      have hcast : ((k + 2 : ℕ) : ℝ) = (((k + 1 : ℕ) + 1 : ℕ) : ℝ) := rfl
      have hle := hg_le hne1 hne0
      rwa [hnat, hcast] at hle
  have hneg_le : (∑' n : ℕ, g (Int.negSucc n)) ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (hg_sum.comp_injective (fun a b h ↦ Int.negSucc.inj h))
      (summable_inv_pow_succ (by norm_num))
    exact hg_le (by omega) (Int.negSucc_ne_zero n)
  have h2nat : (2 : ℤ).toNat = 2 := rfl
  have hre2 : (riemannZeta 2).re = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simpa only [h2nat, Int.cast_ofNat] using re_riemannZeta_int_eq_tsum (m := 2) (by norm_num)
  calc
    ‖∑' j : ℤ, (if j = 1 then 0 else pellLucasEisensteinTerm 2 z j)‖ ≤ ∑' j : ℤ, g j :=
      norm_tsum_le_tsum_norm hg_sum
    _ = g 0 + (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, g (Int.negSucc n)) :=
      tsum_int_eq_add_tsum_nat hg_sum
    _ ≤ 1 / 4 + 2 * (riemannZeta 2).re := by linarith

private lemma norm_riemannZeta_two_lt_of_bounds {z : ℂ} (hz : z.im ≠ 0)
    (h1 : ‖pellLucasEisensteinTerm 2 z 1‖ = 2500)
    (hden : ∀ j : ℤ, j ≠ 1 → max (2 : ℝ) (j.natAbs : ℝ) ≤ ‖pellLucasDenom j z‖) :
    ‖riemannZeta 2‖ < ‖pellLucasEisenstein 2 z‖ := by
  have hsum : Summable (pellLucasEisensteinTerm 2 z) :=
    summable_pellLucasEisensteinTerm_of_im_ne_zero (by norm_num) hz
  have hnorm_sum : Summable (fun j : ℤ ↦ ‖pellLucasEisensteinTerm 2 z j‖) :=
    summable_norm_pellLucasEisensteinTerm_of_im_ne_zero (by norm_num) hz
  rw [pellLucasEisenstein_def, hsum.tsum_eq_add_tsum_ite 1]
  have htri :
      ‖pellLucasEisensteinTerm 2 z 1‖ -
        ‖∑' j : ℤ, if j = 1 then 0 else pellLucasEisensteinTerm 2 z j‖ ≤
      ‖pellLucasEisensteinTerm 2 z 1 +
        ∑' j : ℤ, if j = 1 then 0 else pellLucasEisensteinTerm 2 z j‖ := by
    have h := norm_sub_norm_le (pellLucasEisensteinTerm 2 z 1)
      (-(∑' j : ℤ, if j = 1 then 0 else pellLucasEisensteinTerm 2 z j))
    rwa [sub_neg_eq_add, norm_neg] at h
  have hrem := norm_rem_le_of_denom_bound hden hnorm_sum
  obtain ⟨hzeta_norm, hzeta_re⟩ := norm_riemannZeta_two_le_two
  linarith

/-- There exists $\tau \in \mathbb{H}$ such that $\|\zeta(2)\| < \|Q_2(\tau)\|$. -/
theorem exists_upperHalfPlane_norm_pellLucasEisenstein_gt_zeta :
    ∃ τ : UpperHalfPlane, ‖riemannZeta 2‖ < ‖pellLucasEisensteinUpper 2 τ‖ := by
  refine ⟨sharpnessWitness, ?_⟩
  rw [pellLucasEisensteinUpper_apply]
  exact norm_riemannZeta_two_lt_of_bounds (ne_of_gt sharpnessWitness.im_pos)
    norm_term_two_one_sharpness (fun _ hj ↦ le_norm_pellLucasDenom_sharpness hj)

/-- Every summand $(Q_j (4i) + Q_{j - 1})^{-2}$ of $Q_2(4i)$ has strictly negative real part. -/
theorem re_pellLucasEisensteinTerm_two_four_I_lt_zero (j : ℤ) :
    (pellLucasEisensteinTerm 2 (4 * Complex.I) j).re < 0 := by
  let a : ℝ := (Int.pellLucas j : ℝ)
  let b : ℝ := (Int.pellLucas (j - 1) : ℝ)
  let w : ℂ := (b : ℂ) + (4 * a : ℝ) * Complex.I
  have hw_eq : pellLucasDenom j (4 * Complex.I) = w := by
    simp only [pellLucasDenom_apply, w, a, b]; push_cast; ring
  have hterm : pellLucasEisensteinTerm 2 (4 * Complex.I) j = (w ^ 2)⁻¹ := by
    rw [pellLucasEisensteinTerm_apply, hw_eq]; norm_cast
  have habs : |b| < 4 * |a| := by
    dsimp only [a, b]; exact_mod_cast abs_pellLucas_sub_one_lt_four_mul j
  have hsq : b ^ 2 < (4 * a) ^ 2 := by
    have hsq' : |b| ^ 2 < (4 * |a|) ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg b) (by norm_num)
    simpa only [sq_abs, mul_pow] using hsq'
  have hre_w : w.re = b := by simp [w]
  have him_w : w.im = 4 * a := by simp [w]
  have hw2_re : (w ^ 2).re = b ^ 2 - (4 * a) ^ 2 := by
    rw [sq, Complex.mul_re, hre_w, him_w]; ring
  have ha_ne : a ≠ 0 := Int.cast_ne_zero.mpr (pellLucas_ne_zero j)
  have hw2_ne : w ^ 2 ≠ 0 := by
    intro h
    have hre0 := congrArg Complex.re h
    rw [hw2_re, Complex.zero_re] at hre0
    linarith
  rw [hterm, Complex.inv_re]
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hw2_ne)

/-- The real part of $Q_2(4i)$ is strictly negative. -/
theorem re_pellLucasEisenstein_two_four_I_lt_zero :
    (pellLucasEisenstein 2 (4 * Complex.I)).re < 0 := by
  have hz : (4 * Complex.I).im ≠ 0 := by simp
  have hsum : Summable (pellLucasEisensteinTerm 2 (4 * Complex.I)) :=
    summable_pellLucasEisensteinTerm_of_im_ne_zero (by norm_num) hz
  have hre_sum : Summable (fun j : ℤ ↦ (pellLucasEisensteinTerm 2 (4 * Complex.I) j).re) :=
    Complex.reCLM.summable hsum
  rw [pellLucasEisenstein_def, Complex.re_tsum hsum]
  have hpos : 0 < ∑' j : ℤ, -(pellLucasEisensteinTerm 2 (4 * Complex.I) j).re :=
    Summable.tsum_pos hre_sum.neg
      (fun j ↦ neg_nonneg.mpr (re_pellLucasEisensteinTerm_two_four_I_lt_zero j).le) 0
      (neg_pos.mpr (re_pellLucasEisensteinTerm_two_four_I_lt_zero 0))
  rw [tsum_neg] at hpos
  linarith

/-- The series value $Q_2(4i)$ is nonzero. -/
theorem pellLucasEisenstein_two_four_I_ne_zero :
    pellLucasEisenstein 2 (4 * Complex.I) ≠ 0 := by
  intro h
  have hre := re_pellLucasEisenstein_two_four_I_lt_zero
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- There exists $\tau \in \mathbb{H}$ such that $Q_2(\tau) \ne 0$. -/
theorem exists_pellLucasEisensteinUpper_two_ne_zero :
    ∃ τ : UpperHalfPlane, pellLucasEisensteinUpper 2 τ ≠ 0 := by
  refine ⟨⟨4 * Complex.I, by simp⟩, ?_⟩
  rw [pellLucasEisensteinUpper_apply]
  exact pellLucasEisenstein_two_four_I_ne_zero

end Papers.arxiv_2207_06762

end
