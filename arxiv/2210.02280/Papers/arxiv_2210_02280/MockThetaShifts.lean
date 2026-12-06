module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.MockThetaPhi

/-!
# Quasi-Periodicity and Parameter-Shift Identities for $\Phi^{\ast}$

This module formalizes the remaining Section 2 shift identities of Minoru Wakimoto,
*Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v1`):

- **Lemma 2.1** (`\label{m1:lemma:2022-917a}`, Eq. (2.1) `\label{m1:eqn:2022-917a}`):
  simultaneous shift $(z_1, z_2) \mapsto (z_1 + a\tau, z_2 - a\tau)$ for $a \in \mathbb{Z}$.
- **`\cite{W2022b}` Lemma 2.1 / `\cite{W2022c}` Remark 2.1** (proved directly from the series):
  the unit $s$-parameter step $\Phi_1^{(\pm)[m,s-1]} - \Phi_1^{(\pm)[m,s]}$ and its
  symmetrization for $\Phi^{\ast}$, together with its $K$-step telescoping.
- **Lemma 2.2** (`\label{m1:lemma:2022-917b}`, Eq. (2.2) `\label{m1:eqn:2022-917b}`):
  the $(z_1 + a\tau, z_2 - a\tau)$ shift at fixed $s$ for $a \in \mathbb{Z}_{\ge 0}$ and
  $m \in \frac12 \mathbb{N}_+$.
- **Lemma 2.3** (`\label{m1:lemma:2022-917c}`, repaired): the single-variable shift
  $z_2 \mapsto z_2 + p\tau$ ($mp \in \mathbb{Z}$) for $\Phi^{(+)[m,s]\,\ast}$ (all $p \in
  \mathbb{Z}$) and $\Phi^{(-)[m,s]\,\ast}$ (even $p \in \mathbb{Z}$), together with the
  explicit $\varepsilon^p$ factor on $\Phi_2$ explaining why the `(-)` case requires $p$ even
  (see `Errata` for an odd-$p$ counterexample).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 2,
lines 194--338.

## Formalization Notes

Lemma 2.3 is stated in `arXiv:2210.02280v1` for both signs
`(\pm)` and all $p \in \mathbb{Z}$ with $mp \in \mathbb{Z}$; for `(-)`, $\Phi_2$ acquires a
factor $(-1)^p$, so the stated formula holds for `(+)` (all $p$) and for `(-)` when $p$ is even
(and fails for odd $p$; see `Errata`).
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Simultaneous lattice shifts $(z_1, z_2) \mapsto (z_1 + a\tau, z_2 - a\tau)$ (Lemma 2.1) -/

/-- Simultaneous shift $(z_1, z_2) \mapsto (z_1 + a\tau, z_2 - a\tau)$ on $\Phi_1$. -/
theorem phi1_shift_z_tau {eps : ℂ} (heps : eps ≠ 0) (m s : ℝ) (a : ℤ) (τ z1 z2 t : ℂ) :
    phi1 eps m s τ (z1 + a * τ) (z2 - a * τ) t =
      eps ^ (-a) * cexp (2 * π * I * m * a * (z1 - z2)) *
        cexp (2 * π * I * τ * (m * a ^ 2)) * phi1 eps m (s - 2 * a * m) τ z1 z2 t := by
  rw [phi1_def, phi1_def, ← (Equiv.subRight a).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply, phi1Term_def]
  have hpow : eps ^ (n - a) = eps ^ (-a) * eps ^ n := by
    rw [sub_eq_add_neg, zpow_add₀ heps]; ring
  have hden : cexp (2 * π * I * ((n - a : ℤ) * τ + (z1 + a * τ))) =
      cexp (2 * π * I * (n * τ + z1)) := by
    congr 2; push_cast; ring
  have hexp :
      cexp (2 * π * I * m * t) * eps ^ (n - a) *
          cexp (2 * π * I * (τ * (m * (n - a : ℤ) ^ 2 + s * (n - a : ℤ)) +
            m * (n - a : ℤ) * ((z1 + a * τ) + (z2 - a * τ)) + s * (z1 + a * τ))) =
        (eps ^ (-a) * cexp (2 * π * I * m * a * (z1 - z2)) *
            cexp (2 * π * I * τ * (m * a ^ 2))) *
          (cexp (2 * π * I * m * t) * eps ^ n *
            cexp (2 * π * I * (τ * (m * n ^ 2 + ((s - 2 * a * m : ℝ) : ℂ) * n) +
              m * n * (z1 + z2) + ((s - 2 * a * m : ℝ) : ℂ) * z1))) := by
    rw [hpow]
    have hexp_eq :
        cexp (2 * π * I * (τ * (m * (n - a : ℤ) ^ 2 + s * (n - a : ℤ)) +
            m * (n - a : ℤ) * ((z1 + a * τ) + (z2 - a * τ)) + s * (z1 + a * τ))) =
          cexp (2 * π * I * m * a * (z1 - z2)) * cexp (2 * π * I * τ * (m * a ^ 2)) *
            cexp (2 * π * I * (τ * (m * n ^ 2 + ((s - 2 * a * m : ℝ) : ℂ) * n) +
              m * n * (z1 + z2) + ((s - 2 * a * m : ℝ) : ℂ) * z1)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    ring
  rw [hden, mul_div_assoc', hexp]

/-- Simultaneous shift $(z_1, z_2) \mapsto (z_1 + a\tau, z_2 - a\tau)$ on $\Phi_2$. -/
theorem phi2_shift_z_tau {eps : ℂ} (heps : eps ≠ 0) (m s : ℝ) (a : ℤ) (τ z1 z2 t : ℂ) :
    phi2 eps m s τ (z1 + a * τ) (z2 - a * τ) t =
      eps ^ (-a) * cexp (2 * π * I * m * a * (z1 - z2)) *
        cexp (2 * π * I * τ * (m * a ^ 2)) * phi2 eps m (s - 2 * a * m) τ z1 z2 t := by
  rw [phi2_def, phi2_def, show -(z2 - a * τ) = -z2 + a * τ by ring,
    show -(z1 + a * τ) = -z1 - a * τ by ring, phi1_shift_z_tau heps m s a τ (-z2) (-z1) t,
    show (-z2 - -z1 : ℂ) = z1 - z2 by ring]

/-- **Lemma 2.1** (`\label{m1:lemma:2022-917a}`, Eq. (2.1)): for $\varepsilon \in \{1, -1\}$,
$m, s \in \mathbb{R}$, and $a \in \mathbb{Z}$,
$$\Phi^{(\varepsilon)[m,s]\,\ast}(\tau, z_1 + a\tau, z_2 - a\tau, t)
= \varepsilon^a e^{2\pi i m a (z_1 - z_2)} q^{m a^2}
\Phi^{(\varepsilon)[m, s - 2am]\,\ast}(\tau, z_1, z_2, t).$$ -/
theorem phiAst_shift_z_tau {eps : ℂ} (heps : eps = 1 ∨ eps = -1) (m s : ℝ) (a : ℤ)
    (τ z1 z2 t : ℂ) :
    phiAst eps m s τ (z1 + a * τ) (z2 - a * τ) t =
      eps ^ a * cexp (2 * π * I * m * a * (z1 - z2)) *
        cexp (2 * π * I * τ * (m * a ^ 2)) * phiAst eps m (s - 2 * a * m) τ z1 z2 t := by
  have heps_ne : eps ≠ 0 := by rcases heps with rfl | rfl <;> norm_num
  have heps_neg : eps ^ (-a) = eps ^ a := by
    rcases heps with rfl | rfl
    · simp
    · rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [phiAst_def, phiAst_def, phi1_shift_z_tau heps_ne, phi2_shift_z_tau heps_ne, heps_neg,
    ← mul_add]

/-! ### Unit $s$-step identity (`W2022b` Lemma 2.1) and telescoping -/

private lemma phi1Term_sub_one_sub {eps : ℂ} {m : ℝ} (hm0 : m ≠ 0) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (z2 : ℂ) (n : ℤ) :
    phi1Term eps m (s - 1) τ z1 z2 0 n - phi1Term eps m s τ z1 z2 0 n =
      eps ^ n * cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        thetaPlusTerm (s - 1) m τ (z1 + z2) n := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
  have hden : 1 - cexp (2 * π * I * (n * τ + z1)) ≠ 0 :=
    one_sub_cexp_ne_zero_of_notMem_lattice hτ hz1 n
  simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul, thetaPlusTerm_def]
  have hE : cexp (2 * π * I * (τ * (m * n ^ 2 + (s - 1 : ℝ) * n) +
      m * n * (z1 + z2) + (s - 1 : ℝ) * z1)) * (1 - cexp (2 * π * I * (n * τ + z1))) =
      cexp (2 * π * I * (τ * (m * n ^ 2 + (s - 1 : ℝ) * n) +
        m * n * (z1 + z2) + (s - 1 : ℝ) * z1)) -
      cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + z2) + s * z1)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hE1 :
      cexp (2 * π * I * (τ * (m * n ^ 2 + (s - 1 : ℝ) * n) +
        m * n * (z1 + z2) + (s - 1 : ℝ) * z1)) =
      cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        cexp (2 * π * I * τ * m * (n + (s - 1 : ℝ) / (2 * m)) ^ 2 +
          2 * π * I * m * (n + (s - 1 : ℝ) / (2 * m)) * (z1 + z2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hmC]
    ring
  rw [← sub_div, ← mul_sub, ← hE, mul_div_assoc, mul_div_cancel_right₀ _ hden, hE1]
  push_cast
  ring

/-- Unit $s$-step for $\Phi_1^{(+)}$ (`\cite{W2022b}`, Lemma 2.1). -/
theorem phi1_pos_sub_one_sub {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z2 : ℂ) :
    phi1 1 m (s - 1) τ z1 z2 0 - phi1 1 m s τ z1 z2 0 =
      cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        thetaPlus (s - 1) m τ (z1 + z2) := by
  have hs1 := summable_phi1Term (eps := 1) (by norm_num) hm (s - 1) hτ z1 z2 0
  have hs2 := summable_phi1Term (eps := 1) (by norm_num) hm s hτ z1 z2 0
  rw [phi1_def, phi1_def, ← hs1.tsum_sub hs2, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [phi1Term_sub_one_sub hm.ne' s hτ hz1 z2 n, one_zpow, one_mul]

/-- Unit $s$-step for $\Phi_1^{(-)}$ (`\cite{W2022b}`, Lemma 2.1). -/
theorem phi1_neg_sub_one_sub {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z2 : ℂ) :
    phi1 (-1) m (s - 1) τ z1 z2 0 - phi1 (-1) m s τ z1 z2 0 =
      cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        thetaMinus (s - 1) m τ (z1 + z2) := by
  have hs1 := summable_phi1Term (eps := -1) (by norm_num) hm (s - 1) hτ z1 z2 0
  have hs2 := summable_phi1Term (eps := -1) (by norm_num) hm s hτ z1 z2 0
  rw [phi1_def, phi1_def, ← hs1.tsum_sub hs2, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [phi1Term_sub_one_sub hm.ne' s hτ hz1 z2 n, thetaMinusTerm_def]
  ring

/-- Unit $s$-step for $\Phi^{(+)[m,s]\,\ast}$ (`\cite{W2022b}`, Lemma 2.1 + `\cite{W2022c}`,
Remark 2.1). -/
theorem phiAst_pos_sub_one_sub {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m (s - 1) τ z1 z2 0 - phiAst 1 m s τ z1 z2 0 =
      cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        (thetaPlus (s - 1) m τ (z1 + z2) + thetaPlus (-(s - 1)) m τ (z1 + z2)) := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have h1 := phi1_pos_sub_one_sub hm s hτ hz1 z2
  have h2 := phi1_pos_sub_one_sub hm s hτ hz2' (-z1)
  rw [show (-z2 - -z1 : ℂ) = z1 - z2 by ring,
    show (-z2 + -z1 : ℂ) = -(z1 + z2) by ring, ← thetaPlus_neg_index] at h2
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def]
  calc
    phi1 1 m (s - 1) τ z1 z2 0 + phi1 1 m (s - 1) τ (-z2) (-z1) 0 -
        (phi1 1 m s τ z1 z2 0 + phi1 1 m s τ (-z2) (-z1) 0)
      = (phi1 1 m (s - 1) τ z1 z2 0 - phi1 1 m s τ z1 z2 0) +
          (phi1 1 m (s - 1) τ (-z2) (-z1) 0 - phi1 1 m s τ (-z2) (-z1) 0) := by ring
    _ = _ := by rw [h1, h2, ← mul_add]

/-- Unit $s$-step for $\Phi^{(-)[m,s]\,\ast}$ (`\cite{W2022b}`, Lemma 2.1 + `\cite{W2022c}`,
Remark 2.1). -/
theorem phiAst_neg_sub_one_sub {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst (-1) m (s - 1) τ z1 z2 0 - phiAst (-1) m s τ z1 z2 0 =
      cexp (π * I * (s - 1) * (z1 - z2)) *
        cexp (2 * π * I * τ * (-(s - 1 : ℂ) ^ 2 / (4 * m))) *
        (thetaMinus (s - 1) m τ (z1 + z2) + thetaMinus (-(s - 1)) m τ (z1 + z2)) := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have h1 := phi1_neg_sub_one_sub hm s hτ hz1 z2
  have h2 := phi1_neg_sub_one_sub hm s hτ hz2' (-z1)
  rw [show (-z2 - -z1 : ℂ) = z1 - z2 by ring,
    show (-z2 + -z1 : ℂ) = -(z1 + z2) by ring, ← thetaMinus_neg_index] at h2
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def]
  calc
    phi1 (-1) m (s - 1) τ z1 z2 0 + phi1 (-1) m (s - 1) τ (-z2) (-z1) 0 -
        (phi1 (-1) m s τ z1 z2 0 + phi1 (-1) m s τ (-z2) (-z1) 0)
      = (phi1 (-1) m (s - 1) τ z1 z2 0 - phi1 (-1) m s τ z1 z2 0) +
          (phi1 (-1) m (s - 1) τ (-z2) (-z1) 0 - phi1 (-1) m s τ (-z2) (-z1) 0) := by ring
    _ = _ := by rw [h1, h2, ← mul_add]

/-- Telescoped $K$-step shift in $s$ for $\Phi^{(+)[m,s]\,\ast}$. -/
theorem phiAst_pos_sub_nat_sub {m : ℝ} (hm : 0 < m) (s : ℝ) (K : ℕ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m (s - K) τ z1 z2 0 - phiAst 1 m s τ z1 z2 0 =
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
        cexp (π * I * (s - k) * (z1 - z2)) *
          cexp (2 * π * I * τ * (-(s - k : ℂ) ^ 2 / (4 * m))) *
          (thetaPlus (k - s) m τ (z1 + z2) + thetaPlus (-(k - s)) m τ (z1 + z2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := phiAst_pos_sub_one_sub hm (s - K) hτ hz1 hz2
    have hsym : thetaPlus (s - K - 1) m τ (z1 + z2) + thetaPlus (-(s - K - 1)) m τ (z1 + z2) =
        thetaPlus ((K + 1 : ℤ) - s) m τ (z1 + z2) +
          thetaPlus (-((K + 1 : ℤ) - s)) m τ (z1 + z2) := by
      rw [show -((K + 1 : ℤ) - s : ℝ) = s - K - 1 by push_cast; ring,
        show ((K + 1 : ℤ) - s : ℝ) = -(s - K - 1) by push_cast; ring, add_comm]
    have hsK : s - ((K + 1 : ℕ) : ℝ) = s - K - 1 := by push_cast; ring
    have hIcc : Finset.Icc (1 : ℤ) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (K : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsK, show phiAst 1 m (s - K - 1) τ z1 z2 0 - phiAst 1 m s τ z1 z2 0 =
        (phiAst 1 m (s - K - 1) τ z1 z2 0 - phiAst 1 m (s - K) τ z1 z2 0) +
        (phiAst 1 m (s - K) τ z1 z2 0 - phiAst 1 m s τ z1 z2 0) by ring,
      hstep, ih, hsym, hIcc, Finset.sum_insert hnot]
    congr 1
    push_cast
    rw [show (s : ℂ) - ((K : ℂ) + 1) = s - K - 1 by ring]

/-- Telescoped $K$-step shift in $s$ for $\Phi^{(-)[m,s]\,\ast}$. -/
theorem phiAst_neg_sub_nat_sub {m : ℝ} (hm : 0 < m) (s : ℝ) (K : ℕ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst (-1) m (s - K) τ z1 z2 0 - phiAst (-1) m s τ z1 z2 0 =
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
        cexp (π * I * (s - k) * (z1 - z2)) *
          cexp (2 * π * I * τ * (-(s - k : ℂ) ^ 2 / (4 * m))) *
          (thetaMinus (k - s) m τ (z1 + z2) + thetaMinus (-(k - s)) m τ (z1 + z2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := phiAst_neg_sub_one_sub hm (s - K) hτ hz1 hz2
    have hsym : thetaMinus (s - K - 1) m τ (z1 + z2) + thetaMinus (-(s - K - 1)) m τ (z1 + z2) =
        thetaMinus ((K + 1 : ℤ) - s) m τ (z1 + z2) +
          thetaMinus (-((K + 1 : ℤ) - s)) m τ (z1 + z2) := by
      rw [show -((K + 1 : ℤ) - s : ℝ) = s - K - 1 by push_cast; ring,
        show ((K + 1 : ℤ) - s : ℝ) = -(s - K - 1) by push_cast; ring, add_comm]
    have hsK : s - ((K + 1 : ℕ) : ℝ) = s - K - 1 := by push_cast; ring
    have hIcc : Finset.Icc (1 : ℤ) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (K : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsK, show phiAst (-1) m (s - K - 1) τ z1 z2 0 - phiAst (-1) m s τ z1 z2 0 =
        (phiAst (-1) m (s - K - 1) τ z1 z2 0 - phiAst (-1) m (s - K) τ z1 z2 0) +
        (phiAst (-1) m (s - K) τ z1 z2 0 - phiAst (-1) m s τ z1 z2 0) by ring,
      hstep, ih, hsym, hIcc, Finset.sum_insert hnot]
    congr 1
    push_cast
    rw [show (s : ℂ) - ((K : ℂ) + 1) = s - K - 1 by ring]

/-! ### Lemma 2.2 -/

/-- **Lemma 2.2 (`+` case)** (`\label{m1:lemma:2022-917b}`, Eq. (2.2)): for $m = M/2$ with
$M \in \mathbb{N}_+$, $s \in \mathbb{R}$, and $a \in \mathbb{N}$,
$$\Phi^{(+)[m,s]\,\ast}(\tau, z_1 + a\tau, z_2 - a\tau, 0)
= e^{2\pi i m a (z_1 - z_2)} q^{m a^2} \Big\{ \Phi^{(+)[m,s]\,\ast}(\tau, z_1, z_2, 0) +
\sum_{k = 1}^{2am} e^{-\pi i (k - s)(z_1 - z_2)} q^{-\frac{1}{4m}(k-s)^2}
[\theta_{k-s, m} + \theta_{-(k-s), m}](\tau, z_1 + z_2) \Big\}.$$ -/
theorem phiAst_pos_shift_z_tau_nat {M : ℕ} (hM : 0 < M) (s : ℝ) (a : ℕ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    let m : ℝ := (M : ℝ) / 2
    phiAst 1 m s τ (z1 + a * τ) (z2 - a * τ) 0 =
      cexp (2 * π * I * m * a * (z1 - z2)) * cexp (2 * π * I * τ * (m * a ^ 2)) *
        (phiAst 1 m s τ z1 z2 0 +
          ∑ k ∈ Finset.Icc (1 : ℤ) (a * M),
            cexp (-π * I * (k - s) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((k - s : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus (k - s) m τ (z1 + z2) + thetaPlus (-(k - s)) m τ (z1 + z2))) := by
  intro m
  have hm : 0 < m := by dsimp [m]; positivity
  have h1 := phiAst_shift_z_tau (eps := 1) (Or.inl rfl) m s a τ z1 z2 0
  have h2 := phiAst_pos_sub_nat_sub hm s (a * M) hτ hz1 hz2
  have ham : 2 * ((a : ℤ) : ℝ) * m = ((a * M : ℕ) : ℝ) := by
    dsimp [m]; push_cast; ring
  rw [one_zpow, one_mul, ham] at h1
  rw [eq_add_of_sub_eq h2] at h1
  push_cast at h1 ⊢
  rw [h1]
  congr 1
  rw [add_comm (phiAst 1 m s τ z1 z2 0)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (π * I * ((s : ℂ) - k) * (z1 - z2)) = -π * I * (k - s) * (z1 - z2) by ring,
    show (-((s : ℂ) - k) ^ 2 / (4 * m)) = -((k - s : ℂ) ^ 2) / (4 * m) by ring]

/-- **Lemma 2.2 (`-` case)** (`\label{m1:lemma:2022-917b}`, Eq. (2.2)): the alternating analogue
with $(-1)^a$ and `thetaMinus`. -/
theorem phiAst_neg_shift_z_tau_nat {M : ℕ} (hM : 0 < M) (s : ℝ) (a : ℕ) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    let m : ℝ := (M : ℝ) / 2
    phiAst (-1) m s τ (z1 + a * τ) (z2 - a * τ) 0 =
      (-1 : ℂ) ^ a * cexp (2 * π * I * m * a * (z1 - z2)) *
        cexp (2 * π * I * τ * (m * a ^ 2)) *
        (phiAst (-1) m s τ z1 z2 0 +
          ∑ k ∈ Finset.Icc (1 : ℤ) (a * M),
            cexp (-π * I * (k - s) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((k - s : ℂ) ^ 2) / (4 * m))) *
              (thetaMinus (k - s) m τ (z1 + z2) + thetaMinus (-(k - s)) m τ (z1 + z2))) := by
  intro m
  have hm : 0 < m := by dsimp [m]; positivity
  have h1 := phiAst_shift_z_tau (eps := -1) (Or.inr rfl) m s a τ z1 z2 0
  have h2 := phiAst_neg_sub_nat_sub hm s (a * M) hτ hz1 hz2
  have ham : 2 * ((a : ℤ) : ℝ) * m = ((a * M : ℕ) : ℝ) := by
    dsimp [m]; push_cast; ring
  rw [ham] at h1
  rw [eq_add_of_sub_eq h2] at h1
  push_cast at h1 ⊢
  rw [h1]
  congr 1
  rw [add_comm (phiAst (-1) m s τ z1 z2 0)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (π * I * ((s : ℂ) - k) * (z1 - z2)) = -π * I * (k - s) * (z1 - z2) by ring,
    show (-((s : ℂ) - k) ^ 2 / (4 * m)) = -((k - s : ℂ) ^ 2) / (4 * m) by ring]

/-! ### Single-variable shifts $z_2 \mapsto z_2 + p\tau$ (`W2022b` Lemma 2.5 and Lemma 2.3) -/

/-- **Wakimoto II (`\cite{W2022b}`, Lemma 2.5)** for $\Phi_1$: when $mp = r \in \mathbb{Z}$,
$$\Phi_1^{(\varepsilon)[m,s]}(\tau, z_1, z_2 + p\tau, 0)
= e^{-2\pi i m p z_1} \Phi_1^{(\varepsilon)[m, s + mp]}(\tau, z_1, z_2, 0).$$ -/
theorem phi1_add_tau_mul (eps : ℂ) (m s : ℝ) (p r : ℤ) (hmpr : (r : ℝ) = m * p)
    (τ z1 z2 : ℂ) :
    phi1 eps m s τ z1 (z2 + p * τ) 0 =
      cexp (-2 * π * I * m * p * z1) * phi1 eps m (s + r) τ z1 z2 0 := by
  have hmprC : (r : ℂ) = (m : ℂ) * p := by exact_mod_cast hmpr
  rw [phi1_def, phi1_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul]
  have hexp :
      cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + (z2 + p * τ)) + s * z1)) =
        cexp (-2 * π * I * m * p * z1) *
          cexp (2 * π * I * (τ * (m * n ^ 2 + ((s + r : ℝ) : ℂ) * n) +
            m * n * (z1 + z2) + ((s + r : ℝ) : ℂ) * z1)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    rw [hmprC]
    ring
  rw [mul_div_assoc', hexp]
  ring

/-- Companion shift formula for $\Phi_2$ under $z_2 \mapsto z_2 + p\tau$ when $mp = r \in
\mathbb{Z}$: note the $\varepsilon^p$ factor (which is $1$ for $\varepsilon = 1$ or even $p$, and
$(-1)^p$ for $\varepsilon = -1$). -/
theorem phi2_add_tau_mul {eps : ℂ} (heps : eps ≠ 0) (m s : ℝ) (p r : ℤ)
    (hmpr : (r : ℝ) = m * p) (τ z1 z2 : ℂ) :
    phi2 eps m s τ z1 (z2 + p * τ) 0 =
      eps ^ p * cexp (-2 * π * I * m * p * z1) * phi2 eps m (s + r) τ z1 z2 0 := by
  have hmprC : (r : ℂ) = (m : ℂ) * p := by exact_mod_cast hmpr
  rw [phi2_def, phi2_def, phi1_def, phi1_def, ← (Equiv.addRight p).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, phi1Term_def, mul_zero, Complex.exp_zero, one_mul]
  have hpow : eps ^ (n + p) = eps ^ p * eps ^ n := by
    rw [zpow_add₀ heps]; ring
  have hden : cexp (2 * π * I * ((n + p : ℤ) * τ + -(z2 + p * τ))) =
      cexp (2 * π * I * (n * τ + -z2)) := by
    congr 2; push_cast; ring
  have hexp :
      cexp (2 * π * I * (τ * (m * (n + p : ℤ) ^ 2 + s * (n + p : ℤ)) +
          m * (n + p : ℤ) * (-(z2 + p * τ) + -z1) + s * -(z2 + p * τ))) =
        cexp (-2 * π * I * m * p * z1) *
          cexp (2 * π * I * (τ * (m * n ^ 2 + ((s + r : ℝ) : ℂ) * n) +
            m * n * (-z2 + -z1) + ((s + r : ℝ) : ℂ) * -z2)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    rw [hmprC]
    ring
  rw [hden, hpow, mul_div_assoc', hexp]
  ring

private lemma phiAst_pos_sub_of_pos_add {m : ℝ} (hm : 0 < m) (s : ℝ) (K : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) {z1 z2 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m (s + K) τ z1 z2 0 =
      phiAst 1 m s τ z1 z2 0 -
        ∑ k ∈ Finset.range K,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus (s + k) m τ (z1 + z2) + thetaPlus (-(s + k)) m τ (z1 + z2)) := by
  have h := phiAst_pos_sub_nat_sub hm (s + K) K hτ hz1 hz2
  rw [show s + (K : ℝ) - K = s by ring] at h
  have hsum_reindex :
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (π * I * ((s + K : ℝ) - k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-(((s + K : ℝ) - k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus (k - (s + K)) m τ (z1 + z2) + thetaPlus (-(k - (s + K))) m τ (z1 + z2)) =
        ∑ k ∈ Finset.range K,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus (s + k) m τ (z1 + z2) + thetaPlus (-(s + k)) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun k _ ↦ (K - k).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(K : ℤ) - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcastZ : (((K - k).toNat : ℕ) : ℤ) = (K : ℤ) - k :=
        Int.toNat_of_nonneg (a := (K : ℤ) - k) (by omega)
      have hcast : (((K - k).toNat : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := by
        exact_mod_cast hcastZ
      have hcastC : (((K - k).toNat : ℕ) : ℂ) = (K : ℂ) - (k : ℂ) := by exact_mod_cast hcastZ
      rw [hcast, hcastC]
      have hth : thetaPlus (k - (s + K)) m τ (z1 + z2) +
          thetaPlus (-(k - (s + K))) m τ (z1 + z2) =
          thetaPlus (s + (K - k)) m τ (z1 + z2) +
            thetaPlus (-(s + (K - k))) m τ (z1 + z2) := by
        rw [show -(k - (s + (K : ℝ))) = s + (K - k) by ring,
          show (k : ℝ) - (s + (K : ℝ)) = -(s + (K - k)) by ring, add_comm]
      rw [hth]
      congr 2
      · congr 1; push_cast; ring
      · congr 2; push_cast; ring
  rw [hsum_reindex] at h
  calc
    phiAst 1 m (s + K) τ z1 z2 0
      = phiAst 1 m s τ z1 z2 0 - (phiAst 1 m s τ z1 z2 0 - phiAst 1 m (s + K) τ z1 z2 0) := by
          ring
    _ = _ := by rw [h]

private lemma phiAst_neg_sub_of_pos_add {m : ℝ} (hm : 0 < m) (s : ℝ) (K : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) {z1 z2 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst (-1) m (s + K) τ z1 z2 0 =
      phiAst (-1) m s τ z1 z2 0 -
        ∑ k ∈ Finset.range K,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaMinus (s + k) m τ (z1 + z2) + thetaMinus (-(s + k)) m τ (z1 + z2)) := by
  have h := phiAst_neg_sub_nat_sub hm (s + K) K hτ hz1 hz2
  rw [show s + (K : ℝ) - K = s by ring] at h
  have hsum_reindex :
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (π * I * ((s + K : ℝ) - k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-(((s + K : ℝ) - k : ℂ) ^ 2) / (4 * m))) *
            (thetaMinus (k - (s + K)) m τ (z1 + z2) + thetaMinus (-(k - (s + K))) m τ (z1 + z2)) =
        ∑ k ∈ Finset.range K,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaMinus (s + k) m τ (z1 + z2) + thetaMinus (-(s + k)) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun k _ ↦ (K - k).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(K : ℤ) - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcastZ : (((K - k).toNat : ℕ) : ℤ) = (K : ℤ) - k :=
        Int.toNat_of_nonneg (a := (K : ℤ) - k) (by omega)
      have hcast : (((K - k).toNat : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := by
        exact_mod_cast hcastZ
      have hcastC : (((K - k).toNat : ℕ) : ℂ) = (K : ℂ) - (k : ℂ) := by exact_mod_cast hcastZ
      rw [hcast, hcastC]
      have hth : thetaMinus (k - (s + K)) m τ (z1 + z2) +
          thetaMinus (-(k - (s + K))) m τ (z1 + z2) =
          thetaMinus (s + (K - k)) m τ (z1 + z2) +
            thetaMinus (-(s + (K - k))) m τ (z1 + z2) := by
        rw [show -(k - (s + (K : ℝ))) = s + (K - k) by ring,
          show (k : ℝ) - (s + (K : ℝ)) = -(s + (K - k)) by ring, add_comm]
      rw [hth]
      congr 2
      · congr 1; push_cast; ring
      · congr 2; push_cast; ring
  rw [hsum_reindex] at h
  calc
    phiAst (-1) m (s + K) τ z1 z2 0
      = phiAst (-1) m s τ z1 z2 0 - (phiAst (-1) m s τ z1 z2 0 - phiAst (-1) m (s + K) τ z1 z2 0) :=
          by ring
    _ = _ := by rw [h]

/-- **Lemma 2.3 (`+` case, $p \ge 0$)**: for $m > 0$,
$s \in \mathbb{R}$, and $p \in \mathbb{Z}_{\ge 0}$ with $mp = r \in \mathbb{Z}$,
$$\Phi^{(+)[m,s]\,\ast}(\tau, z_1, z_2 + p\tau, 0) =
e^{-2\pi i m p z_1} \Phi^{(+)[m,s]\,\ast}(\tau, z_1, z_2, 0) -
e^{-2\pi i m p z_1} \sum_{k=0}^{mp-1} e^{\pi i (s+k)(z_1-z_2)} q^{-\frac{(s+k)^2}{4m}}
[\theta_{s+k, m} + \theta_{-(s+k), m}](\tau, z_1 + z_2).$$ -/
theorem phiAst_pos_add_tau_mul_nonneg {m : ℝ} (hm : 0 < m) (s : ℝ) {p : ℤ} (hp : 0 ≤ p)
    (r : ℤ) (hmpr : (r : ℝ) = m * p) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m s τ z1 (z2 + p * τ) 0 =
      cexp (-2 * π * I * m * p * z1) * phiAst 1 m s τ z1 z2 0 -
        cexp (-2 * π * I * m * p * z1) *
          ∑ k ∈ Finset.range r.toNat,
            cexp (π * I * (s + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus (s + k) m τ (z1 + z2) + thetaPlus (-(s + k)) m τ (z1 + z2)) := by
  have hr_nn : 0 ≤ r := by
    have : (0 : ℝ) ≤ r := by rw [hmpr]; exact mul_nonneg hm.le (by exact_mod_cast hp)
    exact_mod_cast this
  rw [phiAst_def, phi1_add_tau_mul 1 m s p r hmpr, phi2_add_tau_mul one_ne_zero m s p r hmpr,
    one_zpow, one_mul, ← mul_add, ← phiAst_def,
    show (r : ℝ) = (r.toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hr_nn).symm,
    phiAst_pos_sub_of_pos_add hm s r.toNat hτ hz1 hz2, mul_sub]

/-- **Lemma 2.3 (`+` case, $p < 0$)**: for $m > 0$,
$s \in \mathbb{R}$, and $p \in \mathbb{Z}_{< 0}$ with $mp = r \in \mathbb{Z}$,
$$\Phi^{(+)[m,s]\,\ast}(\tau, z_1, z_2 + p\tau, 0) =
e^{-2\pi i m p z_1} \Phi^{(+)[m,s]\,\ast}(\tau, z_1, z_2, 0) +
e^{-2\pi i m p z_1} \sum_{k=mp}^{-1} e^{\pi i (s+k)(z_1-z_2)} q^{-\frac{(s+k)^2}{4m}}
[\theta_{s+k, m} + \theta_{-(s+k), m}](\tau, z_1 + z_2).$$ -/
theorem phiAst_pos_add_tau_mul_neg {m : ℝ} (hm : 0 < m) (s : ℝ) {p : ℤ} (hp : p < 0)
    (r : ℤ) (hmpr : (r : ℝ) = m * p) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m s τ z1 (z2 + p * τ) 0 =
      cexp (-2 * π * I * m * p * z1) * phiAst 1 m s τ z1 z2 0 +
        cexp (-2 * π * I * m * p * z1) *
          ∑ k ∈ Finset.Ico r 0,
            cexp (π * I * (s + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus (s + k) m τ (z1 + z2) + thetaPlus (-(s + k)) m τ (z1 + z2)) := by
  have hr_neg : r < 0 := by
    have : (r : ℝ) < 0 := by rw [hmpr]; exact mul_neg_of_pos_of_neg hm (by exact_mod_cast hp)
    exact_mod_cast this
  let K : ℕ := (-r).toNat
  have hK : (K : ℝ) = -(r : ℝ) := by
    dsimp [K]
    exact_mod_cast Int.toNat_of_nonneg (a := -r) (by omega)
  have hsub := phiAst_pos_sub_nat_sub hm s K hτ hz1 hz2
  have hsr : s + (r : ℝ) = s - K := by rw [hK]; ring
  have hsum_reindex :
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (π * I * (s - k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-(s - k : ℂ) ^ 2 / (4 * m))) *
            (thetaPlus (k - s) m τ (z1 + z2) + thetaPlus (-(k - s)) m τ (z1 + z2)) =
        ∑ k ∈ Finset.Ico r 0,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus (s + k) m τ (z1 + z2) + thetaPlus (-(s + k)) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ heq; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg k⟩
    · intro k _
      have hth : thetaPlus (k - s) m τ (z1 + z2) + thetaPlus (-(k - s)) m τ (z1 + z2) =
          thetaPlus (s + (-k : ℤ)) m τ (z1 + z2) + thetaPlus (-(s + (-k : ℤ))) m τ (z1 + z2) := by
        rw [show -(k - s : ℝ) = s + ((-k : ℤ) : ℝ) by push_cast; ring,
          show (k : ℝ) - s = -(s + ((-k : ℤ) : ℝ)) by push_cast; ring, add_comm]
      rw [hth]
      congr 2
      · congr 1; push_cast; ring
      · congr 2; push_cast; ring
  rw [hsum_reindex] at hsub
  rw [phiAst_def, phi1_add_tau_mul 1 m s p r hmpr, phi2_add_tau_mul one_ne_zero m s p r hmpr,
    one_zpow, one_mul, ← mul_add, ← phiAst_def, hsr, eq_add_of_sub_eq hsub, mul_add, add_comm]

/-- **Lemma 2.3 (repaired `-` case, even $p \ge 0$)**: for even
$p \ge 0$ with $mp = r \in \mathbb{Z}$, $(-1)^p = 1$ on $\Phi_2$ and the stated formula holds. -/
theorem phiAst_neg_add_tau_mul_nonneg {m : ℝ} (hm : 0 < m) (s : ℝ) {p : ℤ} (hp : 0 ≤ p)
    (hpe : Even p) (r : ℤ) (hmpr : (r : ℝ) = m * p) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst (-1) m s τ z1 (z2 + p * τ) 0 =
      cexp (-2 * π * I * m * p * z1) * phiAst (-1) m s τ z1 z2 0 -
        cexp (-2 * π * I * m * p * z1) *
          ∑ k ∈ Finset.range r.toNat,
            cexp (π * I * (s + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
              (thetaMinus (s + k) m τ (z1 + z2) + thetaMinus (-(s + k)) m τ (z1 + z2)) := by
  have hr_nn : 0 ≤ r := by
    have : (0 : ℝ) ≤ r := by rw [hmpr]; exact mul_nonneg hm.le (by exact_mod_cast hp)
    exact_mod_cast this
  have hpow : (-1 : ℂ) ^ p = 1 := hpe.neg_one_zpow (α := ℂ)
  rw [phiAst_def, phi1_add_tau_mul (-1) m s p r hmpr,
    phi2_add_tau_mul (by norm_num : (-1 : ℂ) ≠ 0) m s p r hmpr, hpow, one_mul, ← mul_add,
    ← phiAst_def, show (r : ℝ) = (r.toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hr_nn).symm,
    phiAst_neg_sub_of_pos_add hm s r.toNat hτ hz1 hz2, mul_sub]

/-- **Lemma 2.3 (repaired `-` case, even $p < 0$)**. -/
theorem phiAst_neg_add_tau_mul_neg {m : ℝ} (hm : 0 < m) (s : ℝ) {p : ℤ} (hp : p < 0)
    (hpe : Even p) (r : ℤ) (hmpr : (r : ℝ) = m * p) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst (-1) m s τ z1 (z2 + p * τ) 0 =
      cexp (-2 * π * I * m * p * z1) * phiAst (-1) m s τ z1 z2 0 +
        cexp (-2 * π * I * m * p * z1) *
          ∑ k ∈ Finset.Ico r 0,
            cexp (π * I * (s + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
              (thetaMinus (s + k) m τ (z1 + z2) + thetaMinus (-(s + k)) m τ (z1 + z2)) := by
  have hr_neg : r < 0 := by
    have : (r : ℝ) < 0 := by rw [hmpr]; exact mul_neg_of_pos_of_neg hm (by exact_mod_cast hp)
    exact_mod_cast this
  let K : ℕ := (-r).toNat
  have hK : (K : ℝ) = -(r : ℝ) := by
    dsimp [K]
    exact_mod_cast Int.toNat_of_nonneg (a := -r) (by omega)
  have hsub := phiAst_neg_sub_nat_sub hm s K hτ hz1 hz2
  have hsr : s + (r : ℝ) = s - K := by rw [hK]; ring
  have hpow : (-1 : ℂ) ^ p = 1 := hpe.neg_one_zpow (α := ℂ)
  have hsum_reindex :
      ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (π * I * (s - k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-(s - k : ℂ) ^ 2 / (4 * m))) *
            (thetaMinus (k - s) m τ (z1 + z2) + thetaMinus (-(k - s)) m τ (z1 + z2)) =
        ∑ k ∈ Finset.Ico r 0,
          cexp (π * I * (s + k) * (z1 - z2)) *
            cexp (2 * π * I * τ * (-((s + k : ℂ) ^ 2) / (4 * m))) *
            (thetaMinus (s + k) m τ (z1 + z2) + thetaMinus (-(s + k)) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ heq; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg k⟩
    · intro k _
      have hth : thetaMinus (k - s) m τ (z1 + z2) + thetaMinus (-(k - s)) m τ (z1 + z2) =
          thetaMinus (s + (-k : ℤ)) m τ (z1 + z2) +
            thetaMinus (-(s + (-k : ℤ))) m τ (z1 + z2) := by
        rw [show -(k - s : ℝ) = s + ((-k : ℤ) : ℝ) by push_cast; ring,
          show (k : ℝ) - s = -(s + ((-k : ℤ) : ℝ)) by push_cast; ring, add_comm]
      rw [hth]
      congr 2
      · congr 1; push_cast; ring
      · congr 2; push_cast; ring
  rw [hsum_reindex] at hsub
  rw [phiAst_def, phi1_add_tau_mul (-1) m s p r hmpr,
    phi2_add_tau_mul (by norm_num : (-1 : ℂ) ≠ 0) m s p r hmpr, hpow, one_mul, ← mul_add,
    ← phiAst_def, hsr, eq_add_of_sub_eq hsub, mul_add, add_comm]

end Papers.arxiv_2210_02280
