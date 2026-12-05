module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Ma, Ronghui Wu, "On a sum involving
   general arithmetic functions and the integral part function", arXiv:2205.08773,
   https://arxiv.org/abs/2205.08773. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08773.Defs
public import PaperLib.NumberTheory.ExponentialSum.Monomial.TrilinearMonomialSum
public import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth

/-!
# Auxiliary Lemmas for Ma--Wu (arXiv:2205.08773)

This module formalizes Section 2 of Jing Ma and Ronghui Wu, *On a sum involving general arithmetic
functions and the integral part function* (arXiv:2205.08773), under standard Lean axioms:

* `vaalerWeight_formula`, `vaalerError_eq_trigSum`, `lemma_2_1_vaaler`: Vaaler's trigonometric
  polynomial approximation of the sawtooth function $\psi(x) = \{x\} - 1/2$ (Lemma 2.1).
* `lemma_2_2_trilinear_of_le_half`, `lemma_2_2_trilinear_of_one_le`: repaired versions of the
  trilinear monomial exponential sum estimate (Lemma 2.2).
* `lemma_2_2_counterexample_small_X_large_eps`, `lemma_2_2_counterexample_swapped_subscripts`:
  counterexamples establishing the necessity of both repairs to the literal text of Lemma 2.2.
* `lemma_2_2_nonvacuous`: non-degenerate witness inhabiting all hypotheses of Lemma 2.2.
-/

public section

namespace Papers.arxiv_2205_08773

/-! ### Vaaler's approximation of the sawtooth function -/

/-- Closed-form cotangent formula for Vaaler's weight $\Phi(t)$ at nonzero real arguments. -/
theorem vaalerWeight_formula {t : ℝ} (ht : t ≠ 0) :
    CircleMethod.vaalerWeight t =
      Real.pi * t * (1 - |t|) * Real.cot (Real.pi * t) + |t| :=
  CircleMethod.vaalerWeight_eq_cot_of_ne_zero ht

/-- Trigonometric-polynomial expansion of Vaaler's error majorant. -/
theorem vaalerError_eq_trigSum (H : ℕ) (x : ℝ) :
    (CircleMethod.vaalerError H x : ℂ) =
      (2 * (H : ℂ) + 2)⁻¹ *
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((1 - |(h : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  rw [CircleMethod.vaalerError_coe_eq_sum]
  congr 2
  ring

/-- Vaaler's approximation of $\psi(x) = \{x\} - 1/2$ by a trigonometric polynomial of degree $H$,
with its nonnegative trigonometric-polynomial error majorant (for all $x \in \mathbb{R}$ and
$H \in \mathbb{N}$, in particular $x \ge 1$ and $H \ge 1$). -/
theorem lemma_2_1_vaaler (x : ℝ) (H : ℕ) :
    ∃ R : ℝ,
      (CircleMethod.sawtooth x : ℂ) =
        -(∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
          (CircleMethod.vaalerWeight ((h : ℝ) / ((H : ℝ) + 1)) : ℂ) *
            (CircleMethod.stdExp ((h : ℝ) * x) /
              (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)))) + (R : ℂ) ∧
      |R| ≤ CircleMethod.vaalerError H x ∧
      (CircleMethod.vaalerError H x : ℂ) =
        (2 * (H : ℂ) + 2)⁻¹ *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((1 - |(h : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  refine ⟨CircleMethod.sawtooth x - CircleMethod.vaalerSawtooth H x, ?_, ?_,
    vaalerError_eq_trigSum H x⟩
  · have hsplit :
        (CircleMethod.sawtooth x : ℂ) =
          (CircleMethod.vaalerSawtooth H x : ℂ) +
            ((CircleMethod.sawtooth x - CircleMethod.vaalerSawtooth H x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsplit, CircleMethod.vaalerSawtooth_coe_eq_neg_sum]
    congr 2
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  · rw [abs_sub_comm]
    exact CircleMethod.abs_vaalerSawtooth_sub_sawtooth_le H x

/-! ### Trilinear monomial exponential sum estimates -/

/-- Repaired trilinear monomial exponential sum bound for arbitrary $X > 0$ and
$0 < \varepsilon \le 1/2$, with weights $a(h, n)$ and $b(m)$ matching the sum definition. -/
theorem lemma_2_2_trilinear_of_le_half
    {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → 0 ≤ δ → δ ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖CircleMethod.trilinearMonomialSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
  obtain ⟨C, hC, hbd⟩ :=
    CircleMethod.exists_norm_trilinearMonomialSum_le_of_le_half hα hβ hγ hpair hε hε_half
  refine ⟨C, hC, fun {X H M N δ a b} hX hH hM hN hH_le hδ0 hδ ha hb ↦ ?_⟩
  exact hbd hX hH hM hN hH_le (by rwa [abs_of_nonneg hδ0]) ha hb

/-- Repaired trilinear monomial exponential sum bound for $X \ge 1$ and arbitrary
$\varepsilon > 0$, with weights $a(h, n)$ and $b(m)$ matching the sum definition. -/
theorem lemma_2_2_trilinear_of_one_le
    {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → 0 ≤ δ → δ ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖CircleMethod.trilinearMonomialSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
  obtain ⟨C, hC, hbd⟩ :=
    CircleMethod.exists_norm_trilinearMonomialSum_le hα hβ hγ hpair hε
  refine ⟨C, hC, fun {X H M N δ a b} hX hH hM hN hH_le hδ0 hδ ha hb ↦ ?_⟩
  exact hbd hX hH hM hN hH_le (by rwa [abs_of_nonneg hδ0]) ha hb

/-! ### Counterexamples to the two literal typos in the trilinear bound -/

private theorem nat_floor_two_mul_cast (k : ℕ) : ⌊(2 : ℝ) * (k : ℝ)⌋₊ = 2 * k := by
  have h : (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
  rw [h, Nat.floor_natCast]

private theorem rpow_twelve_mul {r : ℝ} (hr : 0 ≤ r) (e : ℝ) :
    (r ^ (12 : ℕ)) ^ e = r ^ (12 * e) := by
  rw [← Real.rpow_natCast r 12, ← Real.rpow_mul hr]
  norm_cast

/-- Without restricting to either $\varepsilon \le 1/2$ or $X \ge 1$, the trilinear bound fails as
$X \to 0^+$: at $\alpha = \beta = \gamma = 1$, $(\kappa, \lambda) = (1/2, 1/2)$, $\varepsilon = 1$,
and $H = M = N = 1$, the sum has norm $1$ while the right-hand side is $O(X^{1/2})$. -/
theorem lemma_2_2_counterexample_small_X_large_eps :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ ((1 : ℝ) - 1) * M ^ (1 : ℝ) → 0 ≤ δ → δ ≤ (1 : ℝ)⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖CircleMethod.trilinearMonomialSum 1 1 1 X H M N δ a b‖ ≤
          C * ((X ^ ((1 : ℝ) / 2) * H ^ (2 + (1 : ℝ) / 2) *
            M ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
            N ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ (1 : ℝ) := by
  rintro ⟨C, hC, hbd⟩
  let K : ℝ := max 1 (5 * C)
  have hK1 : 1 ≤ K := le_max_left 1 (5 * C)
  have hK_ge : 5 * C ≤ K := le_max_right 1 (5 * C)
  have hK_pos : 0 < K := by linarith
  let X : ℝ := (K ^ 2)⁻¹
  have hX_pos : 0 < X := by positivity
  have hsum_norm :
      ‖CircleMethod.trilinearMonomialSum 1 1 1 X 1 1 1 0
        (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ))‖ = 1 := by
    rw [CircleMethod.trilinearMonomialSum_def]
    have h1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    have h2 : ⌊(2 : ℝ) * 1⌋₊ = 2 := by norm_num
    have hIoc : Finset.Ioc 1 2 = ({2} : Finset ℕ) := by decide
    rw [h1, h2, hIoc]
    simp [CircleMethod.norm_stdExp]
  have hspec :=
    hbd (X := X) (H := 1) (M := 1) (N := 1) (δ := 0)
      (a := fun _ _ ↦ (1 : ℂ)) (b := fun _ ↦ (1 : ℂ))
      hX_pos le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
      (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
  rw [hsum_norm] at hspec
  have hsqrt : X ^ ((1 : ℝ) / 2) = K⁻¹ := by
    dsimp [X]
    rw [← inv_pow, ← Real.rpow_natCast K⁻¹ 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hinv_sqrt : X ^ (-(1 : ℝ) / 2) = K := by
    have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg hX_pos.le, hsqrt, inv_inv]
  have hterm1 :
      (X ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ (2 + (1 : ℝ) / 2) *
        (1 : ℝ) ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
        (1 : ℝ) ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) ≤ 1 := by
    simp only [Real.one_rpow, mul_one]
    exact Real.rpow_le_one (by positivity) (by rw [hsqrt]; exact inv_le_one_of_one_le₀ hK1)
      (by norm_num)
  have hones :
      (1 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 2) * 1 = 1 ∧
      (1 : ℝ) ^ ((1 : ℝ) / 2) * 1 * (1 : ℝ) ^ ((1 : ℝ) / 2) = 1 ∧
      X ^ (-(1 : ℝ) / 2) * 1 * 1 * 1 = K ∧
      X ^ (1 : ℝ) = (K ^ 2)⁻¹ := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · simp [hinv_sqrt]
    · simp [X]
  rcases hones with ⟨ho1, ho2, ho3, ho4⟩
  rw [ho1, ho2, ho3, ho4] at hspec
  have hbracket :
      (X ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ (2 + (1 : ℝ) / 2) *
        (1 : ℝ) ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
        (1 : ℝ) ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) +
        1 + 1 + K ≤ 4 * K := by
    linarith
  have hle : (1 : ℝ) ≤ C * (4 * K) * (K ^ 2)⁻¹ := by
    calc (1 : ℝ)
        ≤ C * ((X ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ (2 + (1 : ℝ) / 2) *
            (1 : ℝ) ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
            (1 : ℝ) ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) +
            1 + 1 + K) * (K ^ 2)⁻¹ := hspec
      _ ≤ C * (4 * K) * (K ^ 2)⁻¹ := by
          gcongr
  have hrhs_lt : C * (4 * K) * (K ^ 2)⁻¹ < 1 := by
    have heq : C * (4 * K) * (K ^ 2)⁻¹ = (4 * C) / K := by
      field_simp [hK_pos.ne']
    rw [heq, div_lt_one hK_pos]
    linarith
  linarith

/-- If the weights in the trilinear sum were paired as $a(h, m) b(n)$ instead of $a(h, n) b(m)$,
then no uniform constant $C > 0$ can exist even for $X \ge 1$, $\varepsilon = 1/12$,
$\alpha = \beta = \gamma = 1$, $(\kappa, \lambda) = (1/2, 1/2)$, and $\delta = 0$. -/
theorem lemma_2_2_counterexample_swapped_subscripts :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ ((1 : ℝ) - 1) * M ^ (1 : ℝ) → 0 ≤ δ → δ ≤ ((1 : ℝ) / 12)⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a h m‖ ≤ 1) →
        (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ ≤ 1) →
        ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊,
          ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              a h m * b n *
                CircleMethod.stdExp (X * (M ^ (1 : ℝ) * N ^ (1 : ℝ) / H ^ (1 : ℝ)) *
                  ((h : ℝ) ^ (1 : ℝ) /
                    ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + δ)))‖ ≤
          C * ((X ^ ((1 : ℝ) / 2) * H ^ (2 + (1 : ℝ) / 2) *
            M ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
            N ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ((1 : ℝ) / 12) := by
  rintro ⟨C, hC, hbd⟩
  let rNat : ℕ := ⌈4 * C⌉₊ + 1
  let r : ℝ := (rNat : ℝ)
  have hr1 : 1 ≤ r := by
    dsimp [r, rNat]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hr_pos : 0 < r := by linarith
  have h4C_lt_r : 4 * C < r := by
    have hceil : 4 * C ≤ (⌈4 * C⌉₊ : ℝ) := Nat.le_ceil (4 * C)
    dsimp [r, rNat]
    push_cast
    linarith
  let k : ℕ := rNat ^ 12
  let t : ℝ := (k : ℝ)
  have ht_eq : t = r ^ (12 : ℕ) := by
    dsimp [t, k, r]
    push_cast
    rfl
  have ht1 : 1 ≤ t := by
    rw [ht_eq]
    exact one_le_pow₀ hr1
  let a : ℕ → ℕ → ℂ := fun h m ↦
    CircleMethod.stdExp (-(t * (t ^ (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) / t ^ (1 : ℝ)) *
      ((h : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) + 0))))
  let b : ℕ → ℂ := fun _ ↦ 1
  have hspec :=
    hbd (X := t) (H := t) (M := t) (N := 1) (δ := 0) (a := a) (b := b)
      ht1 ht1 ht1 le_rfl (by simp) le_rfl (by norm_num)
      (fun h _ m _ ↦ by dsimp [a]; rw [CircleMethod.norm_stdExp])
      (fun _ _ ↦ by simp [b])
  have hsum_eq :
      ‖∑ h ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊,
        ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊,
          ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊2 * (1 : ℝ)⌋₊,
            a h m * b n *
              CircleMethod.stdExp (t * (t ^ (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) / t ^ (1 : ℝ)) *
                ((h : ℝ) ^ (1 : ℝ) /
                  ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + 0)))‖ =
        r ^ (24 : ℕ) := by
    have hN1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    have hN2 : ⌊2 * (1 : ℝ)⌋₊ = 2 := by norm_num
    have hIocN : Finset.Ioc 1 2 = ({2} : Finset ℕ) := by decide
    have htk : ⌊t⌋₊ = k := Nat.floor_natCast k
    have h2tk : ⌊2 * t⌋₊ = 2 * k := nat_floor_two_mul_cast k
    rw [hN1, hN2, hIocN, htk, h2tk]
    have hinner :
        ∀ h m : ℕ,
          a h m * b 2 *
            CircleMethod.stdExp (t * (t ^ (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) / t ^ (1 : ℝ)) *
              ((h : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) + 0))) = 1 := by
      intro h m
      dsimp [a, b]
      rw [mul_one, ← CircleMethod.stdExp_add, neg_add_cancel, CircleMethod.stdExp_zero]
    simp only [Finset.sum_singleton, Nat.cast_ofNat, hinner, Finset.sum_const, nsmul_eq_mul,
      mul_one, Nat.card_Ioc]
    have hsub : 2 * k - k = k := by omega
    rw [hsub, norm_mul, Complex.norm_natCast]
    change t * t = r ^ (24 : ℕ)
    rw [ht_eq]
    ring
  rw [hsum_eq] at hspec
  have hpow_half : t ^ ((1 : ℝ) / 2) = r ^ (6 : ℕ) := by
    rw [ht_eq, rpow_twelve_mul hr_pos.le, ← Real.rpow_natCast r 6]
    norm_num
  have hpow_neg_half : t ^ (-(1 : ℝ) / 2) = r ^ (-6 : ℝ) := by
    rw [ht_eq, rpow_twelve_mul hr_pos.le]
    norm_num
  have hpow_52 : t ^ (2 + (1 : ℝ) / 2) = r ^ (30 : ℕ) := by
    rw [ht_eq, rpow_twelve_mul hr_pos.le, ← Real.rpow_natCast r 30]
    norm_num
  have hpow_2 : t ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) = r ^ (24 : ℕ) := by
    rw [ht_eq, rpow_twelve_mul hr_pos.le, ← Real.rpow_natCast r 24]
    norm_num
  have hpow_12 : t ^ ((1 : ℝ) / 12) = r := by
    rw [ht_eq, rpow_twelve_mul hr_pos.le]
    have hexp : (12 : ℝ) * ((1 : ℝ) / 12) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hT1 :
      (t ^ ((1 : ℝ) / 2) * t ^ (2 + (1 : ℝ) / 2) *
        t ^ (1 + (1 : ℝ) / 2 + (1 : ℝ) / 2) *
        (1 : ℝ) ^ (2 + (1 : ℝ) / 2)) ^ ((2 + 2 * ((1 : ℝ) / 2))⁻¹) = r ^ (20 : ℕ) := by
    rw [hpow_half, hpow_52, hpow_2, Real.one_rpow, mul_one]
    have hcomb : r ^ (6 : ℕ) * r ^ (30 : ℕ) * r ^ (24 : ℕ) = r ^ (60 : ℕ) := by ring
    rw [hcomb, ← Real.rpow_natCast r 60, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 20]
    norm_num
  have hT2 : t * t ^ ((1 : ℝ) / 2) * 1 = r ^ (18 : ℕ) := by
    rw [hpow_half, ht_eq]
    ring
  have hT3 : t ^ ((1 : ℝ) / 2) * t * (1 : ℝ) ^ ((1 : ℝ) / 2) = r ^ (18 : ℕ) := by
    rw [hpow_half, ht_eq, Real.one_rpow]
    ring
  have hT4 : t ^ (-(1 : ℝ) / 2) * t * t * 1 = r ^ (18 : ℕ) := by
    rw [hpow_neg_half, ht_eq, mul_one, ← Real.rpow_natCast r 12,
      ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_natCast r 18]
    norm_num
  rw [hT1, hT2, hT3, hT4, hpow_12] at hspec
  have hr18_le : r ^ (18 : ℕ) ≤ r ^ (20 : ℕ) := pow_le_pow_right₀ hr1 (by norm_num)
  have hbound : r ^ (24 : ℕ) ≤ 4 * C * r ^ (21 : ℕ) := by
    calc r ^ (24 : ℕ)
        ≤ C * (r ^ (20 : ℕ) + r ^ (18 : ℕ) + r ^ (18 : ℕ) + r ^ (18 : ℕ)) * r := hspec
      _ ≤ C * (r ^ (20 : ℕ) + r ^ (20 : ℕ) + r ^ (20 : ℕ) + r ^ (20 : ℕ)) * r := by
          gcongr
      _ = 4 * C * r ^ (21 : ℕ) := by ring
  have hlt : 4 * C * r ^ (21 : ℕ) < r ^ (22 : ℕ) := by
    calc 4 * C * r ^ (21 : ℕ)
        < r * r ^ (21 : ℕ) := by gcongr
      _ = r ^ (22 : ℕ) := by ring
  have hr22_le : r ^ (22 : ℕ) ≤ r ^ (24 : ℕ) := pow_le_pow_right₀ hr1 (by norm_num)
  linarith

/-! ### Non-vacuity witness -/

/-- Non-degenerate witness showing that the hypotheses of `lemma_2_2_trilinear_of_le_half` and
`lemma_2_2_trilinear_of_one_le` are jointly satisfiable. -/
theorem lemma_2_2_nonvacuous :
    ∃ (α β γ κ lam ε X H M N δ : ℝ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧
      CircleMethod.IsFiniteJetExponentPair κ lam ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧
      0 < X ∧ 1 ≤ X ∧ 1 ≤ H ∧ 1 ≤ M ∧ 1 ≤ N ∧
      H ≤ N ^ (γ - 1) * M ^ β ∧ 0 ≤ δ ∧ δ ≤ ε⁻¹ ∧
      (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) ∧
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) := by
  refine ⟨1, 1, 1, 1 / 2, 1 / 2, 1 / 2, 2, 2, 2, 2, 1,
    fun _ _ ↦ (1 : ℂ), fun _ ↦ (1 : ℂ), ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num,
    CircleMethod.isFiniteJetExponentPair_half_half,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end Papers.arxiv_2205_08773
