module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.CoherentFeedback

/-!
# Hybrid Spin-Laser-Membrane Delayed Coherent Feedback (Subsection 8.2)

Subsection 8.2 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, formalized under standard Lean axioms: general $\alpha \in \mathbb{C}$
spin-laser Heisenberg Lindblad drifts, delayed atom-membrane feedback elimination
(`apr3-7`–`apr3-17`), Remark 8.2 zero-delay consistency (`apr14-1`–`apr14-7`), and counterexamples
for the Subsection 8.2 source discrepancies.

## Main declarations & Source correspondence
- Sec 8.2 (`apr3-3`–`apr3-17`, Remark 8.2 `apr14-1`–`apr14-3`, `apr14-7`, L3099–3501):
  `spinLaserLindbladDrift`, `spinLaserCascade_lindbladDrifts_gen`,
  `spinLaserCascade_noise_quadrature_eq`, `sec82_apr3_9_repaired`, `sec82_apr3_122_repaired`,
  `sec82_apr3_14_15_phaseShift`, `sec82_apr3_16_repaired`, `sec82_apr3_17_elimination`,
  `sec82_remark82_zeroDelay_consistency`.
- Sec 8.2 errata (L3184, 3241–3305, 3404–3462): `spinLaserCascade_H_alpha_I_ne`,
  `sec82_cascade_sqrt2_counterexample`, `sec82_apr3_122_counterexample`,
  `sec82_apr3_17_counterexample`.
-/

public section
namespace Papers.arxiv_2205_04080
open Matrix
open scoped InnerProductSpace Matrix ComplexOrder

section LocalHelpers

private lemma matrix_of_coe' {m n α : Type*} (M : Matrix m n α) (i : m) (j : n) :
    Matrix.of (M : m → n → α) i j = M i j := rfl
private lemma matAct_apply' {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (X : Matrix r c ℂ) (v : c → M) (i : r) : matAct X v i = ∑ j : c, X i j • v j := rfl

end LocalHelpers

/-! ### Subsection 8.2: Spin-Laser Heisenberg QSDE, Delayed Loop & Remark 8.2 -/

section Sec82HeisenbergAndDelay

/-- Multi-channel Heisenberg Lindblad drift superoperator
$\mathcal{L}_{\mathbf{L}, \mathbf{H}}(\mathbf{X}) = -\imath[\mathbf{X}, \mathbf{H}] +
\frac{1}{2}\sum_k (\mathbf{L}_k^\ast [\mathbf{X}, \mathbf{L}_k] + [\mathbf{L}_k^\ast,
\mathbf{X}] \mathbf{L}_k)$ over any complex $\ast$-algebra `A`. -/
noncomputable def spinLaserLindbladDrift {A κ : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Fintype κ] (L : κ → A) (H X : A) : A :=
  -Complex.I • (X * H - H * X) +
    (1 / 2 : ℂ) • ∑ k : κ,
      (star (L k) * (X * L k - L k * X) + (star (L k) * X - X * star (L k)) * L k)

/-- Definition lemma for `spinLaserLindbladDrift`. -/
theorem spinLaserLindbladDrift_def {A κ : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Fintype κ] (L : κ → A) (H X : A) :
    spinLaserLindbladDrift L H X =
      -Complex.I • (X * H - H * X) +
        (1 / 2 : ℂ) • ∑ k : κ,
          (star (L k) * (X * L k - L k * X) + (star (L k) * X - X * star (L k)) * L k) := by rfl

section SpinLaserAlgebra

private lemma comm_sq_right {A : Type*} [Ring A] [Algebra ℂ A] {x y : A}
    (hxy : x * y - y * x = Complex.I • (1 : A)) :
    x * (y * y) - (y * y) * x = (2 * Complex.I) • y := by
  have h1 : x * (y * y) - (y * y) * x = (x * y - y * x) * y + y * (x * y - y * x) := by
    noncomm_ring
  rw [h1, hxy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, ← two_smul ℂ,
    smul_smul]
private lemma comm_sq_left {A : Type*} [Ring A] [Algebra ℂ A] {x y : A}
    (hxy : y * x - x * y = Complex.I • (1 : A)) :
    x * (y * y) - (y * y) * x = -(2 * Complex.I) • y := by
  have hyx : x * y - y * x = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hxy
  have h1 : x * (y * y) - (y * y) * x = (x * y - y * x) * y + y * (x * y - y * x) := by
    noncomm_ring
  rw [h1, hyx, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, ← two_smul ℂ,
    smul_smul]; simp
private lemma comm_mul_lr {A : Type*} [Ring A] [Algebra ℂ A] {x a b : A} {ca cb : ℂ}
    (hxa : x * a - a * x = ca • (1 : A)) (hxb : x * b - b * x = cb • (1 : A)) :
    x * (a * b) - (a * b) * x = ca • b + cb • a := by
  have h1 : x * (a * b) - (a * b) * x = (x * a - a * x) * b + a * (x * b - b * x) := by
    noncomm_ring
  rw [h1, hxa, hxb, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
private lemma comm_lin3 {A : Type*} [Ring A] [Algebra ℂ A] {x y₁ y₂ y₃ : A} (c₁ c₂ c₃ : ℂ) :
    x * (c₁ • y₁ + c₂ • y₂ + c₃ • y₃) - (c₁ • y₁ + c₂ • y₂ + c₃ • y₃) * x =
      c₁ • (x * y₁ - y₁ * x) + c₂ • (x * y₂ - y₂ * x) + c₃ • (x * y₃ - y₃ * x) := by
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]; module
private lemma comm_lin4 {A : Type*} [Ring A] [Algebra ℂ A] {x y₁ y₂ y₃ : A} (c₁ c₂ c₃ c₄ : ℂ) :
    x * (c₁ • y₁ + c₂ • y₂ + c₃ • y₃ + c₄ • (1 : A)) -
      (c₁ • y₁ + c₂ • y₂ + c₃ • y₃ + c₄ • (1 : A)) * x =
      c₁ • (x * y₁ - y₁ * x) + c₂ • (x * y₂ - y₂ * x) + c₃ • (x * y₃ - y₃ * x) := by
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  module
private lemma star_comm_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {x y : A} {c : ℂ} (hx : star x = x) (h : x * y - y * x = c • (1 : A)) :
    star y * x - x * star y = star c • (1 : A) := by
  simpa [hx, star_smul, star_sub, star_mul] using congrArg star h
private lemma dissipator_zero_ex {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {x l : A} (hx : star x = x) (h : x * l - l * x = 0) :
    (1 / 2 : ℂ) • (star l * (x * l - l * x) + (star l * x - x * star l) * l) = 0 := by
  have hs := star_comm_eq hx (by simpa using h : x * l - l * x = (0 : ℂ) • (1 : A))
  simp [h, hs]
private lemma dissipator_scalar_self {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {x q : A} (c : ℂ) (hx : star x = x) (hq : star q = q)
    (hc : star c = c) {a : ℂ} (hxa : x * q - q * x = a • (1 : A)) (ha : star a = -a) :
    (1 / 2 : ℂ) • (star (c • q) * (x * (c • q) - (c • q) * x) +
      (star (c • q) * x - x * star (c • q)) * (c • q)) = 0 := by
  have h1 : x * (c • q) - (c • q) * x = (c * a) • (1 : A) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hxa, smul_smul]
  have h2 := star_comm_eq hx h1
  rw [h1, h2, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, star_smul, hc, hq,
    star_mul, hc, ha, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul,
    show (1 / 2 : ℂ) * (c * a) * c + (1 / 2 : ℂ) * (-a * c) * c = 0 by ring, zero_smul]
private lemma dissipator_lin4_scalar {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {x q₁ q₂ q₃ : A} {c c₁ c₂ c₃ c₄ : ℂ} (hx : star x = x) (hq₁ : star q₁ = q₁)
    (hq₂ : star q₂ = q₂) (hq₃ : star q₃ = q₃)
    (h1 : x * (c₁ • q₁ + c₂ • q₂ + c₃ • q₃ + c₄ • (1 : A)) -
      (c₁ • q₁ + c₂ • q₂ + c₃ • q₃ + c₄ • (1 : A)) * x = c • (1 : A)) :
    let l := c₁ • q₁ + c₂ • q₂ + c₃ • q₃ + c₄ • (1 : A)
    (1 / 2 : ℂ) • (star l * (x * l - l * x) + (star l * x - x * star l) * l) =
      ((1 / 2 : ℂ) * c * star c₁ + (1 / 2 : ℂ) * star c * c₁) • q₁ +
      ((1 / 2 : ℂ) * c * star c₂ + (1 / 2 : ℂ) * star c * c₂) • q₂ +
      ((1 / 2 : ℂ) * c * star c₃ + (1 / 2 : ℂ) * star c * c₃) • q₃ +
      ((1 / 2 : ℂ) * c * star c₄ + (1 / 2 : ℂ) * star c * c₄) • (1 : A) := by
  intro l; have h2 := star_comm_eq hx h1
  have hsl : star l = star c₁ • q₁ + star c₂ • q₂ + star c₃ • q₃ + star c₄ • (1 : A) := by
    simp only [l, star_add, star_smul, star_one, hq₁, hq₂, hq₃]
  change (1 / 2 : ℂ) • (star l * (x * l - l * x) + (star l * x - x * star l) * l) = _
  rw [h1, h2, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, hsl]; module
private lemma dissipator_lin2_scalar {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {x q₁ q₂ : A} {c c₁ c₂ : ℂ} (hx : star x = x) (hq₁ : star q₁ = q₁)
    (hq₂ : star q₂ = q₂) (h1 : x * (c₁ • q₁ + c₂ • q₂) - (c₁ • q₁ + c₂ • q₂) * x = c • (1 : A)) :
    let l := c₁ • q₁ + c₂ • q₂
    (1 / 2 : ℂ) • (star l * (x * l - l * x) + (star l * x - x * star l) * l) =
      ((1 / 2 : ℂ) * c * star c₁ + (1 / 2 : ℂ) * star c * c₁) • q₁ +
      ((1 / 2 : ℂ) * c * star c₂ + (1 / 2 : ℂ) * star c * c₂) • q₂ := by
  intro l; have h2 := star_comm_eq hx h1
  have hsl : star l = star c₁ • q₁ + star c₂ • q₂ := by simp only [l, star_add, star_smul, hq₁, hq₂]
  change (1 / 2 : ℂ) • (star l * (x * l - l * x) + (star l * x - x * star l) * l) = _
  rw [h1, h2, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, hsl]; module
private lemma one_div_sqrt2_mul_two : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
    Real.mul_self_sqrt (by norm_num)]
private lemma cascade_L_comms {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (γ_s Γ_s Ω_s : ℝ)
    {κ_ext : ℝ} (hκ : 0 ≤ κ_ext) (α : ℂ) (q_s p_s q_l p_l : A)
    (hccr_s : q_s * p_s - p_s * q_s = Complex.I • (1 : A))
    (hccr_l : q_l * p_l - p_l * q_l = Complex.I • (1 : A)) (hqs_ql : q_s * q_l = q_l * q_s)
    (hqs_pl : q_s * p_l = p_l * q_s) (hps_ql : p_s * q_l = q_l * p_s)
    (hps_pl : p_s * p_l = p_l * p_s) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    let G := seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)
    let c : ℂ := (Real.sqrt (κ_ext / 2) : ℂ)
    let c_s : ℂ := (Real.sqrt (2 * Γ_s) : ℂ)
    G.L = ![(Real.sqrt γ_s : ℂ) • q_s, c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A),
      c_s • q_s] ∧
    (∀ k : Fin 3, q_s * G.L k - G.L k * q_s = 0) ∧
    (∀ k : Fin 3, q_l * G.L k - G.L k * q_l = ![0, -c, 0] k • (1 : A)) ∧
    (∀ k : Fin 3, p_s * G.L k - G.L k * p_s =
      ![-Complex.I * (Real.sqrt γ_s : ℂ), -Complex.I * c_s, -Complex.I * c_s] k • (1 : A)) ∧
    (∀ k : Fin 3, p_l * G.L k - G.L k * p_l = ![0, -Complex.I * c, 0] k • (1 : A)) := by
  intro a_l G c c_s
  have hc2 : (Real.sqrt κ_ext : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = c := by
    rw [← Complex.ofReal_mul, mul_one_div, ← Real.sqrt_div hκ 2]
  have hL : G.L = ![(Real.sqrt γ_s : ℂ) • q_s,
      c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A), c_s • q_s] := by
    rw [(spinLaserCascade_SL γ_s Γ_s Ω_s κ_ext α q_s p_s a_l).2]
    have hrow1 : (Real.sqrt (2 * Γ_s) : ℂ) • q_s +
        ((Real.sqrt κ_ext : ℂ) • a_l + α • (1 : A)) =
        c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A) := by
      dsimp only [a_l, c_s]; simp only [smul_add, smul_smul]; rw [hc2, ← mul_assoc, hc2]; module
    rw [hrow1]
  have hpqs : p_s * q_s - q_s * p_s = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hccr_s
  have hpql : p_l * q_l - q_l * p_l = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hccr_l
  have hz (x y : A) (h : x * y = y * x) : x * y - y * x = (0 : ℂ) • (1 : A) := by
    rw [zero_smul, sub_eq_zero]; exact h
  have hsm (x y : A) (k : ℂ) : x * (k • y) - (k • y) * x = k • (x * y - y * x) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  have hfin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k := fun h0 h1 h2 ⟨k, hk⟩ ↦
    match k with | 0 => h0 | 1 => h1 | 2 => h2 | k + 3 => absurd hk (by omega)
  have hL0 : G.L 0 = (Real.sqrt γ_s : ℂ) • q_s := by rw [hL]; rfl
  have hL1 : G.L 1 = c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A) := by rw [hL]; rfl
  have hL2 : G.L 2 = c_s • q_s := by rw [hL]; rfl
  refine ⟨hL, hfin3 ?_ ?_ ?_, hfin3 ?_ ?_ ?_, hfin3 ?_ ?_ ?_, hfin3 ?_ ?_ ?_⟩
  · rw [hL0, hsm, sub_self, smul_zero]
  · rw [hL1, comm_lin4, hz q_s q_s rfl, hz q_s q_l hqs_ql, hz q_s p_l hqs_pl]; simp
  · rw [hL2, hsm, sub_self, smul_zero]
  · change q_l * G.L 0 - G.L 0 * q_l = (0 : ℂ) • (1 : A)
    rw [hL0, hsm, hz q_l q_s hqs_ql.symm, smul_smul, mul_zero]
  · change q_l * G.L 1 - G.L 1 * q_l = (-c) • (1 : A)
    rw [hL1, comm_lin4, hz q_l q_s hqs_ql.symm, hz q_l q_l rfl, hccr_l]
    simp [smul_smul, mul_assoc]
  · change q_l * G.L 2 - G.L 2 * q_l = (0 : ℂ) • (1 : A)
    rw [hL2, hsm, hz q_l q_s hqs_ql.symm, smul_smul, mul_zero]
  · change p_s * G.L 0 - G.L 0 * p_s = (-Complex.I * (Real.sqrt γ_s : ℂ)) • (1 : A)
    rw [hL0, hsm, hpqs, smul_smul, mul_comm]
  · change p_s * G.L 1 - G.L 1 * p_s = (-Complex.I * c_s) • (1 : A)
    rw [hL1, comm_lin4, hpqs, hz p_s q_l hps_ql, hz p_s p_l hps_pl]; simp [smul_smul, mul_comm]
  · change p_s * G.L 2 - G.L 2 * p_s = (-Complex.I * c_s) • (1 : A)
    rw [hL2, hsm, hpqs, smul_smul, mul_comm]
  · change p_l * G.L 0 - G.L 0 * p_l = (0 : ℂ) • (1 : A)
    rw [hL0, hsm, hz p_l q_s hqs_pl.symm, smul_smul, mul_zero]
  · change p_l * G.L 1 - G.L 1 * p_l = (-Complex.I * c) • (1 : A)
    rw [hL1, comm_lin4, hz p_l q_s hqs_pl.symm, hpql, hz p_l p_l rfl]; simp [smul_smul, mul_comm]
  · change p_l * G.L 2 - G.L 2 * p_l = (0 : ℂ) • (1 : A)
    rw [hL2, hsm, hz p_l q_s hqs_pl.symm, smul_smul, mul_zero]

/-- Exact closed-form Heisenberg Lindblad drifts of `(q_s, q_l, p_s, p_l)` for the cascaded
spin-laser system `seriesSLH (spinEnsembleSLH ...) (paddedLaserSLH ...)` for ALL `α : ℂ`. -/
theorem spinLaserCascade_lindbladDrifts_gen {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {γ_s Γ_s Ω_s κ_ext : ℝ} (hκ : 0 ≤ κ_ext) (α : ℂ) (q_s p_s q_l p_l : A)
    (hqs : star q_s = q_s) (hps : star p_s = p_s) (hql : star q_l = q_l) (hpl : star p_l = p_l)
    (hccr_s : q_s * p_s - p_s * q_s = Complex.I • (1 : A))
    (hccr_l : q_l * p_l - p_l * q_l = Complex.I • (1 : A)) (hqs_ql : q_s * q_l = q_l * q_s)
    (hqs_pl : q_s * p_l = p_l * q_s) (hps_ql : p_s * q_l = q_l * p_s)
    (hps_pl : p_s * p_l = p_l * p_s) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    let G := seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)
    spinLaserLindbladDrift G.L G.H q_s = (Ω_s : ℂ) • p_s ∧
    spinLaserLindbladDrift G.L G.H q_l =
      -(κ_ext / 2 : ℂ) • q_l - ((Real.sqrt (κ_ext / 2) * α.re : ℝ) : ℂ) • (1 : A) ∧
    spinLaserLindbladDrift G.L G.H p_s = -(Ω_s : ℂ) • q_s -
      (2 * (Real.sqrt (κ_ext * Γ_s) : ℂ)) • p_l -
        ((2 * α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) • (1 : A) ∧
    spinLaserLindbladDrift G.L G.H p_l =
      -(κ_ext / 2 : ℂ) • p_l - ((Real.sqrt (κ_ext / 2) * α.im : ℝ) : ℂ) • (1 : A) := by
  intro a_l G
  have hH := spinLaserCascade_H_gen (γ_s := γ_s) (Γ_s := Γ_s) (Ω_s := Ω_s) hκ α q_s p_s q_l p_l
    hqs hql hpl hqs_ql hqs_pl
  rcases cascade_L_comms γ_s Γ_s Ω_s hκ α q_s p_s q_l p_l hccr_s hccr_l hqs_ql hqs_pl hps_ql
    hps_pl with ⟨hL, hqsL, hqlL, hpsL, hplL⟩
  let c : ℂ := (Real.sqrt (κ_ext / 2) : ℂ); let c_s : ℂ := (Real.sqrt (2 * Γ_s) : ℂ)
  have hc_st : star c = c := by simp [c]
  have hcs_st : star c_s = c_s := by simp [c_s]
  have hκ2_eq : c * c = (κ_ext / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have h_c_cs : c * c_s = (Real.sqrt (κ_ext * Γ_s) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_div hκ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num)), ← Real.sqrt_mul hκ]
  have hpqs : p_s * q_s - q_s * p_s = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hccr_s
  have hz (x y : A) (h : x * y = y * x) : x * y - y * x = (0 : ℂ) • (1 : A) := by
    rw [zero_smul, sub_eq_zero]; exact h
  have hIm : α - star α = 2 * Complex.I * (α.im : ℂ) := by apply Complex.ext <;> simp; ring
  have hRe : α + star α = 2 * (α.re : ℂ) := by apply Complex.ext <;> simp; ring
  have hsq_split (u v x : A) : x * (u * u + v * v) - (u * u + v * v) * x =
      (x * (u * u) - (u * u) * x) + (x * (v * v) - (v * v) * x) := by noncomm_ring
  have hL0 : G.L 0 = (Real.sqrt γ_s : ℂ) • q_s := by rw [hL]; rfl
  have hL1 : G.L 1 = c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A) := by
    rw [hL]; rfl
  have hL2 : G.L 2 = c_s • q_s := by rw [hL]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hqH : q_s * G.H - G.H * q_s = (Complex.I * (Ω_s : ℂ)) • p_s := by
      rw [hH, comm_lin3, hsq_split, show q_s * (q_s * q_s) - q_s * q_s * q_s = 0 by noncomm_ring,
        zero_add, comm_sq_right hccr_s, comm_mul_lr (hz q_s q_s rfl) (hz q_s p_l hqs_pl),
        hz q_s q_s rfl]
      simp [smul_smul]; ring
    rw [spinLaserLindbladDrift_def, Fin.sum_univ_three, smul_add, smul_add, hqH,
      dissipator_zero_ex hqs (hqsL 0), dissipator_zero_ex hqs (hqsL 1),
      dissipator_zero_ex hqs (hqsL 2), smul_smul,
      show (-Complex.I) * (Complex.I * (Ω_s : ℂ)) = (Ω_s : ℂ) by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
    simp
  · have hqH : -Complex.I • (q_l * G.H - G.H * q_l) = (Real.sqrt (κ_ext * Γ_s) : ℂ) • q_s := by
      rw [hH, comm_lin3, hsq_split, comm_mul_lr (hz q_l q_s hqs_ql.symm) (hz q_l q_s hqs_ql.symm),
        comm_mul_lr (hz q_l p_s hps_ql.symm) (hz q_l p_s hps_ql.symm),
        comm_mul_lr (hz q_l q_s hqs_ql.symm) hccr_l, hz q_l q_s hqs_ql.symm]
      simp only [zero_smul, smul_zero, add_zero, zero_add, smul_smul]
      congr 1; ring_nf; rw [Complex.I_sq]; ring
    have hqlL0 : q_l * G.L 0 - G.L 0 * q_l = 0 := (hqlL 0).trans (by simp)
    have hqlL2 : q_l * G.L 2 - G.L 2 * q_l = 0 := (hqlL 2).trans (by simp)
    have hqlL1 : q_l * (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) -
        (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) * q_l = (-c) • (1 : A) := by
      have h := hqlL 1; rw [hL1] at h; exact h
    have hd1 := dissipator_lin4_scalar hql hqs hql hpl hqlL1
    rw [spinLaserLindbladDrift_def, Fin.sum_univ_three, smul_add, smul_add, hqH,
      dissipator_zero_ex hql hqlL0, dissipator_zero_ex hql hqlL2, hL1]
    dsimp only at hd1; rw [hd1]
    simp only [zero_add, add_zero, star_neg, hc_st, hcs_st, star_mul, Complex.star_def,
      Complex.conj_I]
    have s1 : (Real.sqrt (κ_ext * Γ_s) : ℂ) +
        ((1 / 2 : ℂ) * -c * c_s + (1 / 2 : ℂ) * -c * c_s) = 0 := by
      rw [show (1 / 2 : ℂ) * -c * c_s + (1 / 2 : ℂ) * -c * c_s = -(c * c_s) by ring, h_c_cs]; ring
    have s2 : (1 / 2 : ℂ) * -c * c + (1 / 2 : ℂ) * -c * c = -(κ_ext / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) * -c * c + (1 / 2 : ℂ) * -c * c = -(c * c) by ring, hκ2_eq]
    have s3 : (1 / 2 : ℂ) * -c * (-Complex.I * c) + (1 / 2 : ℂ) * -c * (c * Complex.I) = 0 := by
      ring
    have s4 : (1 / 2 : ℂ) * -c * (starRingEnd ℂ) α + (1 / 2 : ℂ) * -c * α =
        -((Real.sqrt (κ_ext / 2) * α.re : ℝ) : ℂ) := by
      rw [← Complex.star_def, show (1 / 2 : ℂ) * -c * star α + (1 / 2 : ℂ) * -c * α =
        -((1 / 2 : ℂ) * c * (α + star α)) by ring, hRe, Complex.ofReal_mul]; ring
    rw [s3, zero_smul, add_zero, s4]
    calc _ = ((Real.sqrt (κ_ext * Γ_s) : ℂ) +
            ((1 / 2 : ℂ) * -c * c_s + (1 / 2 : ℂ) * -c * c_s)) • q_s +
          ((1 / 2 : ℂ) * -c * c + (1 / 2 : ℂ) * -c * c) • q_l -
          ((Real.sqrt (κ_ext / 2) * α.re : ℝ) : ℂ) • (1 : A) := by module
      _ = _ := by rw [s1, zero_smul, zero_add, s2, neg_smul]
  · have hpH : -Complex.I • (p_s * G.H - G.H * p_s) = -(Ω_s : ℂ) • q_s -
        (Real.sqrt (κ_ext * Γ_s) : ℂ) • p_l - ((α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) • (1 : A) := by
      rw [hH, comm_lin3, hsq_split, comm_sq_left hccr_s,
        show p_s * (p_s * p_s) - p_s * p_s * p_s = 0 by noncomm_ring, add_zero,
        comm_mul_lr hpqs (hz p_s p_l hps_pl), hpqs]
      simp only [zero_smul, add_zero, smul_add, smul_smul, Complex.ofReal_mul]
      push_cast; ring_nf; simp only [Complex.I_sq]; module
    have hpsL1 : p_s * (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) -
        (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) * p_s =
        (-Complex.I * c_s) • (1 : A) := by
      have h := hpsL 1; rw [hL1] at h; exact h
    have hd1 := dissipator_lin4_scalar hps hqs hql hpl hpsL1
    rw [spinLaserLindbladDrift_def, Fin.sum_univ_three, smul_add, smul_add, hpH, hL0, hL2,
      dissipator_scalar_self _ hps hqs (by simp) hpqs (by simp),
      dissipator_scalar_self _ hps hqs hcs_st hpqs (by simp), hL1]
    dsimp only at hd1; rw [hd1]
    simp only [zero_add, add_zero, star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      hcs_st, hc_st]
    have s1 : (1 / 2 : ℂ) * (-Complex.I * c_s) * c_s +
        (1 / 2 : ℂ) * (c_s * Complex.I) * c_s = 0 := by ring
    have s2 : (1 / 2 : ℂ) * (-Complex.I * c_s) * c + (1 / 2 : ℂ) * (c_s * Complex.I) * c = 0 := by
      ring
    have s3 : (1 / 2 : ℂ) * (-Complex.I * c_s) * (-Complex.I * c) +
        (1 / 2 : ℂ) * (c_s * Complex.I) * (c * Complex.I) = -(Real.sqrt (κ_ext * Γ_s) : ℂ) := by
      rw [show (1 / 2 : ℂ) * (-Complex.I * c_s) * (-Complex.I * c) +
        (1 / 2 : ℂ) * (c_s * Complex.I) * (c * Complex.I) =
        (c * c_s) * (Complex.I * Complex.I) by ring, Complex.I_mul_I, h_c_cs]; ring
    have s4 : (1 / 2 : ℂ) * (-Complex.I * c_s) * (starRingEnd ℂ) α +
        (1 / 2 : ℂ) * (c_s * Complex.I) * α = -((α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) := by
      rw [← Complex.star_def, show (1 / 2 : ℂ) * (-Complex.I * c_s) * star α +
        (1 / 2 : ℂ) * (c_s * Complex.I) * α =
        ((1 / 2 : ℂ) * Complex.I * c_s) * (α - star α) by ring, hIm]
      simp only [c_s, Complex.ofReal_mul]; ring_nf; rw [Complex.I_sq]; ring
    rw [s1, s2, s3, s4]; simp only [zero_smul, zero_add]; push_cast; module
  · have hpH : -Complex.I • (p_l * G.H - G.H * p_l) = 0 := by
      rw [hH, comm_lin3, hsq_split, comm_mul_lr (hz p_l q_s hqs_pl.symm) (hz p_l q_s hqs_pl.symm),
        comm_mul_lr (hz p_l p_s hps_pl.symm) (hz p_l p_s hps_pl.symm),
        comm_mul_lr (hz p_l q_s hqs_pl.symm) (hz p_l p_l rfl), hz p_l q_s hqs_pl.symm]; simp
    have hplL0 : p_l * G.L 0 - G.L 0 * p_l = 0 := (hplL 0).trans (by simp)
    have hplL2 : p_l * G.L 2 - G.L 2 * p_l = 0 := (hplL 2).trans (by simp)
    have hplL1 : p_l * (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) -
        (c_s • q_s + c • q_l + (c * Complex.I) • p_l + α • (1 : A)) * p_l =
        (-Complex.I * c) • (1 : A) := by
      have h := hplL 1; rw [hL1] at h; exact h
    have hd1 := dissipator_lin4_scalar hpl hqs hql hpl hplL1
    rw [spinLaserLindbladDrift_def, Fin.sum_univ_three, smul_add, smul_add, hpH,
      dissipator_zero_ex hpl hplL0, dissipator_zero_ex hpl hplL2, hL1]
    dsimp only at hd1; rw [hd1]
    simp only [zero_add, add_zero, star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      hcs_st, hc_st]
    have s1 : (1 / 2 : ℂ) * (-Complex.I * c) * c_s +
        (1 / 2 : ℂ) * (c * Complex.I) * c_s = 0 := by ring
    have s2 : (1 / 2 : ℂ) * (-Complex.I * c) * c + (1 / 2 : ℂ) * (c * Complex.I) * c = 0 := by
      ring
    have s3 : (1 / 2 : ℂ) * (-Complex.I * c) * (-Complex.I * c) +
        (1 / 2 : ℂ) * (c * Complex.I) * (c * Complex.I) = -(κ_ext / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) * (-Complex.I * c) * (-Complex.I * c) +
        (1 / 2 : ℂ) * (c * Complex.I) * (c * Complex.I) = (c * c) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I, hκ2_eq]; ring
    have s4 : (1 / 2 : ℂ) * (-Complex.I * c) * (starRingEnd ℂ) α +
        (1 / 2 : ℂ) * (c * Complex.I) * α = -((Real.sqrt (κ_ext / 2) * α.im : ℝ) : ℂ) := by
      rw [← Complex.star_def, show (1 / 2 : ℂ) * (-Complex.I * c) * star α +
        (1 / 2 : ℂ) * (c * Complex.I) * α =
        ((1 / 2 : ℂ) * Complex.I * c) * (α - star α) by ring, hIm]
      simp only [Complex.ofReal_mul]
      change ((1 / 2 : ℂ) * Complex.I * c) * (2 * Complex.I * ↑α.im) = -(c * ↑α.im)
      ring_nf; rw [Complex.I_sq]; ring
    rw [s1, s2, s3, s4]; simp [sub_eq_add_neg]

/-- Exact Heisenberg noise commutators `[G.L k ^*, X]`, `[X, G.L k]` and quadrature conversion for
the cascaded spin-laser system, confirming exact agreement with `quadB (cascadeBosonicSLH ...)`. -/
theorem spinLaserCascade_noise_quadrature_eq {A M : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [AddCommGroup M] [Module ℂ M] {γ_s Γ_s Ω_s κ_ext : ℝ} (hκ : 0 ≤ κ_ext)
    (α : ℂ) (q_s p_s q_l p_l : A) (hqs : star q_s = q_s) (hps : star p_s = p_s)
    (hql : star q_l = q_l) (hpl : star p_l = p_l)
    (hccr_s : q_s * p_s - p_s * q_s = Complex.I • (1 : A))
    (hccr_l : q_l * p_l - p_l * q_l = Complex.I • (1 : A)) (hqs_ql : q_s * q_l = q_l * q_s)
    (hqs_pl : q_s * p_l = p_l * q_s) (hps_ql : p_s * q_l = q_l * p_s)
    (hps_pl : p_s * p_l = p_l * p_s) (q_in p_in : Fin 3 → M) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    let G := seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)
    let dB := fun k : Fin 3 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_in k + Complex.I • p_in k)
    let dB_star := fun k : Fin 3 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_in k - Complex.I • p_in k)
    let Bmat := quadB (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext)
    (∀ k : Fin 3, star (G.L k) * q_s - q_s * star (G.L k) = 0 ∧ q_s * G.L k - G.L k * q_s = 0) ∧
    (∀ k : Fin 3,
      star (G.L k) * q_l - q_l * star (G.L k) = ![0, -(Real.sqrt (κ_ext / 2) : ℂ), 0] k • (1 : A) ∧
      q_l * G.L k - G.L k * q_l = ![0, -(Real.sqrt (κ_ext / 2) : ℂ), 0] k • (1 : A)) ∧
    (∀ k : Fin 3,
      star (G.L k) * p_s - p_s * star (G.L k) = ![Complex.I * (Real.sqrt γ_s : ℂ),
        Complex.I * (Real.sqrt (2 * Γ_s) : ℂ), Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k • (1 : A) ∧
      p_s * G.L k - G.L k * p_s = ![-Complex.I * (Real.sqrt γ_s : ℂ),
        -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ),
        -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k • (1 : A)) ∧
    (∀ k : Fin 3,
      star (G.L k) * p_l - p_l * star (G.L k) =
        ![0, Complex.I * (Real.sqrt (κ_ext / 2) : ℂ), 0] k • (1 : A) ∧
      p_l * G.L k - G.L k * p_l = ![0, -Complex.I * (Real.sqrt (κ_ext / 2) : ℂ), 0] k • (1 : A)) ∧
    (∑ k : Fin 3, ((![0, -(Real.sqrt (κ_ext / 2) : ℂ), 0] k) • dB k +
        (![0, -(Real.sqrt (κ_ext / 2) : ℂ), 0] k) • dB_star k) =
      -(Real.sqrt κ_ext : ℂ) • q_in 1 ∧
      -(Real.sqrt κ_ext : ℂ) • q_in 1 = matAct Bmat (Sum.elim q_in p_in) (Sum.inl 1)) ∧
    (∑ k : Fin 3, ((![Complex.I * (Real.sqrt γ_s : ℂ), Complex.I * (Real.sqrt (2 * Γ_s) : ℂ),
          Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k) • dB k +
        (![-Complex.I * (Real.sqrt γ_s : ℂ), -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ),
          -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k) • dB_star k) =
      -(2 * (Real.sqrt Γ_s : ℂ)) • p_in 1 - (2 * (Real.sqrt Γ_s : ℂ)) • p_in 2 -
        (Real.sqrt (2 * γ_s) : ℂ) • p_in 0 ∧
      -(2 * (Real.sqrt Γ_s : ℂ)) • p_in 1 - (2 * (Real.sqrt Γ_s : ℂ)) • p_in 2 -
        (Real.sqrt (2 * γ_s) : ℂ) • p_in 0 = matAct Bmat (Sum.elim q_in p_in) (Sum.inr 0)) ∧
    (∑ k : Fin 3, ((![0, Complex.I * (Real.sqrt (κ_ext / 2) : ℂ), 0] k) • dB k +
        (![0, -Complex.I * (Real.sqrt (κ_ext / 2) : ℂ), 0] k) • dB_star k) =
      -(Real.sqrt κ_ext : ℂ) • p_in 1 ∧
      -(Real.sqrt κ_ext : ℂ) • p_in 1 = matAct Bmat (Sum.elim q_in p_in) (Sum.inr 1)) := by
  intro a_l G dB dB_star Bmat
  rcases cascade_L_comms γ_s Γ_s Ω_s hκ α q_s p_s q_l p_l hccr_s hccr_l hqs_ql hqs_pl hps_ql
    hps_pl with ⟨_, hqsL, hqlL, hpsL, hplL⟩
  have hBval := (cascadeBosonicSLH_quadDB γ_s Γ_s Ω_s κ_ext).2
  have hqsum (k : Fin 3) : dB k + dB_star k = (Real.sqrt 2 : ℂ) • q_in k := by
    dsimp only [dB, dB_star]; rw [← smul_add, show q_in k + Complex.I • p_in k +
      (q_in k - Complex.I • p_in k) = (2 : ℂ) • q_in k by module, smul_smul]
    congr 1; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_mul, one_div_sqrt2_mul_two]
  have hpsum (k : Fin 3) : dB k - dB_star k = (Complex.I * Real.sqrt 2 : ℂ) • p_in k := by
    dsimp only [dB, dB_star]; rw [← smul_sub, show (q_in k + Complex.I • p_in k) -
      (q_in k - Complex.I • p_in k) = (2 * Complex.I) • p_in k by module, smul_smul]
    congr 1
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 * Complex.I) =
        Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) := by push_cast; ring
      _ = Complex.I * Real.sqrt 2 := by rw [← Complex.ofReal_mul, one_div_sqrt2_mul_two]
  have hc_rt2 : (Real.sqrt (κ_ext / 2) : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt κ_ext : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_div hκ 2,
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have h2rt (x : ℝ) : (Real.sqrt 2 : ℂ) * (Real.sqrt x : ℂ) = (Real.sqrt (2 * x) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) x]
  have h2gs : (Real.sqrt (2 * Γ_s) : ℂ) * (Real.sqrt 2 : ℂ) = (2 * Real.sqrt Γ_s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Γ_s,
      mul_comm (Real.sqrt 2), mul_assoc, Real.mul_self_sqrt (by norm_num), mul_comm _ 2]
    push_cast; rfl
  have hi2k : Complex.I * (Real.sqrt (κ_ext / 2) : ℂ) * (Complex.I * Real.sqrt 2) =
      -(Real.sqrt κ_ext : ℂ) := by rw [← hc_rt2]; ring_nf; rw [Complex.I_sq]; ring
  have hi2g : Complex.I * (Real.sqrt γ_s : ℂ) * (Complex.I * Real.sqrt 2) =
      -(Real.sqrt (2 * γ_s) : ℂ) := by rw [← h2rt]; ring_nf; rw [Complex.I_sq]; ring
  have hi2G : Complex.I * (Real.sqrt (2 * Γ_s) : ℂ) * (Complex.I * Real.sqrt 2) =
      -(2 * Real.sqrt Γ_s : ℂ) := by rw [← h2gs]; ring_nf; rw [Complex.I_sq]; ring
  have hfin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k := fun h0 h1 h2 ⟨k, hk⟩ ↦
    match k with | 0 => h0 | 1 => h1 | 2 => h2 | k + 3 => absurd hk (by omega)
  refine ⟨fun k ↦ ⟨?_, hqsL k⟩, hfin3 ⟨?_, hqlL 0⟩ ⟨?_, hqlL 1⟩ ⟨?_, hqlL 2⟩,
    hfin3 ⟨?_, hpsL 0⟩ ⟨?_, hpsL 1⟩ ⟨?_, hpsL 2⟩, hfin3 ⟨?_, hplL 0⟩ ⟨?_, hplL 1⟩ ⟨?_, hplL 2⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (star_comm_eq hqs ((hqsL k).trans (zero_smul ℂ (1 : A)).symm)).trans (by simp)
  · exact (star_comm_eq hql ((hqlL 0).trans rfl)).trans
      (by change star (0 : ℂ) • (1 : A) = (0 : ℂ) • (1 : A); rw [star_zero])
  · exact (star_comm_eq hql ((hqlL 1).trans rfl)).trans
      (by change star (-(Real.sqrt (κ_ext / 2) : ℂ)) • (1 : A) =
            -(Real.sqrt (κ_ext / 2) : ℂ) • (1 : A); simp)
  · exact (star_comm_eq hql ((hqlL 2).trans rfl)).trans
      (by change star (0 : ℂ) • (1 : A) = (0 : ℂ) • (1 : A); rw [star_zero])
  · exact (star_comm_eq hps ((hpsL 0).trans rfl)).trans
      (by change star (-Complex.I * (Real.sqrt γ_s : ℂ)) • (1 : A) =
            (Complex.I * (Real.sqrt γ_s : ℂ)) • (1 : A); simp)
  · exact (star_comm_eq hps ((hpsL 1).trans rfl)).trans
      (by change star (-Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)) • (1 : A) =
            (Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)) • (1 : A); simp)
  · exact (star_comm_eq hps ((hpsL 2).trans rfl)).trans
      (by change star (-Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)) • (1 : A) =
            (Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)) • (1 : A); simp)
  · exact (star_comm_eq hpl ((hplL 0).trans rfl)).trans
      (by change star (0 : ℂ) • (1 : A) = (0 : ℂ) • (1 : A); rw [star_zero])
  · exact (star_comm_eq hpl ((hplL 1).trans rfl)).trans
      (by change star (-Complex.I * (Real.sqrt (κ_ext / 2) : ℂ)) • (1 : A) =
            (Complex.I * (Real.sqrt (κ_ext / 2) : ℂ)) • (1 : A); simp)
  · exact (star_comm_eq hpl ((hplL 2).trans rfl)).trans
      (by change star (0 : ℂ) • (1 : A) = (0 : ℂ) • (1 : A); rw [star_zero])
  · rw [Fin.sum_univ_three]; dsimp [Fin.isValue]
    simp only [zero_smul, zero_add, add_zero, ← smul_add]
    rw [hqsum 1, smul_smul, neg_mul, hc_rt2, neg_smul]
  · simp [Bmat, hBval, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_three, matrix_of_coe']
  · rw [Fin.sum_univ_three]; dsimp [Fin.isValue]
    simp only [neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub, hpsum, smul_smul, hi2g, hi2G]
    module
  · simp [Bmat, hBval, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_three, matrix_of_coe']
    module
  · rw [Fin.sum_univ_three]; dsimp [Fin.isValue]
    simp only [zero_smul, add_zero, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub, hpsum 1,
      smul_smul, hi2k, zero_sub]
  · simp [Bmat, hBval, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_three, matrix_of_coe']

end SpinLaserAlgebra

section DelayedFeedbackLoop

/-- Repaired output field of `cascadeBosonicSLH` arriving at the membrane input $\zeta_2$ after
delay $\tau$ (`apr3-8`, `apr3-9`): $\mathbf{q}_{m,\zeta_2}(t) = 2\sqrt{\Gamma_s}\mathbf{q}_s(t-\tau)
+ \sqrt{\kappa_{\mathrm{ext}}}\mathbf{q}_l(t-\tau) + \mathbf{q}_{s,\zeta_1}(t-\tau)$ and
$\mathbf{p}_{m,\zeta_2}(t) = \sqrt{\kappa_{\mathrm{ext}}}\mathbf{p}_l(t-\tau) +
\mathbf{p}_{s,\zeta_1}(t-\tau)$. -/
theorem sec82_apr3_9_repaired {M : Type*} [AddCommGroup M] [Module ℂ M]
    (γ_s Γ_s Ω_s κ_ext τ t : ℝ) (q_s q_l p_s p_l : ℝ → M)
    (q_th q_z1 q_z3 p_th p_z1 p_z3 : ℝ → M) (q_mz2 p_mz2 : ℝ → M)
    (hdelay_q : q_mz2 t =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ), q_l (t - τ)] ![p_s (t - τ), p_l (t - τ)]) +
        Sum.elim ![q_th (t - τ), q_z1 (t - τ), q_z3 (t - τ)]
          ![p_th (t - τ), p_z1 (t - τ), p_z3 (t - τ)]) (Sum.inl 1))
    (hdelay_p : p_mz2 t =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ), q_l (t - τ)] ![p_s (t - τ), p_l (t - τ)]) +
        Sum.elim ![q_th (t - τ), q_z1 (t - τ), q_z3 (t - τ)]
          ![p_th (t - τ), p_z1 (t - τ), p_z3 (t - τ)]) (Sum.inr 1)) :
    q_mz2 t = (2 * Real.sqrt Γ_s : ℂ) • q_s (t - τ) +
      (Real.sqrt κ_ext : ℂ) • q_l (t - τ) + q_z1 (t - τ) ∧
    p_mz2 t = (Real.sqrt κ_ext : ℂ) • p_l (t - τ) + p_z1 (t - τ) := by
  have hC := quadC_cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext
  refine ⟨?_, ?_⟩
  · rw [hdelay_q]; simp [hC, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_two, matrix_of_coe']
  · rw [hdelay_p]; simp [hC, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_two, matrix_of_coe']

/-- Repaired membrane QSDE after substituting `sec82_apr3_9_repaired` (`apr3-12`, `apr3-122`):
gives `-4 √(Γ_s Γ_m) q_s(t - τ) - 2 √(κ_ext Γ_m) q_l(t - τ) - 2 √Γ_m q_{s,ζ_1}(t - τ)`. -/
theorem sec82_apr3_122_repaired {M : Type*} [AddCommGroup M] [Module ℂ M]
    {γ_s Γ_s Ω_s κ_ext γ_m Γ_m Ω_m τ t : ℝ} (hΓs : 0 ≤ Γ_s) (hκ : 0 ≤ κ_ext)
    (q_s q_l p_s p_l q_m p_m : ℝ → M) (q_th q_z1 q_z3 p_th p_z1 p_z3 : ℝ → M)
    (q_mz2 p_mz2 q_mth p_mth : ℝ → M)
    (hdelay_q : q_mz2 t =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ), q_l (t - τ)] ![p_s (t - τ), p_l (t - τ)]) +
        Sum.elim ![q_th (t - τ), q_z1 (t - τ), q_z3 (t - τ)]
          ![p_th (t - τ), p_z1 (t - τ), p_z3 (t - τ)]) (Sum.inl 1))
    (hdelay_p : p_mz2 t =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ), q_l (t - τ)] ![p_s (t - τ), p_l (t - τ)]) +
        Sum.elim ![q_th (t - τ), q_z1 (t - τ), q_z3 (t - τ)]
          ![p_th (t - τ), p_z1 (t - τ), p_z3 (t - τ)]) (Sum.inr 1)) :
    let Mb := membraneBosonicSLH γ_m Γ_m Ω_m
    let xm : Fin 1 ⊕ Fin 1 → M := Sum.elim ![q_m t] ![p_m t]
    let um : Fin 2 ⊕ Fin 2 → M := Sum.elim ![q_mz2 t, q_mth t] ![p_mz2 t, p_mth t]
    let dm := matAct (quadA Mb) xm + matAct (quadB Mb) um
    dm (Sum.inl 0) = (Ω_m : ℂ) • p_m t ∧
    dm (Sum.inr 0) = -(Ω_m : ℂ) • q_m t - (2 * Real.sqrt Γ_m : ℂ) • q_mz2 t -
      (Real.sqrt (2 * γ_m) : ℂ) • p_mth t ∧
    dm (Sum.inr 0) = -(Ω_m : ℂ) • q_m t - (4 * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_s (t - τ) -
      (2 * Real.sqrt (κ_ext * Γ_m) : ℂ) • q_l (t - τ) - (2 * Real.sqrt Γ_m : ℂ) • q_z1 (t - τ) -
      (Real.sqrt (2 * γ_m) : ℂ) • p_mth t := by
  intro Mb xm um dm
  have hM := membraneBosonicSLH_quadDCBA γ_m Γ_m Ω_m
  have hq := (sec82_apr3_9_repaired γ_s Γ_s Ω_s κ_ext τ t q_s q_l p_s p_l q_th q_z1 q_z3 p_th p_z1
    p_z3 q_mz2 p_mz2 hdelay_q hdelay_p).1
  have hq_eq : dm (Sum.inl 0) = (Ω_m : ℂ) • p_m t := by
    simp [dm, Mb, xm, um, hM.2.2.1, hM.2.2.2, matAct_apply', Fintype.sum_sum_type, matrix_of_coe']
  have hp_eq : dm (Sum.inr 0) = -(Ω_m : ℂ) • q_m t - (2 * Real.sqrt Γ_m : ℂ) • q_mz2 t -
      (Real.sqrt (2 * γ_m) : ℂ) • p_mth t := by
    simp [dm, Mb, xm, um, hM.2.2.1, hM.2.2.2, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_two,
      matrix_of_coe', sub_eq_add_neg]; module
  have hGsGm : (2 * Real.sqrt Γ_m : ℂ) * (2 * Real.sqrt Γ_s : ℂ) =
      (4 * Real.sqrt (Γ_s * Γ_m) : ℂ) := by
    rw [show (2 * Real.sqrt Γ_m : ℂ) * (2 * Real.sqrt Γ_s : ℂ) =
      ((4 * (Real.sqrt Γ_s * Real.sqrt Γ_m) : ℝ) : ℂ) by push_cast; ring, ← Real.sqrt_mul hΓs]
    push_cast; rfl
  have hκGm : (2 * Real.sqrt Γ_m : ℂ) * (Real.sqrt κ_ext : ℂ) =
      (2 * Real.sqrt (κ_ext * Γ_m) : ℂ) := by
    rw [show (2 * Real.sqrt Γ_m : ℂ) * (Real.sqrt κ_ext : ℂ) =
      ((2 * (Real.sqrt κ_ext * Real.sqrt Γ_m) : ℝ) : ℂ) by push_cast; ring, ← Real.sqrt_mul hκ]
    push_cast; rfl
  refine ⟨hq_eq, hp_eq, ?_⟩
  rw [hp_eq, hq, smul_add, smul_add, smul_smul, smul_smul, hGsGm, hκGm]; module

/-- Membrane output and phase-shifter rotation feeding `b_{p_3}(t) = e^{i\phi} b_{out,k_p}(t-\tau)`
back to the spin ensemble (`apr3-13`–`apr3-15`, L3413–3443). -/
theorem sec82_apr3_14_15_phaseShift {M : Type*} [AddCommGroup M] [Module ℂ M]
    (γ_m Γ_m Ω_m φ τ t : ℝ) (q_m p_m q_mz2 p_mz2 q_mth p_mth : ℝ → M) :
    let Mb := membraneBosonicSLH γ_m Γ_m Ω_m
    let xm_del : Fin 1 ⊕ Fin 1 → M := Sum.elim ![q_m (t - τ)] ![p_m (t - τ)]
    let um_del : Fin 2 ⊕ Fin 2 → M := Sum.elim ![q_mz2 (t - τ), q_mth (t - τ)]
      ![p_mz2 (t - τ), p_mth (t - τ)]
    let ym_del := matAct (quadC Mb) xm_del + um_del
    let u_kp_del : Fin 1 ⊕ Fin 1 → M := Sum.elim ![ym_del (Sum.inl 0)] ![ym_del (Sum.inr 0)]
    let rot := quadratureUnitary (Fin 1) *
      doubledUp (Complex.exp (Complex.I * (φ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 *
      (quadratureUnitary (Fin 1))ᴴ
    ym_del (Sum.inl 0) = q_mz2 (t - τ) ∧
    ym_del (Sum.inr 0) = -(2 * (Real.sqrt Γ_m : ℂ)) • q_m (t - τ) + p_mz2 (t - τ) ∧
    matAct rot u_kp_del (Sum.inl 0) = (Real.cos φ : ℂ) • q_mz2 (t - τ) -
      (Real.sin φ : ℂ) • (-(2 * (Real.sqrt Γ_m : ℂ)) • q_m (t - τ) + p_mz2 (t - τ)) ∧
    matAct rot u_kp_del (Sum.inr 0) =
      (Real.cos φ : ℂ) • (-(2 * (Real.sqrt Γ_m : ℂ)) • q_m (t - τ) + p_mz2 (t - τ)) +
      (Real.sin φ : ℂ) • q_mz2 (t - τ) := by
  intro Mb xm_del um_del ym_del u_kp_del rot
  have hC := (membraneBosonicSLH_quadDCBA γ_m Γ_m Ω_m).2.1
  have h1 : ym_del (Sum.inl 0) = q_mz2 (t - τ) := by
    simp [ym_del, Mb, xm_del, um_del, hC, matAct_apply', matrix_of_coe']
  have h2 : ym_del (Sum.inr 0) = -(2 * (Real.sqrt Γ_m : ℂ)) • q_m (t - τ) + p_mz2 (t - τ) := by
    simp [ym_del, Mb, xm_del, um_del, hC, matAct_apply', matrix_of_coe']
  have hps := phaseShifted_membrane_output_eq φ Γ_m (q_m (t - τ)) (q_mz2 (t - τ)) (p_mz2 (t - τ))
  have hukp : u_kp_del = Sum.elim ![q_mz2 (t - τ)]
      ![-(2 * (Real.sqrt Γ_m : ℂ)) • q_m (t - τ) + p_mz2 (t - τ)] := by
    ext (i | i) <;> fin_cases i <;> simp [u_kp_del, h1, h2]
  exact ⟨h1, h2, hukp ▸ hps⟩

/-- Repaired phase-shifted feedback input `p_{s,\zeta_3}(t)` (`apr3-16`, L3448–3451) with
coefficient `2 sin φ √Γ_s` on `q_s(t - 2τ)` rather than `2 sin φ √(2 Γ_s)`. -/
theorem sec82_apr3_16_repaired {M : Type*} [AddCommGroup M] [Module ℂ M]
    (γ_s Γ_s Ω_s κ_ext γ_m Γ_m Ω_m φ τ t : ℝ) (q_s q_l p_s p_l q_m p_m : ℝ → M)
    (q_th q_z1 q_z3 p_th p_z1 p_z3 : ℝ → M) (q_mz2 p_mz2 q_mth p_mth : ℝ → M)
    (hdelay_q : q_mz2 (t - τ) =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ - τ), q_l (t - τ - τ)] ![p_s (t - τ - τ), p_l (t - τ - τ)]) +
        Sum.elim ![q_th (t - τ - τ), q_z1 (t - τ - τ), q_z3 (t - τ - τ)]
          ![p_th (t - τ - τ), p_z1 (t - τ - τ), p_z3 (t - τ - τ)]) (Sum.inl 1))
    (hdelay_p : p_mz2 (t - τ) =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ - τ), q_l (t - τ - τ)] ![p_s (t - τ - τ), p_l (t - τ - τ)]) +
        Sum.elim ![q_th (t - τ - τ), q_z1 (t - τ - τ), q_z3 (t - τ - τ)]
          ![p_th (t - τ - τ), p_z1 (t - τ - τ), p_z3 (t - τ - τ)]) (Sum.inr 1))
    (hp_rot : p_z3 t =
      (matAct (quadratureUnitary (Fin 1) *
          doubledUp (Complex.exp (Complex.I * (φ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 *
          (quadratureUnitary (Fin 1))ᴴ)
        (Sum.elim
          ![(matAct (quadC (membraneBosonicSLH γ_m Γ_m Ω_m))
              (Sum.elim ![q_m (t - τ)] ![p_m (t - τ)]) +
            Sum.elim ![q_mz2 (t - τ), q_mth (t - τ)] ![p_mz2 (t - τ), p_mth (t - τ)]) (Sum.inl 0)]
          ![(matAct (quadC (membraneBosonicSLH γ_m Γ_m Ω_m))
              (Sum.elim ![q_m (t - τ)] ![p_m (t - τ)]) +
            Sum.elim ![q_mz2 (t - τ), q_mth (t - τ)] ![p_mz2 (t - τ), p_mth (t - τ)]) (Sum.inr 0)]))
        (Sum.inr 0)) :
    p_z3 t = -(2 * Real.cos φ * Real.sqrt Γ_m : ℂ) • q_m (t - τ) +
      (2 * Real.sin φ * Real.sqrt Γ_s : ℂ) • q_s (t - 2 * τ) +
      (Real.cos φ * Real.sqrt κ_ext : ℂ) • p_l (t - 2 * τ) +
      (Real.sin φ * Real.sqrt κ_ext : ℂ) • q_l (t - 2 * τ) +
      (Real.cos φ : ℂ) • p_z1 (t - 2 * τ) + (Real.sin φ : ℂ) • q_z1 (t - 2 * τ) := by
  have h15 := (sec82_apr3_14_15_phaseShift γ_m Γ_m Ω_m φ τ t q_m p_m q_mz2 p_mz2 q_mth p_mth).2.2.2
  have h9 := sec82_apr3_9_repaired γ_s Γ_s Ω_s κ_ext τ (t - τ) q_s q_l p_s p_l q_th q_z1 q_z3
    p_th p_z1 p_z3 q_mz2 p_mz2 hdelay_q hdelay_p
  have htt : t - τ - τ = t - 2 * τ := by ring
  rw [hp_rot, h15, h9.1, h9.2, htt]; simp only [smul_add, smul_smul]; push_cast; module

/-- Repaired closed-loop delayed Heisenberg drift-plus-noise equation for the atomic spin ensemble
(`apr3-17`, L3456–3463) for arbitrary complex laser drive `α : ℂ`, combining
`spinLaserCascade_lindbladDrifts_gen`, `spinLaserCascade_noise_quadrature_eq`, and
`sec82_apr3_16_repaired`. -/
theorem sec82_apr3_17_elimination {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {γ_s Γ_s Ω_s κ_ext γ_m Γ_m Ω_m : ℝ} (hΓs : 0 ≤ Γ_s) (hκ : 0 ≤ κ_ext) (φ τ t : ℝ) (α : ℂ)
    (q_s p_s q_l p_l q_m p_m : ℝ → A) (q_th q_z1 q_z3 p_th p_z1 p_z3 : ℝ → A)
    (q_mz2 p_mz2 q_mth p_mth : ℝ → A) (hqs : star (q_s t) = q_s t) (hps : star (p_s t) = p_s t)
    (hql : star (q_l t) = q_l t) (hpl : star (p_l t) = p_l t)
    (hccr_s : q_s t * p_s t - p_s t * q_s t = Complex.I • (1 : A))
    (hccr_l : q_l t * p_l t - p_l t * q_l t = Complex.I • (1 : A))
    (hqs_ql : q_s t * q_l t = q_l t * q_s t) (hqs_pl : q_s t * p_l t = p_l t * q_s t)
    (hps_ql : p_s t * q_l t = q_l t * p_s t) (hps_pl : p_s t * p_l t = p_l t * p_s t)
    (hdelay_q : q_mz2 (t - τ) =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ - τ), q_l (t - τ - τ)] ![p_s (t - τ - τ), p_l (t - τ - τ)]) +
        Sum.elim ![q_th (t - τ - τ), q_z1 (t - τ - τ), q_z3 (t - τ - τ)]
          ![p_th (t - τ - τ), p_z1 (t - τ - τ), p_z3 (t - τ - τ)]) (Sum.inl 1))
    (hdelay_p : p_mz2 (t - τ) =
      (matAct (quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext))
          (Sum.elim ![q_s (t - τ - τ), q_l (t - τ - τ)] ![p_s (t - τ - τ), p_l (t - τ - τ)]) +
        Sum.elim ![q_th (t - τ - τ), q_z1 (t - τ - τ), q_z3 (t - τ - τ)]
          ![p_th (t - τ - τ), p_z1 (t - τ - τ), p_z3 (t - τ - τ)]) (Sum.inr 1))
    (hp_rot : p_z3 t =
      (matAct (quadratureUnitary (Fin 1) *
          doubledUp (Complex.exp (Complex.I * (φ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 *
          (quadratureUnitary (Fin 1))ᴴ)
        (Sum.elim
          ![(matAct (quadC (membraneBosonicSLH γ_m Γ_m Ω_m))
              (Sum.elim ![q_m (t - τ)] ![p_m (t - τ)]) +
            Sum.elim ![q_mz2 (t - τ), q_mth (t - τ)] ![p_mz2 (t - τ), p_mth (t - τ)]) (Sum.inl 0)]
          ![(matAct (quadC (membraneBosonicSLH γ_m Γ_m Ω_m))
              (Sum.elim ![q_m (t - τ)] ![p_m (t - τ)]) +
            Sum.elim ![q_mz2 (t - τ), q_mth (t - τ)] ![p_mz2 (t - τ), p_mth (t - τ)]) (Sum.inr 0)]))
        (Sum.inr 0)) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l t + Complex.I • p_l t)
    let G := seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s (q_s t) (p_s t)) (paddedLaserSLH κ_ext α a_l)
    let q_in := ![q_th t, q_z1 t, q_z3 t]
    let p_in := ![p_th t, p_z1 t, p_z3 t]
    let dB := fun k : Fin 3 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_in k + Complex.I • p_in k)
    let dB_star := fun k : Fin 3 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_in k - Complex.I • p_in k)
    spinLaserLindbladDrift G.L G.H (q_s t) = (Ω_s : ℂ) • p_s t ∧
    spinLaserLindbladDrift G.L G.H (p_s t) +
      ∑ k : Fin 3, ((![Complex.I * (Real.sqrt γ_s : ℂ), Complex.I * (Real.sqrt (2 * Γ_s) : ℂ),
        Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k) • dB k +
      (![-Complex.I * (Real.sqrt γ_s : ℂ), -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ),
        -Complex.I * (Real.sqrt (2 * Γ_s) : ℂ)] k) • dB_star k) =
      -(Ω_s : ℂ) • q_s t - (2 * Real.sqrt (κ_ext * Γ_s) : ℂ) • p_l t -
        (2 * Real.cos φ * Real.sqrt (κ_ext * Γ_s) : ℂ) • p_l (t - 2 * τ) -
        (2 * Real.sin φ * Real.sqrt (κ_ext * Γ_s) : ℂ) • q_l (t - 2 * τ) -
        (4 * Real.sin φ * Γ_s : ℂ) • q_s (t - 2 * τ) +
        (4 * Real.cos φ * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_m (t - τ) -
        (2 * Real.sqrt Γ_s : ℂ) •
          (p_z1 t + (Real.cos φ : ℂ) • p_z1 (t - 2 * τ) + (Real.sin φ : ℂ) • q_z1 (t - 2 * τ)) -
        (Real.sqrt (2 * γ_s) : ℂ) • p_th t -
        ((2 * α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) • (1 : A) := by
  intro a_l G q_in p_in dB dB_star
  have hd := spinLaserCascade_lindbladDrifts_gen (γ_s := γ_s) (Γ_s := Γ_s) (Ω_s := Ω_s) hκ α
    (q_s t) (p_s t) (q_l t) (p_l t) hqs hps hql hpl hccr_s hccr_l hqs_ql hqs_pl hps_ql hps_pl
  have hn := (spinLaserCascade_noise_quadrature_eq (γ_s := γ_s) (Γ_s := Γ_s) (Ω_s := Ω_s) hκ α
    (q_s t) (p_s t) (q_l t) (p_l t) hqs hps hql hpl hccr_s hccr_l hqs_ql hqs_pl hps_ql hps_pl
    q_in p_in).2.2.2.2.2.1.1
  have hp3 := sec82_apr3_16_repaired γ_s Γ_s Ω_s κ_ext γ_m Γ_m Ω_m φ τ t q_s q_l p_s p_l q_m p_m
    q_th q_z1 q_z3 p_th p_z1 p_z3 q_mz2 p_mz2 q_mth p_mth hdelay_q hdelay_p hp_rot
  refine ⟨hd.1, ?_⟩
  have h1 : (2 * Real.sqrt Γ_s : ℂ) * (2 * Real.cos φ * Real.sqrt Γ_m : ℂ) =
      (4 * Real.cos φ * Real.sqrt (Γ_s * Γ_m) : ℂ) := by
    rw [show (2 * Real.sqrt Γ_s : ℂ) * (2 * Real.cos φ * Real.sqrt Γ_m : ℂ) =
      ((4 * Real.cos φ * (Real.sqrt Γ_s * Real.sqrt Γ_m) : ℝ) : ℂ) by push_cast; ring,
      ← Real.sqrt_mul hΓs]; push_cast; rfl
  have h2 : (2 * Real.sqrt Γ_s : ℂ) * (2 * Real.sin φ * Real.sqrt Γ_s : ℂ) =
      (4 * Real.sin φ * Γ_s : ℂ) := by
    rw [show (2 * Real.sqrt Γ_s : ℂ) * (2 * Real.sin φ * Real.sqrt Γ_s : ℂ) =
      ((4 * Real.sin φ * (Real.sqrt Γ_s * Real.sqrt Γ_s) : ℝ) : ℂ) by push_cast; ring,
      Real.mul_self_sqrt hΓs]; push_cast; rfl
  have h3 : (2 * Real.sqrt Γ_s : ℂ) * (Real.cos φ * Real.sqrt κ_ext : ℂ) =
      (2 * Real.cos φ * Real.sqrt (κ_ext * Γ_s) : ℂ) := by
    rw [show (2 * Real.sqrt Γ_s : ℂ) * (Real.cos φ * Real.sqrt κ_ext : ℂ) =
      ((2 * Real.cos φ * (Real.sqrt κ_ext * Real.sqrt Γ_s) : ℝ) : ℂ) by push_cast; ring,
      ← Real.sqrt_mul hκ]; push_cast; rfl
  have h4 : (2 * Real.sqrt Γ_s : ℂ) * (Real.sin φ * Real.sqrt κ_ext : ℂ) =
      (2 * Real.sin φ * Real.sqrt (κ_ext * Γ_s) : ℂ) := by
    rw [show (2 * Real.sqrt Γ_s : ℂ) * (Real.sin φ * Real.sqrt κ_ext : ℂ) =
      ((2 * Real.sin φ * (Real.sqrt κ_ext * Real.sqrt Γ_s) : ℝ) : ℂ) by push_cast; ring,
      ← Real.sqrt_mul hκ]; push_cast; rfl
  dsimp only [G, a_l] at hd; dsimp only [dB, dB_star, q_in, p_in] at hn
  rw [hd.2.2.1, hn]
  change -(Ω_s : ℂ) • q_s t - (2 * (Real.sqrt (κ_ext * Γ_s) : ℂ)) • p_l t -
      ((2 * α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) • (1 : A) +
      (-(2 * (Real.sqrt Γ_s : ℂ)) • p_z1 t - (2 * (Real.sqrt Γ_s : ℂ)) • p_z3 t -
        (Real.sqrt (2 * γ_s) : ℂ) • p_th t) = _
  rw [hp3]; simp only [smul_add, neg_smul, smul_neg, smul_smul, h1, h2, h3, h4]; module

/-- Remark 8.2 zero-delay consistency (`apr14-1`–`apr14-3`, `apr14-7`, L3471–3501):
evaluating `spinLaserLindbladDrift ![L⁽²⁾] H_tot` on `(q_s, q_m, p_s, p_m)` reproduces exact
`-(Ω_s) q_s - 4 sin φ Γ_s q_s + 4 cos φ √(Γ_s Γ_m) q_m` and
`-(Ω_m) q_m - 4 √(Γ_s Γ_m) q_s`, matching repaired `apr3-17` and `apr3-122` at
$\tau = 0, \kappa_{\mathrm{ext}} = 0, \gamma_s = \gamma_m = 0, \alpha = 0$ (zero input noise). -/
theorem sec82_remark82_zeroDelay_consistency {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {Γ_s Γ_m Ω_s Ω_m : ℝ} (hΓs : 0 ≤ Γ_s) (hΓm : 0 ≤ Γ_m) (φ : ℝ)
    (q_s p_s q_m p_m : A) (hqs : star q_s = q_s) (hps : star p_s = p_s) (hqm : star q_m = q_m)
    (hpm : star p_m = p_m) (hccr_s : q_s * p_s - p_s * q_s = Complex.I • (1 : A))
    (hccr_m : q_m * p_m - p_m * q_m = Complex.I • (1 : A)) (hcomm_qq : q_s * q_m = q_m * q_s)
    (hcomm_qp : q_s * p_m = p_m * q_s) (hcomm_pq : p_s * q_m = q_m * p_s)
    (hcomm_pp : p_s * p_m = p_m * p_s) :
    let Lp := (Real.sqrt (2 * Γ_s) : ℂ) • q_s
    let Lk1 := (-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m
    let eφ := Complex.exp (Complex.I * (φ : ℂ))
    let eneg := Complex.exp (-Complex.I * (φ : ℂ))
    let L2 := Lp + eφ • (Lk1 + Lp)
    let H_sm := ((1 : ℂ) / (2 * Complex.I)) • (star Lk1 * Lp - star Lp * Lk1) +
      ((1 : ℂ) / (2 * Complex.I)) • (star Lp * (eφ • (Lk1 + Lp)) - star (Lk1 + Lp) * (eneg • Lp))
    let H_tot := ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s) +
      ((Ω_m / 2 : ℝ) : ℂ) • (q_m * q_m + p_m * p_m) + H_sm
    spinLaserLindbladDrift ![L2] H_tot q_s = (Ω_s : ℂ) • p_s ∧
    spinLaserLindbladDrift ![L2] H_tot q_m = (Ω_m : ℂ) • p_m ∧
    spinLaserLindbladDrift ![L2] H_tot p_s = -(Ω_s : ℂ) • q_s - (4 * Real.sin φ * Γ_s : ℂ) • q_s +
      (4 * Real.cos φ * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_m ∧
    spinLaserLindbladDrift ![L2] H_tot p_m =
      -(Ω_m : ℂ) • q_m - (4 * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_s := by
  intro Lp Lk1 eφ eneg L2 H_sm H_tot
  let cm : ℂ := -Complex.I * eφ * (Real.sqrt (2 * Γ_m) : ℂ)
  let cs : ℂ := (1 + eφ) * (Real.sqrt (2 * Γ_s) : ℂ)
  have hL2 : L2 = cm • q_m + cs • q_s := by
    dsimp only [L2, Lp, Lk1, eφ, cm, cs]; exact spinMembraneL2_eq Γ_s Γ_m φ q_s q_m
  have hH_tot : H_tot = ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s) +
      ((Ω_m / 2 : ℝ) : ℂ) • (q_m * q_m + p_m * p_m) +
      (((1 - Real.cos φ) * (2 * Real.sqrt (Γ_m * Γ_s)) : ℝ) : ℂ) • (q_s * q_m) +
      ((2 * Real.sin φ * Γ_s : ℝ) : ℂ) • (q_s * q_s) := by
    dsimp only [H_tot, H_sm, Lp, Lk1, eφ, eneg]
    rw [spinMembraneHeff_eq q_s q_m hqs hqm hcomm_qq hΓs hΓm φ]; module
  have hpqs : p_s * q_s - q_s * p_s = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hccr_s
  have hpqm : p_m * q_m - q_m * p_m = (-Complex.I) • (1 : A) := by
    simpa [neg_sub, neg_smul] using congrArg Neg.neg hccr_m
  have hz (x y : A) (h : x * y = y * x) : x * y - y * x = (0 : ℂ) • (1 : A) := by
    rw [zero_smul, sub_eq_zero]; exact h
  have hself (x : A) : x * (x * x) - (x * x) * x = 0 := by noncomm_ring
  have hsq_split (u v x : A) : x * (u * u + v * v) - (u * u + v * v) * x =
      (x * (u * u) - (u * u) * x) + (x * (v * v) - (v * v) * x) := by noncomm_ring
  have hlin2 (x y₁ y₂ : A) (k₁ k₂ : ℂ) : x * (k₁ • y₁ + k₂ • y₂) - (k₁ • y₁ + k₂ • y₂) * x =
      k₁ • (x * y₁ - y₁ * x) + k₂ • (x * y₂ - y₂ * x) := by
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; module
  have h_comm4 (x u₁ u₂ u₃ u₄ : A) (c₁ c₂ c₃ c₄ : ℂ) :
      x * (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄) -
        (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄) * x =
        c₁ • (x * u₁ - u₁ * x) + c₂ • (x * u₂ - u₂ * x) + c₃ • (x * u₃ - u₃ * x) +
          c₄ • (x * u₄ - u₄ * x) := by
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; module
  have hcomm_L2_qs : q_s * L2 - L2 * q_s = 0 := by
    rw [hL2, hlin2, hz q_s q_m hcomm_qq, zero_smul, smul_zero, sub_self, smul_zero, add_zero]
  have hcomm_L2_qm : q_m * L2 - L2 * q_m = 0 := by
    rw [hL2, hlin2, sub_self, smul_zero, hz q_m q_s hcomm_qq.symm, zero_smul, smul_zero, add_zero]
  have hcomm_L2_ps : p_s * (cm • q_m + cs • q_s) - (cm • q_m + cs • q_s) * p_s =
      (-Complex.I * cs) • (1 : A) := by
    rw [hlin2, hz p_s q_m hcomm_pq, zero_smul, smul_zero, zero_add, hpqs, smul_smul, mul_comm]
  have hcomm_L2_pm : p_m * (cm • q_m + cs • q_s) - (cm • q_m + cs • q_s) * p_m =
      (-Complex.I * cm) • (1 : A) := by
    rw [hlin2, hpqm, hz p_m q_s hcomm_qp.symm, zero_smul, smul_zero, add_zero, smul_smul, mul_comm]
  have hdrift1 (L H X : A) : spinLaserLindbladDrift ![L] H X = -Complex.I • (X * H - H * X) +
      (1 / 2 : ℂ) • (star L * (X * L - L * X) + (star L * X - X * star L) * L) := by
    simp [spinLaserLindbladDrift_def]
  have heφ_add : eφ + Complex.exp (-Complex.I * (φ : ℂ)) = (2 * Real.cos φ : ℂ) := by
    dsimp only [eφ]
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have heφ_st : star eφ = Complex.exp (-Complex.I * (φ : ℂ)) := by
    dsimp only [eφ]; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have heprod : eφ * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    dsimp only [eφ]; rw [← Complex.exp_add]; simp
  have hbr : (1 + eφ) * Complex.exp (-Complex.I * (φ : ℂ)) +
      (1 + Complex.exp (-Complex.I * (φ : ℂ))) * eφ = 2 + (2 * Real.cos φ : ℂ) := by
    calc _ = 2 * (eφ * Complex.exp (-Complex.I * (φ : ℂ))) +
          (eφ + Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = 2 + (2 * Real.cos φ : ℂ) := by rw [heprod, heφ_add]; ring
  have hcm_st : star cm = Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) *
      (Real.sqrt (2 * Γ_m) : ℂ) := by
    dsimp only [cm]
    rw [star_mul, star_mul, star_neg, heφ_st, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
    ring
  have hcs_st : star cs = (1 + Complex.exp (-Complex.I * (φ : ℂ))) *
      (Real.sqrt (2 * Γ_s) : ℂ) := by
    dsimp only [cs]
    rw [star_mul, star_add, star_one, heφ_st, Complex.star_def, Complex.conj_ofReal]; ring
  have hst_negI (z : ℂ) : star (-Complex.I * z) = Complex.I * star z := by
    rw [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_comm]
  have hsqrt_sm : (Real.sqrt (2 * Γ_s) : ℂ) * (Real.sqrt (2 * Γ_m) : ℂ) =
      (2 * Real.sqrt (Γ_s * Γ_m) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Γ_s,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Γ_m, mul_mul_mul_comm,
      Real.mul_self_sqrt (by norm_num), ← Real.sqrt_mul hΓs]; push_cast; rfl
  have hI1 (a : ℂ) : -Complex.I * (a * -Complex.I) = -a := by
    rw [mul_left_comm, neg_mul_neg, Complex.I_mul_I, mul_neg, mul_one]
  have hI2 (a : ℂ) : -Complex.I * (a * -(2 * Complex.I)) = -(2 * a) := by
    calc _ = (Complex.I * Complex.I) * (2 * a) := by ring
      _ = -(2 * a) := by rw [Complex.I_mul_I]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hqH : q_s * H_tot - H_tot * q_s = (Complex.I * (Ω_s : ℂ)) • p_s := by
      rw [hH_tot, h_comm4, hsq_split, hsq_split, hself q_s, zero_add, comm_sq_right hccr_s,
        comm_mul_lr (hz q_s q_m hcomm_qq) (hz q_s q_m hcomm_qq),
        comm_mul_lr (hz q_s p_m hcomm_qp) (hz q_s p_m hcomm_qp),
        comm_mul_lr (hz q_s q_s rfl) (hz q_s q_m hcomm_qq)]
      simp [smul_smul]; module
    rw [hdrift1, dissipator_zero_ex hqs hcomm_L2_qs, hqH, add_zero, smul_smul,
      show (-Complex.I) * (Complex.I * (Ω_s : ℂ)) = (Ω_s : ℂ) by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
  · have hqH : q_m * H_tot - H_tot * q_m = (Complex.I * (Ω_m : ℂ)) • p_m := by
      rw [hH_tot, h_comm4, hsq_split, hsq_split,
        comm_mul_lr (hz q_m q_s hcomm_qq.symm) (hz q_m q_s hcomm_qq.symm),
        comm_mul_lr (hz q_m p_s hcomm_pq.symm) (hz q_m p_s hcomm_pq.symm),
        hself q_m, zero_add, comm_sq_right hccr_m,
        comm_mul_lr (hz q_m q_s hcomm_qq.symm) (hz q_m q_m rfl)]
      simp [smul_smul]; module
    rw [hdrift1, dissipator_zero_ex hqm hcomm_L2_qm, hqH, add_zero, smul_smul,
      show (-Complex.I) * (Complex.I * (Ω_m : ℂ)) = (Ω_m : ℂ) by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
  · have hpH : -Complex.I • (p_s * H_tot - H_tot * p_s) = -(Ω_s : ℂ) • q_s -
        ((2 - 2 * Real.cos φ) * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_m -
        (4 * Real.sin φ * Γ_s : ℂ) • q_s := by
      rw [hH_tot, h_comm4, hsq_split, hsq_split, comm_sq_left hccr_s, hself p_s, add_zero,
        comm_mul_lr (hz p_s q_m hcomm_pq) (hz p_s q_m hcomm_pq),
        comm_mul_lr (hz p_s p_m hcomm_pp) (hz p_s p_m hcomm_pp),
        comm_mul_lr hpqs (hz p_s q_m hcomm_pq)]
      simp only [zero_smul, add_zero, smul_add, smul_smul]
      rw [hI2, hI2, hI1, mul_comm Γ_m Γ_s]; push_cast; module
    have hd := dissipator_lin2_scalar hps hqm hqs hcomm_L2_ps
    have hs1 : (1 / 2 : ℂ) * (-Complex.I * cs) * star cm +
        (1 / 2 : ℂ) * star (-Complex.I * cs) * cm =
        ((2 + 2 * Real.cos φ) * Real.sqrt (Γ_s * Γ_m) : ℂ) := by
      rw [hst_negI, hcm_st, hcs_st]
      calc _ = (1 / 2 : ℂ) * (-(Complex.I * Complex.I)) *
            ((Real.sqrt (2 * Γ_s) : ℂ) * (Real.sqrt (2 * Γ_m) : ℂ)) *
            ((1 + eφ) * Complex.exp (-Complex.I * (φ : ℂ)) +
              (1 + Complex.exp (-Complex.I * (φ : ℂ))) * eφ) := by dsimp only [cm, cs]; ring
        _ = _ := by rw [Complex.I_mul_I, hsqrt_sm, hbr]; push_cast; ring
    have hs2 : (1 / 2 : ℂ) * (-Complex.I * cs) * star cs +
        (1 / 2 : ℂ) * star (-Complex.I * cs) * cs = 0 := by rw [hst_negI]; ring
    rw [hdrift1, hpH, hL2]; dsimp only at hd; rw [hd, hs1, hs2, zero_smul, add_zero]
    push_cast; module
  · have hpH : -Complex.I • (p_m * H_tot - H_tot * p_m) = -(Ω_m : ℂ) • q_m -
        ((2 - 2 * Real.cos φ) * Real.sqrt (Γ_s * Γ_m) : ℂ) • q_s := by
      rw [hH_tot, h_comm4, hsq_split, hsq_split,
        comm_mul_lr (hz p_m q_s hcomm_qp.symm) (hz p_m q_s hcomm_qp.symm),
        comm_mul_lr (hz p_m p_s hcomm_pp.symm) (hz p_m p_s hcomm_pp.symm),
        comm_sq_left hccr_m, hself p_m, add_zero,
        comm_mul_lr (hz p_m q_s hcomm_qp.symm) hpqm]
      simp only [zero_smul, add_zero, zero_add, smul_add, smul_smul]
      rw [hI2, hI1, mul_comm Γ_m Γ_s]; push_cast; module
    have hd := dissipator_lin2_scalar hpm hqm hqs hcomm_L2_pm
    have hs1 : (1 / 2 : ℂ) * (-Complex.I * cm) * star cm +
        (1 / 2 : ℂ) * star (-Complex.I * cm) * cm = 0 := by rw [hst_negI]; ring
    have hs2 : (1 / 2 : ℂ) * (-Complex.I * cm) * star cs +
        (1 / 2 : ℂ) * star (-Complex.I * cm) * cs =
        -((2 + 2 * Real.cos φ) * Real.sqrt (Γ_s * Γ_m) : ℂ) := by
      rw [hst_negI, hcm_st, hcs_st]
      calc _ = (1 / 2 : ℂ) * (Complex.I * Complex.I) *
            ((Real.sqrt (2 * Γ_s) : ℂ) * (Real.sqrt (2 * Γ_m) : ℂ)) *
            ((1 + eφ) * Complex.exp (-Complex.I * (φ : ℂ)) +
              (1 + Complex.exp (-Complex.I * (φ : ℂ))) * eφ) := by dsimp only [cm, cs]; ring
        _ = _ := by rw [Complex.I_mul_I, hsqrt_sm, hbr]; push_cast; ring
    rw [hdrift1, hpH, hL2]; dsimp only at hd; rw [hd, hs1, hs2, zero_smul, zero_add]
    push_cast; module

end DelayedFeedbackLoop

/-! ### Subsection 8.2 Errata Counterexamples -/

section Sec82ErrataCounterexamples

private lemma ne_two_mul_sqrt_two : (2 : ℂ) ≠ 2 * Real.sqrt 2 := fun h ↦ by
  have hr : (2 : ℝ) = 2 * Real.sqrt 2 := by exact_mod_cast h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma neg_two_ne_neg_one_add_sqrt_two : (-2 : ℂ) ≠ -(1 + Real.sqrt 2) := fun h ↦ by
  have hr : (-2 : ℝ) = -(1 + Real.sqrt 2) := by exact_mod_cast h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma neg_two_ne_neg_two_mul_sqrt_two : (-2 : ℂ) ≠ -(2 * Real.sqrt 2) := fun h ↦ by
  have hr : (-2 : ℝ) = -(2 * Real.sqrt 2) := by exact_mod_cast h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Eq. `apr3-3` counterexample (`ZD22_ARC_may25.tex:3184`): for $\alpha = \imath$ and
$\Gamma_s = 1/2$ over any nontrivial complex $\ast$-algebra with `[q_s, p_s] = \imath \cdot 1`,
`H_c` differs from the real-$\alpha$ formula by `q_s ≠ 0`. -/
theorem spinLaserCascade_H_alpha_I_ne {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Nontrivial A] (γ_s Ω_s κ_ext : ℝ) (hκ : 0 ≤ κ_ext) (q_s p_s q_l p_l : A)
    (hqs : star q_s = q_s) (hql : star q_l = q_l) (hpl : star p_l = p_l)
    (hccr_s : q_s * p_s - p_s * q_s = Complex.I • (1 : A))
    (hcomm_q : q_s * q_l = q_l * q_s) (hcomm_p : q_s * p_l = p_l * q_s) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    (seriesSLH (spinEnsembleSLH γ_s (1 / 2) Ω_s q_s p_s)
        (paddedLaserSLH κ_ext Complex.I a_l)).H ≠
      ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s) +
        (Real.sqrt (κ_ext * (1 / 2)) : ℂ) • (q_s * p_l) := by
  intro a_l heq
  have hgen := spinLaserCascade_H_gen (γ_s := γ_s) (Γ_s := 1 / 2) (Ω_s := Ω_s) hκ Complex.I
    q_s p_s q_l p_l hqs hql hpl hcomm_q hcomm_p
  dsimp only at hgen
  rw [hgen, show Complex.I.im * Real.sqrt (2 * (1 / 2)) = (1 : ℝ) by norm_num, Complex.ofReal_one,
    one_smul, add_eq_left] at heq
  rw [heq, zero_mul, mul_zero, sub_self] at hccr_s
  have h1 : (1 : A) = 0 := by
    have hmul := congrArg (-Complex.I • ·) hccr_s
    simp only [smul_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hmul
    exact hmul.symm
  exact one_ne_zero h1

/-- Counterexamples to the extra $\sqrt{2}$ factors in Eqs. `apr3-6`–`apr3-9`
(`ZD22_ARC_may25.tex:3241–3305`) at $\gamma_s = \Gamma_s = \Omega_s = \kappa_{\mathrm{ext}} = 1$. -/
theorem sec82_cascade_sqrt2_counterexample :
    let G := cascadeBosonicSLH 1 1 1 1
    quadC G (Sum.inl 1) (Sum.inl 0) = 2 ∧ (2 : ℂ) ≠ 2 * Real.sqrt 2 ∧
    quadC G (Sum.inl 2) (Sum.inl 0) = 2 ∧
    quadA G (Sum.inr 0) (Sum.inr 1) = -2 ∧ (-2 : ℂ) ≠ -(1 + Real.sqrt 2) ∧
    quadB G (Sum.inr 0) (Sum.inr 1) = -2 ∧ (-2 : ℂ) ≠ -(2 * Real.sqrt 2) ∧
    quadB G (Sum.inr 0) (Sum.inr 2) = -2 := by
  intro G
  have hC := quadC_cascadeBosonicSLH 1 1 1 1
  have hB := (cascadeBosonicSLH_quadDB 1 1 1 1).2
  have hA := quadA_cascadeBosonicSLH (γ_s := 1) (Γ_s := 1) (Ω_s := 1) (κ_ext := 1) (by norm_num)
  refine ⟨?_, ne_two_mul_sqrt_two, ?_, ?_, neg_two_ne_neg_one_add_sqrt_two, ?_,
    neg_two_ne_neg_two_mul_sqrt_two, ?_⟩ <;>
    simp [G, hC, hA, hB, matrix_of_coe']

/-- Counterexample for Eq. `apr3-122` (`ZD22_ARC_may25.tex:3407–3408`) showing both the
$-4\sqrt{\Gamma_s\Gamma_m} \neq -4\sqrt{2\Gamma_s\Gamma_m}$ coefficient discrepancy and the
$-2\sqrt{\Gamma_m}\mathbf{q}_{s,\zeta_1}(t-\tau)$ vs $-2\sqrt{\Gamma_m}\mathbf{q}_{s,\zeta_2}(t)$
channel/delay mismatch. -/
theorem sec82_apr3_122_counterexample :
    let Mb := membraneBosonicSLH (0 : ℝ) 1 1
    let x_m : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim ![0] ![0]
    let u_m₁ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![2, 0] ![0, 0]
    let d₁ := (matAct (quadA Mb) x_m + matAct (quadB Mb) u_m₁) (Sum.inr 0)
    let u_m₂ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, 0]
    let d₂ := (matAct (quadA Mb) x_m + matAct (quadB Mb) u_m₂) (Sum.inr 0)
    d₁ = -4 ∧ (-4 : ℂ) ≠ -(4 * Real.sqrt 2) ∧ d₂ = -2 ∧ (-2 : ℂ) ≠ 0 := by
  have hM := membraneBosonicSLH_quadDCBA 0 1 1
  refine ⟨?_, fun h ↦ by
      have hr : (-4 : ℝ) = -(4 * Real.sqrt 2) := by exact_mod_cast h
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
    ?_, by norm_num⟩
  · simp [hM.2.2.1, hM.2.2.2, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_two,
      matrix_of_coe']
    norm_num
  · simp [hM.2.2.1, hM.2.2.2, matAct_apply', Fintype.sum_sum_type, Fin.sum_univ_two,
      matrix_of_coe']

/-- Counterexample for Eq. `apr3-17` (`ZD22_ARC_may25.tex:3458–3461`) at
$\gamma_s = 0, \Gamma_s = \Gamma_m = \kappa_{\mathrm{ext}} = \Omega_s = 1$: every displayed
$\sqrt{2}/2$-factor and delay/channel index on $\mathbf{p}_l(t)$, $\mathbf{p}_l(t-2\tau)$,
$\mathbf{q}_l(t-2\tau)$, $\mathbf{q}_s(t-2\tau)$, $\mathbf{q}_m(t-\tau)$, and $\zeta_1(t-2\tau)$
vs $\zeta_3(t)$ disagrees with the exact closed-loop elimination `sec82_apr3_17_elimination`. -/
theorem sec82_apr3_17_counterexample :
    (-(2 * Real.sqrt (1 * 1) : ℂ) = -2 ∧ (-2 : ℂ) ≠ -(1 + Real.sqrt 2)) ∧
    (-(2 * Real.cos 0 * Real.sqrt (1 * 1) : ℂ) = -2 ∧ (-2 : ℂ) ≠ -(2 * Real.sqrt 2)) ∧
    (-(2 * Real.sin (Real.pi / 2) * Real.sqrt (1 * 1) : ℂ) = -2) ∧
    (-(4 * Real.sin (Real.pi / 2) * 1 : ℂ) = -4 ∧ (-4 : ℂ) ≠ -8) ∧
    ((4 * Real.cos 0 * Real.sqrt (1 * 1) : ℂ) = 4 ∧ (4 : ℂ) ≠ 4 * Real.sqrt 2) ∧
    (-(2 * Real.sqrt 1 : ℂ) * (Real.cos 0 : ℂ) = -2 ∧ (-2 : ℂ) ≠ 0) := by
  refine ⟨⟨by norm_num, neg_two_ne_neg_one_add_sqrt_two⟩,
    ⟨by simp, neg_two_ne_neg_two_mul_sqrt_two⟩, by simp, ⟨by simp, by norm_num⟩,
    ⟨by simp, fun h ↦ by
      have hr : (4 : ℝ) = 4 * Real.sqrt 2 := by exact_mod_cast h
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩,
    ⟨by simp, by norm_num⟩⟩

end Sec82ErrataCounterexamples
end Sec82HeisenbergAndDelay
end Papers.arxiv_2205_04080
