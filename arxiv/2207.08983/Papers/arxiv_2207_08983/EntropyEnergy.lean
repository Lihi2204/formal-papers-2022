module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08983.SublevelBarrier

/-!
# Uniform Trudinger-Like and Energy-Like Bounds (Theorem 1)

Formalization of **Theorem 1** (`\label{thm:main1}` / `\label{thm:main}`) in Bin Guo and
Duong H. Phong, *Uniform entropy and energy bounds for fully non-linear equations*
(`arXiv:2207.08983v1`, Sections 2–3):

For any compact $n$-dimensional Kähler manifold $(X, \omega_X)$, any Kähler form
$\omega \le \kappa \omega_X$, any admissible symmetric cone operator $(f, \Gamma)$ with
determinant lower bound $\gamma > 0$, and any $p > 0$, every $C^2$ solution $\varphi$ of
$$f(\lambda[h_\varphi]) = c_\omega e^{F_\omega}, \quad \sup_X \varphi = 0, \quad
\lambda[h_\varphi] \in \Gamma$$
satisfies uniform Trudinger-like and energy-like estimates:
1. $\int_X e^{\alpha (-\varphi)^q} \omega_X^n \le C_T$,
2. $\int_X (-\varphi)^{pq} e^{n F_\omega} \omega_X^n \le C_e$,
where $q = \frac{n}{n-p}$ for $p < n$ and $q > 0$ is arbitrary for $p \ge n$, and the constants
$\alpha > 0$, $C_T > 0$, $C_e > 0$ depend only on $(n, p, q, \omega_X, \kappa, \gamma)$ and upper
bounds for $c_\omega^n / V_\omega$ and $\mathrm{Ent}_p(e^{n F_\omega})$.

## Main declarations

* `Papers.arxiv_2207_08983.theorem1_trudinger_and_energy`: **Theorem 1**
  for all $p > 0$ ($p < n$, $p = n$, and $p > n$).

## Source correspondence

* `main.tex`: Section 2, Section 3 (Steps 1–4,
  `\label{eqn:aux}`–`\label{eqn:thm 1}`).

## Formalization notes

In `main.tex:336` (`\label{thm:main1}` / `\label{thm:main}`,
`arXiv:2207.08983v1`), the parameter list for the Trudinger exponent $\alpha > 0$ omits the
entropy bound $K$ (as well as $\omega_X$ and $q$), whereas Step 4 (`main.tex:579-581`) chooses
$\alpha$ depending on $C_6$ (which depends on $K, \omega_X, q$) and $\alpha(X, \kappa\omega_X)$.
Accordingly, `theorem1_trudinger_and_energy` proves the sharp repaired dependence with
$\alpha = \alpha(n, p, q, \omega_X, \kappa, \gamma, M_{\mathrm{vol}}, K)$. Necessity of the
dependence on $K$ is formally proved on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$ in
`Papers.arxiv_2207_08983.theorem1_alpha_must_depend_on_entropy` and
`Papers.arxiv_2207_08983.theorem1_no_entropy_independent_alpha` (`TrudingerCounterexample.lean`).
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2207_08983

private lemma continuous_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### Proof of Theorem 1 for `0 < p ≤ n` and General `p > 0` -/

section Theorem1Main

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

omit [T2Space X] [ConnectedSpace X] [Nonempty X] in
/-- **Step 4 of Theorem 1**: deduces the Trudinger-like exponential bound from the Step 2
auxiliary Monge–Ampère barrier estimate and uniform Tian $\alpha$-invariant. -/
private lemma theorem1_step4_trudinger
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ}
    (hn0 : 0 < n) {κ : ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {Cε CΛ sbar Asbar Asbar_bd β CX : ℝ}
    (hCε_pos : 0 < Cε) (hCΛ_pos : 0 < CΛ) (hsbar_pos : 0 < sbar)
    (hAsbar_bd_pos : 0 < Asbar_bd) (hβ : 0 < β)
    (hTian : ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X}, ω₀.IsKahler E →
      (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
        ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
          κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
      ∀ {ψ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯}, ψ ∈ ω₀.kahlerPotentials →
        sSup (Set.range ψ) = 0 →
        ∫ x : X, Real.exp (-β * ψ x) ∂hωX.kahlerVolMeasure ≤ CX)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E)
    (hω_le : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v])
    {φ : X → ℝ} (hφ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ) (hφ_np : ∀ x : X, φ x ≤ 0)
    {ψ_bar : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯} {Ask_bar : ℕ → ℝ}
    (hψbar_mem : ∀ k : ℕ, ψ_bar k ∈ ω₀.kahlerPotentials)
    (hψbar_sup : ∀ k : ℕ, sSup (Set.range (ψ_bar k)) = 0)
    (hAskbar_pos : ∀ k : ℕ, 0 < Ask_bar k)
    (hAskbar_lim : Tendsto Ask_bar atTop (𝓝 Asbar))
    (hbar_pt : ∀ (k : ℕ) (x : X),
      -φ x - sbar ≤ Cε * Ask_bar k ^ ((1 : ℝ) / ((n : ℝ) + p * q)) *
        (-ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / (p * q))) ^ ((n : ℝ) / ((n : ℝ) + p * q)))
    (hψbar_np : ∀ (k : ℕ) (x : X), ψ_bar k x ≤ 0)
    (hq_le_inv_b : q ≤ ((n : ℝ) + p * q) / (n : ℝ))
    (hAsbar_le : Asbar ≤ Asbar_bd - 1) :
    let a : ℝ := p * q
    let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
    let C9 : ℝ := Cε ^ (((n : ℝ) + a) / (n : ℝ)) * (2 : ℝ) * max 1 CΛ
    let α₀ : ℝ := min 1 (β / (2 * C9 * Asbar_bd ^ ((1 : ℝ) / (n : ℝ))))
    let α : ℝ := α₀ / (2 : ℝ) ^ (((n : ℝ) + a) / (n : ℝ))
    let C10 : ℝ := C9 * α₀ * Asbar_bd ^ (((n : ℝ) + a) / ((n : ℝ) * a))
    let CT : ℝ := Real.exp α *
      (VX * Real.exp (α * sbar ^ (((n : ℝ) + a) / (n : ℝ))) +
        Real.exp (C10 + α₀ * sbar ^ (((n : ℝ) + a) / (n : ℝ))) * CX)
    ∫ x : X, Real.exp (α * (-φ x) ^ q) ∂hωX.kahlerVolMeasure ≤ CT := by
  intro a VX C9 α₀ α C10 CT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have ha_pos : 0 < a := mul_pos hp hq
  have hna_pos : 0 < (n : ℝ) + a := by linarith
  let b : ℝ := (n : ℝ) / ((n : ℝ) + a)
  have hC9_pos : 0 < C9 := by positivity
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (by positivity)
  have hα_pos : 0 < α := by positivity
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hAskbar_lim 1 zero_lt_one)
  have hAsk0_le : Ask_bar k₀ ≤ Asbar_bd := by
    have hd := Real.dist_eq (Ask_bar k₀) Asbar ▸ hk₀ k₀ le_rfl
    linarith [(abs_lt.mp hd).2]
  have hα₀_C9 : α₀ * C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) ≤ β / 2 := by
    have h1 : α₀ ≤ β / (2 * C9 * Asbar_bd ^ ((1 : ℝ) / (n : ℝ))) := min_le_right _ _
    have h2 : Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) ≤ Asbar_bd ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (hAskbar_pos k₀).le hAsk0_le (by positivity)
    calc α₀ * C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ))
        ≤ (β / (2 * C9 * Asbar_bd ^ ((1 : ℝ) / (n : ℝ)))) * C9 *
            Asbar_bd ^ ((1 : ℝ) / (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hC9_pos.le) h2
            (Real.rpow_nonneg (hAskbar_pos k₀).le _) (by positivity)
      _ = β / 2 := by
          have hC9_ne : C9 ≠ 0 := hC9_pos.ne'
          have hAs_ne : Asbar_bd ^ ((1 : ℝ) / (n : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hAsbar_bd_pos _).ne'
          field_simp [hC9_ne, hAs_ne]
  let inv_b : ℝ := ((n : ℝ) + a) / (n : ℝ)
  have hinv_b_pos : 0 < inv_b := by positivity
  let Ωsbar : Set X := {z : X | 0 < -φ z - sbar}
  have hΩsbar_open : IsOpen Ωsbar :=
    isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
  have hpt_Ωsbar : ∀ x ∈ Ωsbar,
      Real.exp (α * (-φ x) ^ q) ≤
        Real.exp α * Real.exp (C10 + α₀ * sbar ^ inv_b) * Real.exp (-β * ψ_bar k₀ x) := by
    intro x hx
    have hx_pos : 0 < -φ x - sbar := hx
    have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
    have hq_bd : (-φ x) ^ q ≤ 1 + (-φ x) ^ inv_b := by
      rcases le_total (-φ x) 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one hx_nn hle1 hq.le, Real.rpow_nonneg hx_nn inv_b]
      · linarith [Real.rpow_le_rpow_of_exponent_le hgt1 hq_le_inv_b]
    have htri_pow :
        (-φ x) ^ inv_b ≤ (2 : ℝ) ^ inv_b * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b) := by
      let u₁ : ℝ := -φ x - sbar
      let u₂ : ℝ := sbar
      have hsum : -φ x = u₁ + u₂ := by dsimp only [u₁, u₂]; ring
      have hmax : u₁ + u₂ ≤ 2 * max u₁ u₂ := by
        linarith [le_max_left u₁ u₂, le_max_right u₁ u₂]
      calc (-φ x) ^ inv_b = (u₁ + u₂) ^ inv_b := by rw [hsum]
        _ ≤ (2 * max u₁ u₂) ^ inv_b :=
              Real.rpow_le_rpow (by linarith) hmax hinv_b_pos.le
        _ = (2 : ℝ) ^ inv_b * (max u₁ u₂) ^ inv_b :=
              Real.mul_rpow zero_le_two (le_trans hx_pos.le (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ inv_b * (u₁ ^ inv_b + u₂ ^ inv_b) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total u₁ u₂ with h12 | h12
              · rw [max_eq_right h12]; linarith [Real.rpow_nonneg hx_pos.le inv_b]
              · rw [max_eq_left h12]; linarith [Real.rpow_nonneg hsbar_pos.le inv_b]
    have hb_x : -φ x - sbar ≤
        Cε * Ask_bar k₀ ^ ((1 : ℝ) / ((n : ℝ) + a)) *
          (-ψ_bar k₀ x + CΛ * Ask_bar k₀ ^ ((1 : ℝ) / a)) ^ b := hbar_pt k₀ x
    have hpow_bar : (-φ x - sbar) ^ inv_b ≤
        (Cε * Ask_bar k₀ ^ ((1 : ℝ) / ((n : ℝ) + a)) *
          (-ψ_bar k₀ x + CΛ * Ask_bar k₀ ^ ((1 : ℝ) / a)) ^ b) ^ inv_b :=
      Real.rpow_le_rpow hx_pos.le hb_x hinv_b_pos.le
    have hbar_expand :
        (Cε * Ask_bar k₀ ^ ((1 : ℝ) / ((n : ℝ) + a)) *
          (-ψ_bar k₀ x + CΛ * Ask_bar k₀ ^ ((1 : ℝ) / a)) ^ b) ^ inv_b ≤
        C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) +
          C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) := by
      have hbase1 : 0 ≤ Cε * Ask_bar k₀ ^ ((1 : ℝ) / ((n : ℝ) + a)) :=
        mul_nonneg hCε_pos.le (Real.rpow_nonneg (hAskbar_pos k₀).le _)
      have hψ_nn' : 0 ≤ -ψ_bar k₀ x := by have := hψbar_np k₀ x; linarith
      have hbase2 : 0 ≤ -ψ_bar k₀ x + CΛ * Ask_bar k₀ ^ ((1 : ℝ) / a) :=
        add_nonneg hψ_nn' (mul_nonneg hCΛ_pos.le (Real.rpow_nonneg (hAskbar_pos k₀).le _))
      rw [Real.mul_rpow hbase1 (Real.rpow_nonneg hbase2 b),
        Real.mul_rpow hCε_pos.le (Real.rpow_nonneg (hAskbar_pos k₀).le _),
        ← Real.rpow_mul (hAskbar_pos k₀).le,
        ← Real.rpow_mul hbase2]
      have he1 : (1 : ℝ) / ((n : ℝ) + a) * inv_b = (1 : ℝ) / (n : ℝ) := by
        dsimp only [inv_b]; field_simp [hn_pos.ne', hna_pos.ne']
      have he2 : b * inv_b = 1 := by
        dsimp only [b, inv_b]; field_simp [hn_pos.ne', hna_pos.ne']
      rw [he1, he2, Real.rpow_one]
      have hC9_ge1 : Cε ^ inv_b ≤ C9 := by
        dsimp only [C9, inv_b]
        have h1 : (1 : ℝ) ≤ 2 * max 1 CΛ := by
          linarith [le_max_left (1 : ℝ) CΛ]
        calc Cε ^ (((n : ℝ) + a) / (n : ℝ)) = Cε ^ (((n : ℝ) + a) / (n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ Cε ^ (((n : ℝ) + a) / (n : ℝ)) * (2 * max 1 CΛ) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hCε_pos.le _)
          _ = Cε ^ (((n : ℝ) + a) / (n : ℝ)) * 2 * max 1 CΛ := by ring
      have hC9_ge2 : Cε ^ inv_b * CΛ ≤ C9 := by
        dsimp only [C9, inv_b]
        have h1 : CΛ ≤ 2 * max 1 CΛ := by
          linarith [le_max_right (1 : ℝ) CΛ, le_max_left (1 : ℝ) CΛ]
        calc Cε ^ (((n : ℝ) + a) / (n : ℝ)) * CΛ
            ≤ Cε ^ (((n : ℝ) + a) / (n : ℝ)) * (2 * max 1 CΛ) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hCε_pos.le _)
          _ = Cε ^ (((n : ℝ) + a) / (n : ℝ)) * 2 * max 1 CΛ := by ring
      have hpow_comb : Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * Ask_bar k₀ ^ ((1 : ℝ) / a) =
          Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) := by
        rw [← Real.rpow_add (hAskbar_pos k₀)]
        congr 1; field_simp [hn_pos.ne', ha_pos.ne']; ring
      have hψ_nn : 0 ≤ -ψ_bar k₀ x := by have := hψbar_np k₀ x; linarith
      calc Cε ^ inv_b * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) *
            (-ψ_bar k₀ x + CΛ * Ask_bar k₀ ^ ((1 : ℝ) / a))
          = (Cε ^ inv_b) * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) +
              (Cε ^ inv_b * CΛ) * (Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) *
                Ask_bar k₀ ^ ((1 : ℝ) / a)) := by ring
        _ ≤ C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) +
              C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) := by
            rw [hpow_comb]
            have hAsk1 : 0 ≤ Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) :=
              Real.rpow_nonneg (hAskbar_pos k₀).le _
            have hAsk2 : 0 ≤ Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) :=
              Real.rpow_nonneg (hAskbar_pos k₀).le _
            have ht1 : Cε ^ inv_b * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) ≤
                C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC9_ge1 hAsk1) hψ_nn
            have ht2 : (Cε ^ inv_b * CΛ) * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) ≤
                C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) :=
              mul_le_mul_of_nonneg_right hC9_ge2 hAsk2
            linarith
    have hα₀_bound :
        α₀ * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b) ≤
          (C10 + α₀ * sbar ^ inv_b) + (-β * ψ_bar k₀ x) := by
      have hC10_ge : α₀ * C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) ≤ C10 := by
        dsimp only [C10]
        have hpow : Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) ≤
            Asbar_bd ^ (((n : ℝ) + a) / ((n : ℝ) * a)) :=
          Real.rpow_le_rpow (hAskbar_pos k₀).le hAsk0_le (by positivity)
        calc α₀ * C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a))
            = C9 * α₀ * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) := by ring
          _ ≤ C9 * α₀ * Asbar_bd ^ (((n : ℝ) + a) / ((n : ℝ) * a)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hC9_pos.le hα₀_pos.le)
      have hψ_term : α₀ * C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) ≤
          -β * ψ_bar k₀ x := by
        have hψ_nn : 0 ≤ -ψ_bar k₀ x := by have := hψbar_np k₀ x; linarith
        have hhalf_le : β / 2 ≤ β := by linarith
        calc α₀ * C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x)
            ≤ (β / 2) * (-ψ_bar k₀ x) :=
              mul_le_mul_of_nonneg_right hα₀_C9 hψ_nn
          _ ≤ β * (-ψ_bar k₀ x) := mul_le_mul_of_nonneg_right hhalf_le hψ_nn
          _ = -β * ψ_bar k₀ x := by ring
      calc α₀ * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b)
          ≤ α₀ * ((C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) +
              C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a))) + sbar ^ inv_b) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_left (hpow_bar.trans hbar_expand) (sbar ^ inv_b)) hα₀_pos.le
        _ = (α₀ * C9 * Ask_bar k₀ ^ (((n : ℝ) + a) / ((n : ℝ) * a)) + α₀ * sbar ^ inv_b) +
              α₀ * C9 * Ask_bar k₀ ^ ((1 : ℝ) / (n : ℝ)) * (-ψ_bar k₀ x) := by ring
        _ ≤ (C10 + α₀ * sbar ^ inv_b) + (-β * ψ_bar k₀ x) := by linarith
    have hexp_le : α * (-φ x) ^ q ≤
        α + (C10 + α₀ * sbar ^ inv_b) + (-β * ψ_bar k₀ x) := by
      have hα_mul : α * ((2 : ℝ) ^ inv_b * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b)) =
          α₀ * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b) := by
        dsimp only [α, inv_b]
        rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two _).ne']
      calc α * (-φ x) ^ q ≤ α * (1 + (-φ x) ^ inv_b) :=
            mul_le_mul_of_nonneg_left hq_bd hα_pos.le
        _ ≤ α + α * ((2 : ℝ) ^ inv_b * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b)) := by
            linarith [mul_le_mul_of_nonneg_left htri_pow hα_pos.le]
        _ = α + α₀ * ((-φ x - sbar) ^ inv_b + sbar ^ inv_b) := by rw [hα_mul]
        _ ≤ α + (C10 + α₀ * sbar ^ inv_b) + (-β * ψ_bar k₀ x) := by linarith
    calc Real.exp (α * (-φ x) ^ q)
        ≤ Real.exp (α + (C10 + α₀ * sbar ^ inv_b) + (-β * ψ_bar k₀ x)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp α * Real.exp (C10 + α₀ * sbar ^ inv_b) * Real.exp (-β * ψ_bar k₀ x) := by
          rw [Real.exp_add, Real.exp_add]
  have hpt_compl : ∀ x ∈ Ωsbarᶜ,
      Real.exp (α * (-φ x) ^ q) ≤ Real.exp α * Real.exp (α * sbar ^ inv_b) := by
    intro x hx
    have hx_le : -φ x ≤ sbar := by
      have : ¬ 0 < -φ x - sbar := hx; linarith
    have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
    have hq_bd : (-φ x) ^ q ≤ 1 + (-φ x) ^ inv_b := by
      rcases le_total (-φ x) 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one hx_nn hle1 hq.le, Real.rpow_nonneg hx_nn inv_b]
      · linarith [Real.rpow_le_rpow_of_exponent_le hgt1 hq_le_inv_b]
    have hinv_le : (-φ x) ^ inv_b ≤ sbar ^ inv_b :=
      Real.rpow_le_rpow hx_nn hx_le hinv_b_pos.le
    calc Real.exp (α * (-φ x) ^ q)
        ≤ Real.exp (α + α * sbar ^ inv_b) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hq_bd hα_pos.le,
            mul_le_mul_of_nonneg_left hinv_le hα_pos.le])
      _ = Real.exp α * Real.exp (α * sbar ^ inv_b) := Real.exp_add _ _
  let f_lhs : X → ℝ := fun x ↦ Real.exp (α * (-φ x) ^ q)
  have hf_cont : Continuous f_lhs :=
    Real.continuous_exp.comp (continuous_const.mul
      ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hq.le))
  have hsplit : ∫ x : X, f_lhs x ∂hωX.kahlerVolMeasure =
      (∫ x in Ωsbar, f_lhs x ∂hωX.kahlerVolMeasure) +
        ∫ x in Ωsbarᶜ, f_lhs x ∂hωX.kahlerVolMeasure := by
    rw [← setIntegral_univ, ← Set.union_compl_self Ωsbar,
      setIntegral_union disjoint_compl_right hΩsbar_open.measurableSet.compl
        (continuous_integrable hf_cont).integrableOn
        (continuous_integrable hf_cont).integrableOn]
  let C_fac : ℝ := Real.exp α * Real.exp (C10 + α₀ * sbar ^ inv_b)
  have hCfac_pos : 0 < C_fac := by positivity
  have hint1 : ∫ x in Ωsbar, f_lhs x ∂hωX.kahlerVolMeasure ≤ C_fac * CX := by
    have hexp_ψ_cont : Continuous (fun x : X ↦ Real.exp (-β * ψ_bar k₀ x)) :=
      Real.continuous_exp.comp (continuous_const.mul (ψ_bar k₀).contMDiff.continuous)
    calc ∫ x in Ωsbar, f_lhs x ∂hωX.kahlerVolMeasure
        ≤ ∫ x in Ωsbar, C_fac * Real.exp (-β * ψ_bar k₀ x) ∂hωX.kahlerVolMeasure :=
          setIntegral_mono_on (continuous_integrable hf_cont).integrableOn
            ((continuous_integrable hexp_ψ_cont).integrableOn.const_mul _)
            hΩsbar_open.measurableSet hpt_Ωsbar
      _ = C_fac * ∫ x in Ωsbar, Real.exp (-β * ψ_bar k₀ x) ∂hωX.kahlerVolMeasure :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ C_fac * ∫ x : X, Real.exp (-β * ψ_bar k₀ x) ∂hωX.kahlerVolMeasure :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (continuous_integrable hexp_ψ_cont)
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) hCfac_pos.le
      _ ≤ C_fac * CX :=
          mul_le_mul_of_nonneg_left (hTian hω hω_le (hψbar_mem k₀) (hψbar_sup k₀)) hCfac_pos.le
  have hint2 : ∫ x in Ωsbarᶜ, f_lhs x ∂hωX.kahlerVolMeasure ≤
      VX * (Real.exp α * Real.exp (α * sbar ^ inv_b)) := by
    calc ∫ x in Ωsbarᶜ, f_lhs x ∂hωX.kahlerVolMeasure
        ≤ ∫ _x in Ωsbarᶜ, Real.exp α * Real.exp (α * sbar ^ inv_b) ∂hωX.kahlerVolMeasure :=
          setIntegral_mono_on (continuous_integrable hf_cont).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _))
            hΩsbar_open.measurableSet.compl hpt_compl
      _ = (hωX.kahlerVolMeasure Ωsbarᶜ).toReal * (Real.exp α * Real.exp (α * sbar ^ inv_b)) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ VX * (Real.exp α * Real.exp (α * sbar ^ inv_b)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  rw [hsplit]
  have hCT_eq : CT = C_fac * CX + VX * (Real.exp α * Real.exp (α * sbar ^ inv_b)) := by
    dsimp only [CT, C_fac, inv_b]; ring
  linarith

/-- **Theorem 1 (subcritical and critical case $0 < p \le n$)**: proves both
the Trudinger-like inequality `\label{eqn:inequality}` and the energy-like inequality
`\label{eqn:inequality 2}` when $0 < p \le n$. -/
private theorem theorem1_of_le_dim
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p q Mvol K : ℝ} (hp : 0 < p) (hp_le : p ≤ (n : ℝ)) (hq : 0 < q)
    (hq_eq : p < (n : ℝ) → q = (n : ℝ) / ((n : ℝ) - p))
    (hMvol : 0 < Mvol) (hK : 0 < K) :
    ∃ α CT Ce : ℝ, 0 < α ∧ 0 < CT ∧ 0 < Ce ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ},
        IsAdmissibleConeOperator n Γ f γ →
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
            Continuous F →
            cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
            ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
              (hωX.kahlerVolMeasure Set.univ).toReal →
            ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K →
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
            sSup (Set.range φ) = 0 →
            (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
            (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                cω * Real.exp (F x)) →
            (∫ x : X, Real.exp (α * (-φ x) ^ q) ∂hωX.kahlerVolMeasure ≤ CT) ∧
            (∫ x : X, (-φ x) ^ (p * q) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ Ce) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  obtain ⟨C0, hC0, hL1⟩ := lemma1_integral_abs_le hωX hn hn0 hκ
  obtain ⟨C1, hC1, hL2⟩ := lemma2_sublevel_decay hωX (n := n) hp hK hC0 hVX_pos
  obtain ⟨β, CX, hβ, hCX, hTian⟩ := exists_uniform_tian_alpha_of_le_smul hωX hn hκ
  obtain ⟨Cp, hCp, hHY⟩ := holderYoung_rpow_exp_scaled hp
  let a : ℝ := p * q
  have ha_pos : 0 < a := mul_pos hp hq
  have hna_pos : 0 < (n : ℝ) + a := by linarith
  let b : ℝ := (n : ℝ) / ((n : ℝ) + a)
  have hb_pos : 0 < b := div_pos hn_pos hna_pos
  have hb_lt1 : b < 1 := (div_lt_one hna_pos).mpr (by linarith)
  let Cε : ℝ := (γ ^ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * b)) ^ (-b)
  let CΛ : ℝ := (Cε * b) ^ ((1 : ℝ) / (1 - b))
  have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hγ _) (mul_pos hn_pos hb_pos)) (-b)
  have hCΛ_pos : 0 < CΛ := Real.rpow_pos_of_pos (mul_pos hCε_pos hb_pos) _
  let θ : ℝ := ((n : ℝ) * a) / (p * ((n : ℝ) + a))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le1 : θ ≤ 1 := by
    rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · have hq_val := hq_eq hp_lt
      have hnp_ne : (n : ℝ) - p ≠ 0 := by linarith
      have hθ1 : θ = 1 := by
        dsimp only [θ, a]
        rw [hq_val]
        field_simp [hp.ne', hnp_ne]
        ring
      exact hθ1.le
    · have hθ_eq : θ = a / ((n : ℝ) + a) := by
        dsimp only [θ, a]
        rw [hp_eq]
        field_simp [hn_pos.ne']
      rw [hθ_eq]
      exact (div_le_one hna_pos).mpr (by linarith)
  have hθ_prod : (p / a + p / (n : ℝ)) * θ = 1 := by
    dsimp only [θ]
    field_simp [ha_pos.ne', hn_pos.ne', hp.ne', hna_pos.ne']
  have hq_le_inv_b : q ≤ ((n : ℝ) + a) / (n : ℝ) := by
    rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · have hq_val := hq_eq hp_lt
      have hnp_ne : (n : ℝ) - p ≠ 0 := by linarith
      have heq : ((n : ℝ) + a) / (n : ℝ) = q := by
        dsimp only [a]; rw [hq_val]; field_simp [hn_pos.ne', hnp_ne]; ring
      exact heq.ge
    · dsimp only [a]
      rw [hp_eq, add_div, div_self hn_pos.ne', mul_comm (n : ℝ) q,
        mul_div_cancel_right₀ q hn_pos.ne']
      linarith
  let exp_step3 : ℝ := p * ((n : ℝ) + a) / (n : ℝ)
  have hexp3_pos : 0 < exp_step3 := by positivity
  let C2 : ℝ := Cε ^ exp_step3 * (2 : ℝ) ^ p * max 1 (CΛ ^ p)
  have hC2_pos : 0 < C2 := by positivity
  let C3 : ℝ := C2 * ((β / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * CX))
  have hC3_pos : 0 < C3 := by positivity
  let C4 : ℝ := C3 ^ θ
  let C5 : ℝ := C2 ^ θ
  have hC4_pos : 0 < C4 := Real.rpow_pos_of_pos hC3_pos θ
  have hC5_pos : 0 < C5 := Real.rpow_pos_of_pos hC2_pos θ
  let sbar : ℝ := max 2 (Real.exp ((2 * C1 * C5 * Mvol) ^ ((1 : ℝ) / p)))
  have hsbar_ge2 : 2 ≤ sbar := le_max_left _ _
  have hsbar_gt1 : 1 < sbar := lt_of_lt_of_le one_lt_two hsbar_ge2
  have hsbar_pos : 0 < sbar := zero_lt_one.trans hsbar_gt1
  let V_rem : ℝ := max 1 (VX ^ (1 - θ))
  have hVrem_pos : 0 < V_rem := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C6_base : ℝ := (2 * C4 * V_rem) ^ (((n : ℝ) + a) / (n : ℝ))
  have hC6b_pos : 0 < C6_base := Real.rpow_pos_of_pos (by positivity) _
  let Ce : ℝ := (2 : ℝ) ^ a * (C6_base * Mvol ^ (a / (n : ℝ)) + VX * sbar ^ a) + VX * sbar ^ a
  have hCe_pos : 0 < Ce := by positivity
  let C9 : ℝ := Cε ^ (((n : ℝ) + a) / (n : ℝ)) * (2 : ℝ) * max 1 CΛ
  have hC9_pos : 0 < C9 := by positivity
  let Asbar_bd : ℝ := C6_base * Mvol ^ (((n : ℝ) + a) / (n : ℝ)) + 1
  have hAsbar_bd_pos : 0 < Asbar_bd := by positivity
  let α₀ : ℝ := min 1 (β / (2 * C9 * Asbar_bd ^ ((1 : ℝ) / (n : ℝ))))
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (by positivity)
  let α : ℝ := α₀ / (2 : ℝ) ^ (((n : ℝ) + a) / (n : ℝ))
  have hα_pos : 0 < α := by positivity
  let C10 : ℝ := C9 * α₀ * Asbar_bd ^ (((n : ℝ) + a) / ((n : ℝ) * a))
  let CT : ℝ := Real.exp α *
    (VX * Real.exp (α * sbar ^ (((n : ℝ) + a) / (n : ℝ))) +
      Real.exp (C10 + α₀ * sbar ^ (((n : ℝ) + a) / (n : ℝ))) * CX)
  have hCT_pos : 0 < CT := by positivity
  refine ⟨α, CT, Ce, hα_pos, hCT_pos, hCe_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le cω F φ hF hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let volRatio : ℝ := cω ^ n / Vω
  have hvolRatio_pos : 0 < volRatio := by positivity
  have hvolRatio_le : volRatio ≤ Mvol := hMvol_le
  have hφ_np : ∀ x : X, φ x ≤ 0 := by
    intro x
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
    rw [← hφ_sup]
    exact le_csSup hbdd ⟨x, rfl⟩
  have hL1_φ : ∫ x : X, |φ x| ∂hωX.kahlerVolMeasure ≤ C0 :=
    hL1 hω hω_le hφ_c2 hφ_sup fun x ↦ hOp.subset_gardingOne (hlam x)
  let φ_sub : ℝ → ℝ := fun s ↦
    ∫ x in {z : X | 0 < -φ z - s}, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
  have hφ_sub_nn : ∀ s : ℝ, 0 ≤ φ_sub s := fun s ↦
    setIntegral_nonneg (isOpen_lt continuous_const
      (hφ_c2.continuous.neg.sub continuous_const)).measurableSet fun _ _ ↦ (Real.exp_pos _).le
  have hφ_sub_le_VX : ∀ s : ℝ, φ_sub s ≤ VX := fun s ↦ by
    calc φ_sub s ≤ ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
          setIntegral_le_integral
            (continuous_integrable (Real.continuous_exp.comp (continuous_const.mul hF)))
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = VX := hF_norm
  have hL2_φ : ∀ {s : ℝ}, 1 < s → φ_sub s ≤ C1 / Real.log s ^ p := fun hs ↦
    hL2 hφ_c2.continuous hF hφ_np hL1_φ hF_norm.le hF_ent hs
  let Ωsbar : Set X := {z : X | 0 < -φ z - sbar}
  have hΩsbar_open : IsOpen Ωsbar :=
    isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
  let Isbar : ℝ := ∫ x in Ωsbar, (-φ x - sbar) ^ a * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
  have hIsbar_nn : 0 ≤ Isbar :=
    setIntegral_nonneg hΩsbar_open.measurableSet fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (show 0 ≤ -φ x - sbar from (show 0 < -φ x - sbar from hx).le) _)
        (Real.exp_pos _).le
  let Asbar : ℝ := volRatio * Isbar
  have hAsbar_nn : 0 ≤ Asbar := mul_nonneg hvolRatio_pos.le hIsbar_nn
  obtain ⟨ψ_bar, Ask_bar, hψbar_mem, hψbar_sup, hAskbar_pos, hAskbar_lim, hbar_pt⟩ :=
    exists_aux_mongeAmpere_sublevel_bound hωX hn hn0 hOp hω hF hφ_c2 hlam heqn ha_pos (s := sbar)
  have hψbar_np : ∀ (k : ℕ) (x : X), ψ_bar k x ≤ 0 := fun k x ↦ by
    have hbdd : BddAbove (Set.range (ψ_bar k)) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image (ψ_bar k).contMDiff.continuous).bddAbove
    rw [← hψbar_sup k]; exact le_csSup hbdd ⟨x, rfl⟩
  -- Step 3 at `s = sbar`:
  have hstep3_k : ∀ k : ℕ,
      ∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
        C3 * Ask_bar k ^ (p / (n : ℝ)) + C2 * Ask_bar k ^ (p / a + p / (n : ℝ)) * φ_sub sbar := by
    intro k
    have hpt_k : ∀ x ∈ Ωsbar,
        (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x) ≤
          Ask_bar k ^ (p / (n : ℝ)) * C2 *
            ((-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) +
              Ask_bar k ^ (p / a) * Real.exp ((n : ℝ) * F x)) := by
      intro x hx
      have hx_pos : 0 < -φ x - sbar := hx
      have hb_x := hbar_pt k x
      have hpow_b := Real.rpow_le_rpow hx_pos.le hb_x hexp3_pos.le
      have h1 : (Cε * Ask_bar k ^ ((1 : ℝ) / ((n : ℝ) + a)) *
          (-ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / a)) ^ b) ^ exp_step3 =
          Cε ^ exp_step3 * Ask_bar k ^ (p / (n : ℝ)) *
            (-ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / a)) ^ p := by
        have hbase1 : 0 ≤ Cε * Ask_bar k ^ ((1 : ℝ) / ((n : ℝ) + a)) :=
          mul_nonneg hCε_pos.le (Real.rpow_nonneg (hAskbar_pos k).le _)
        have hψ_nn' : 0 ≤ -ψ_bar k x := by have := hψbar_np k x; linarith
        have hbase2 : 0 ≤ -ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / a) :=
          add_nonneg hψ_nn' (mul_nonneg hCΛ_pos.le (Real.rpow_nonneg (hAskbar_pos k).le _))
        rw [Real.mul_rpow hbase1 (Real.rpow_nonneg hbase2 b),
          Real.mul_rpow hCε_pos.le (Real.rpow_nonneg (hAskbar_pos k).le _),
          ← Real.rpow_mul (hAskbar_pos k).le,
          ← Real.rpow_mul hbase2]
        have heA : (1 : ℝ) / ((n : ℝ) + a) * exp_step3 = p / (n : ℝ) := by
          dsimp only [exp_step3]; field_simp [hn_pos.ne', hna_pos.ne']
        have heb : b * exp_step3 = p := by
          dsimp only [b, exp_step3]; field_simp [hn_pos.ne', hna_pos.ne']
        rw [heA, heb]
      have hsum_p : (-ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / a)) ^ p ≤
          (2 : ℝ) ^ p * max 1 (CΛ ^ p) * ((-ψ_bar k x) ^ p + Ask_bar k ^ (p / a)) := by
        let u₁ : ℝ := -ψ_bar k x
        let u₂ : ℝ := CΛ * Ask_bar k ^ ((1 : ℝ) / a)
        have hu₁ : 0 ≤ u₁ := by have := hψbar_np k x; linarith
        have hu₂ : 0 ≤ u₂ := mul_nonneg hCΛ_pos.le (Real.rpow_nonneg (hAskbar_pos k).le _)
        have hmax_le : u₁ + u₂ ≤ 2 * max u₁ u₂ := by
          linarith [le_max_left u₁ u₂, le_max_right u₁ u₂]
        have hpow1 : (u₁ + u₂) ^ p ≤ (2 : ℝ) ^ p * (max u₁ u₂) ^ p := by
          calc (u₁ + u₂) ^ p ≤ (2 * max u₁ u₂) ^ p :=
                Real.rpow_le_rpow (by linarith) hmax_le hp.le
            _ = (2 : ℝ) ^ p * (max u₁ u₂) ^ p :=
                Real.mul_rpow zero_le_two (le_trans hu₁ (le_max_left _ _))
        have hpow2 : (max u₁ u₂) ^ p ≤ max 1 (CΛ ^ p) * (u₁ ^ p + Ask_bar k ^ (p / a)) := by
          have hmax_ge1 : (1 : ℝ) ≤ max 1 (CΛ ^ p) := le_max_left _ _
          rcases le_total u₁ u₂ with h12 | h12
          · rw [max_eq_right h12]
            dsimp only [u₂]
            rw [Real.mul_rpow hCΛ_pos.le (Real.rpow_nonneg (hAskbar_pos k).le _),
              ← Real.rpow_mul (hAskbar_pos k).le, one_div_mul_eq_div]
            calc CΛ ^ p * Ask_bar k ^ (p / a)
                ≤ max 1 (CΛ ^ p) * Ask_bar k ^ (p / a) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (Real.rpow_nonneg (hAskbar_pos k).le _)
              _ ≤ max 1 (CΛ ^ p) * (u₁ ^ p + Ask_bar k ^ (p / a)) :=
                  mul_le_mul_of_nonneg_left
                    (le_add_of_nonneg_left (Real.rpow_nonneg hu₁ p)) (by linarith)
          · rw [max_eq_left h12]
            calc u₁ ^ p = 1 * u₁ ^ p := (one_mul _).symm
              _ ≤ max 1 (CΛ ^ p) * u₁ ^ p :=
                  mul_le_mul_of_nonneg_right hmax_ge1 (Real.rpow_nonneg hu₁ p)
              _ ≤ max 1 (CΛ ^ p) * (u₁ ^ p + Ask_bar k ^ (p / a)) :=
                  mul_le_mul_of_nonneg_left
                    (le_add_of_nonneg_right (Real.rpow_nonneg (hAskbar_pos k).le _)) (by linarith)
        calc (u₁ + u₂) ^ p ≤ (2 : ℝ) ^ p * (max u₁ u₂) ^ p := hpow1
          _ ≤ (2 : ℝ) ^ p * (max 1 (CΛ ^ p) * (u₁ ^ p + Ask_bar k ^ (p / a))) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = (2 : ℝ) ^ p * max 1 (CΛ ^ p) * (u₁ ^ p + Ask_bar k ^ (p / a)) := by ring
      have hfac_nn : 0 ≤ Cε ^ exp_step3 * Ask_bar k ^ (p / (n : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hCε_pos.le _) (Real.rpow_nonneg (hAskbar_pos k).le _)
      calc (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
          ≤ (Cε ^ exp_step3 * Ask_bar k ^ (p / (n : ℝ)) *
              (-ψ_bar k x + CΛ * Ask_bar k ^ ((1 : ℝ) / a)) ^ p) * Real.exp ((n : ℝ) * F x) :=
            mul_le_mul_of_nonneg_right (h1 ▸ hpow_b) (Real.exp_pos _).le
        _ ≤ (Cε ^ exp_step3 * Ask_bar k ^ (p / (n : ℝ)) *
              ((2 : ℝ) ^ p * max 1 (CΛ ^ p) * ((-ψ_bar k x) ^ p + Ask_bar k ^ (p / a)))) *
              Real.exp ((n : ℝ) * F x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_p hfac_nn)
              (Real.exp_pos _).le
        _ = Ask_bar k ^ (p / (n : ℝ)) * C2 *
              ((-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) +
                Ask_bar k ^ (p / a) * Real.exp ((n : ℝ) * F x)) := by
            dsimp only [C2]; ring
    have hψ_hy_int :
        ∫ x in Ωsbar, (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
          (β / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * CX) := by
      have hpt_hy : ∀ x : X,
          (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) ≤
            (β / 2) ^ (-p) * ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
              (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * Real.exp (-β * ψ_bar k x)) := by
        intro x
        have hhy_x := hHY (η := β) (w := -ψ_bar k x) (v := (n : ℝ) * F x) hβ
          (by linarith [hψbar_np k x])
        have hrew1 : ((β / 2) * (-ψ_bar k x)) ^ p = (β / 2) ^ p * (-ψ_bar k x) ^ p :=
          Real.mul_rpow (by positivity) (by linarith [hψbar_np k x])
        have hrew2 : β * (-ψ_bar k x) = -β * ψ_bar k x := by ring
        have habs_nF : |(n : ℝ) * F x| ^ p = (n : ℝ) ^ p * |F x| ^ p := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
            Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)]
        rw [hrew1, hrew2, habs_nF] at hhy_x
        have hβ2_pos : 0 < (β / 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
        calc (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x)
            = (β / 2) ^ (-p) * (((β / 2) ^ p * (-ψ_bar k x) ^ p) * Real.exp ((n : ℝ) * F x)) := by
                rw [Real.rpow_neg (by positivity), ← mul_assoc, ← mul_assoc,
                  inv_mul_cancel₀ hβ2_pos.ne', one_mul]
          _ ≤ (β / 2) ^ (-p) * ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
                (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * Real.exp (-β * ψ_bar k x)) :=
                mul_le_mul_of_nonneg_left hhy_x (Real.rpow_nonneg (by positivity) _)
      let g1 : X → ℝ := fun x ↦ (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x)
      let g2 : X → ℝ := fun x ↦ (β / 2) ^ (-p) *
        ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
          (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * Real.exp (-β * ψ_bar k x))
      have hg1_cont : Continuous g1 :=
        ((ψ_bar k).contMDiff.continuous.neg.rpow_const fun _ ↦ Or.inr hp.le).mul
          (Real.continuous_exp.comp (continuous_const.mul hF))
      have hg2_cont : Continuous g2 :=
        continuous_const.mul ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul hF)) |>.mul
          (continuous_const.add (continuous_const.mul
            ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr hp.le)))).add
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (ψ_bar k).contMDiff.continuous))))
      have hint1 : ∫ x in Ωsbar, g1 x ∂hωX.kahlerVolMeasure ≤ ∫ x : X, g2 x ∂hωX.kahlerVolMeasure :=
        (setIntegral_mono (continuous_integrable hg1_cont).integrableOn
          (continuous_integrable hg2_cont).integrableOn hpt_hy).trans
          (setIntegral_le_integral (continuous_integrable hg2_cont)
            (Eventually.of_forall fun x ↦
              (mul_nonneg (Real.rpow_nonneg (by have := hψbar_np k x; linarith) p)
                (Real.exp_pos _).le).trans (hpt_hy x)))
      have hint2 : ∫ x : X, g2 x ∂hωX.kahlerVolMeasure ≤
          (β / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * CX) := by
        have ha_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
          Real.continuous_exp.comp (continuous_const.mul hF)
        have hb_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ p) :=
          ha_cont.mul ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr hp.le)
        have hc_cont : Continuous (fun x : X ↦ Real.exp (-β * ψ_bar k x)) :=
          Real.continuous_exp.comp (continuous_const.mul (ψ_bar k).contMDiff.continuous)
        have hg2_eq : g2 = fun x : X ↦
            ((β / 2) ^ (-p) * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x) +
              ((β / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
                (Real.exp ((n : ℝ) * F x) * |F x| ^ p) +
              ((β / 2) ^ (-p) * Cp) * Real.exp (-β * ψ_bar k x) := by
          funext x; dsimp only [g2]; ring
        rw [hg2_eq]
        dsimp only
        rw [integral_add
          (f := fun x : X ↦ ((β / 2) ^ (-p) * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x) +
            ((β / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
              (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
          (g := fun x : X ↦ ((β / 2) ^ (-p) * Cp) * Real.exp (-β * ψ_bar k x))
          (((continuous_integrable ha_cont).const_mul _).add
            ((continuous_integrable hb_cont).const_mul _))
          ((continuous_integrable hc_cont).const_mul _),
          integral_add
            (f := fun x : X ↦ ((β / 2) ^ (-p) * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x))
            (g := fun x : X ↦ ((β / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
              (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
            ((continuous_integrable ha_cont).const_mul _)
            ((continuous_integrable hb_cont).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hTian_k := hTian hω hω_le (hψbar_mem k) (hψbar_sup k)
        have hmul : (β / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * CX) =
            ((β / 2) ^ (-p) * (2 : ℝ) ^ p) * VX +
              ((β / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) * K +
              ((β / 2) ^ (-p) * Cp) * CX := by ring
        rw [hmul]
        refine add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hF_norm.le (by positivity))
          (mul_le_mul_of_nonneg_left hF_ent (by positivity)))
          (mul_le_mul_of_nonneg_left hTian_k (by positivity))
      exact hint1.trans hint2
    let lhs_f : X → ℝ := fun x ↦ (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
    let rhs_f : X → ℝ := fun x ↦ Ask_bar k ^ (p / (n : ℝ)) * C2 *
      ((-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) + Ask_bar k ^ (p / a) * Real.exp ((n : ℝ) * F x))
    have hlhs_cont : Continuous lhs_f :=
      ((hφ_c2.continuous.neg.sub continuous_const).rpow_const fun _ ↦ Or.inr hexp3_pos.le).mul
        (Real.continuous_exp.comp (continuous_const.mul hF))
    have hrhs_cont : Continuous rhs_f :=
      continuous_const.mul ((((ψ_bar k).contMDiff.continuous.neg.rpow_const
        fun _ ↦ Or.inr hp.le).mul
        (Real.continuous_exp.comp (continuous_const.mul hF))).add
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul hF))))
    have h1_int : Continuous (fun x : X ↦ (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x)) :=
      ((ψ_bar k).contMDiff.continuous.neg.rpow_const fun _ ↦ Or.inr hp.le).mul
        (Real.continuous_exp.comp (continuous_const.mul hF))
    have h2_int : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    calc ∫ x in Ωsbar, lhs_f x ∂hωX.kahlerVolMeasure
        ≤ ∫ x in Ωsbar, rhs_f x ∂hωX.kahlerVolMeasure :=
          setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
            (continuous_integrable hrhs_cont).integrableOn
            hΩsbar_open.measurableSet hpt_k
      _ = Ask_bar k ^ (p / (n : ℝ)) * C2 *
            ((∫ x in Ωsbar, (-ψ_bar k x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure) +
              Ask_bar k ^ (p / a) * φ_sub sbar) := by
          dsimp only [rhs_f, φ_sub]
          rw [MeasureTheory.integral_const_mul,
            integral_add (continuous_integrable h1_int).integrableOn
              ((continuous_integrable h2_int).integrableOn.const_mul _),
            MeasureTheory.integral_const_mul]
      _ ≤ Ask_bar k ^ (p / (n : ℝ)) * C2 *
            ((β / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * CX) +
              Ask_bar k ^ (p / a) * φ_sub sbar) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hψ_hy_int _)
            (mul_nonneg (Real.rpow_nonneg (hAskbar_pos k).le _) hC2_pos.le)
      _ = C3 * Ask_bar k ^ (p / (n : ℝ)) + C2 * Ask_bar k ^ (p / a + p / (n : ℝ)) * φ_sub sbar := by
          rw [Real.rpow_add (hAskbar_pos k)]
          dsimp only [C3]
          ring
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      C3 * Ask_bar k ^ (p / (n : ℝ)) + C2 * Ask_bar k ^ (p / a + p / (n : ℝ)) * φ_sub sbar)
      atTop (𝓝 (C3 * Asbar ^ (p / (n : ℝ)) + C2 * Asbar ^ (p / a + p / (n : ℝ)) * φ_sub sbar)) :=
    (tendsto_const_nhds.mul (hAskbar_lim.rpow_const (Or.inr (by positivity)))).add
      ((tendsto_const_nhds.mul (hAskbar_lim.rpow_const (Or.inr (by positivity)))).mul
        tendsto_const_nhds)
  have hstep3_lim :
      ∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
        C3 * Asbar ^ (p / (n : ℝ)) + C2 * Asbar ^ (p / a + p / (n : ℝ)) * φ_sub sbar :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hstep3_k)
  -- Hölder's inequality relating `Isbar` to the `exp_step3` integral.
  have hholder : Isbar ≤
      (∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
        ∂hωX.kahlerVolMeasure) ^ θ *
        φ_sub sbar ^ (1 - θ) := by
    rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · have hq_val := hq_eq hp_lt
      have hnp_ne : (n : ℝ) - p ≠ 0 := by linarith
      have hθ1 : θ = 1 := by
        dsimp only [θ, a]; rw [hq_val]; field_simp [hp.ne', hnp_ne]; ring
      have hexp_eq : exp_step3 = a := by
        dsimp only [exp_step3, a]; rw [hq_val]; field_simp [hn_pos.ne', hnp_ne]; ring
      dsimp only [Isbar]
      rw [hθ1, hexp_eq, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
    · have hθ_eq : θ = a / ((n : ℝ) + a) := by
        dsimp only [θ, a]; rw [hp_eq]; field_simp [hn_pos.ne']
      have hexp_eq : exp_step3 = (n : ℝ) + a := by
        dsimp only [exp_step3, a]; rw [hp_eq]; field_simp [hn_pos.ne']
      let r : ℝ := ((n : ℝ) + a) / a
      have hr_gt1 : 1 < r := (one_lt_div ha_pos).mpr (by linarith)
      let μF : Measure X :=
        (hωX.kahlerVolMeasure.withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))).restrict Ωsbar
      have hF_meas : Measurable (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        (Real.continuous_exp.comp (continuous_const.mul hF)).measurable
      have hF_nn : ∀ x : X, 0 ≤ Real.exp ((n : ℝ) * F x) := fun _ ↦ (Real.exp_pos _).le
      have : IsFiniteMeasure μF := by
        refine ⟨?_⟩
        calc μF Set.univ
            ≤ (hωX.kahlerVolMeasure.withDensity
                (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))) Set.univ :=
              Measure.restrict_le_self _
          _ < ⊤ := by
              rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
              have hexpF_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
                Real.continuous_exp.comp (continuous_const.mul hF)
              have hfin := (continuous_integrable (μ := hωX.kahlerVolMeasure) hexpF_cont).2
              simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hF_nn _)] using hfin
      let u_fn : X → ℝ := fun x ↦ (max (-φ x - sbar) 0) ^ a
      have hu_cont : Continuous u_fn :=
        ((hφ_c2.continuous.neg.sub continuous_const).max continuous_const).rpow_const
          fun _ ↦ Or.inr ha_pos.le
      have hur_cont : Continuous (fun x ↦ u_fn x ^ r) :=
        hu_cont.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hr_gt1).le
      have hhol := holder_rpow_one
        (fun x ↦ Real.rpow_nonneg (le_max_right _ _) a) (continuous_integrable (μ := μF) hu_cont)
        hr_gt1 (continuous_integrable (μ := μF) hur_cont)
      have hrew_lhs : ∫ x, u_fn x ∂μF = Isbar := by
        simp only [μF, Isbar]
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) u_fn hΩsbar_open.measurableSet]
        refine setIntegral_congr_fun hΩsbar_open.measurableSet fun x hx ↦ ?_
        have hx_pos : 0 < -φ x - sbar := hx
        simp only [u_fn, max_eq_left hx_pos.le, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul]
        rw [mul_comm]
      have hrew_u : (∫ x, u_fn x ^ r ∂μF) ^ (1 / r) =
          (∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure) ^ θ := by
        have h1r : 1 / r = θ := by
          rw [hθ_eq]; dsimp only [r]; field_simp [ha_pos.ne', hna_pos.ne']
        rw [h1r]
        congr 1
        dsimp only [μF]
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ u_fn x ^ r)
          hΩsbar_open.measurableSet]
        refine setIntegral_congr_fun hΩsbar_open.measurableSet fun x hx ↦ ?_
        have hx_pos : 0 < -φ x - sbar := hx
        have hu_eq : u_fn x ^ r = (-φ x - sbar) ^ exp_step3 := by
          dsimp only [u_fn]
          rw [max_eq_left hx_pos.le, ← Real.rpow_mul hx_pos.le, hexp_eq]
          congr 1
          dsimp only [r]; field_simp [ha_pos.ne']
        rw [hu_eq, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul, mul_comm]
      have hrew_v : (μF Set.univ).toReal ^ (1 - 1 / r) = φ_sub sbar ^ (1 - θ) := by
        have h1r' : 1 - 1 / r = 1 - θ := by
          rw [hθ_eq]; dsimp only [r]; field_simp [hn_pos.ne', hna_pos.ne']
        rw [h1r']
        congr 1
        simp only [μF, Measure.restrict_apply_univ]
        rw [withDensity_apply _ hΩsbar_open.measurableSet,
          ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
            hF_meas.aestronglyMeasurable]
      rw [hrew_lhs, hrew_u, hrew_v] at hhol
      exact hhol
  have hsubadd :
      (C3 * Asbar ^ (p / (n : ℝ)) +
          C2 * Asbar ^ (p / a + p / (n : ℝ)) * φ_sub sbar) ^ θ ≤
        C4 * Asbar ^ (a / ((n : ℝ) + a)) + C5 * Asbar * φ_sub sbar ^ θ := by
    let X₁ : ℝ := C3 * Asbar ^ (p / (n : ℝ))
    let X₂ : ℝ := C2 * Asbar ^ (p / a + p / (n : ℝ)) * φ_sub sbar
    have hX₁ : 0 ≤ X₁ := by positivity
    have hX₂ : 0 ≤ X₂ := mul_nonneg (by positivity) (hφ_sub_nn sbar)
    have hadd_rpow : (X₁ + X₂) ^ θ ≤ X₁ ^ θ + X₂ ^ θ :=
      Real.rpow_add_le_add_rpow hX₁ hX₂ hθ_pos.le hθ_le1
    have hX₁_pow : X₁ ^ θ = C4 * Asbar ^ (a / ((n : ℝ) + a)) := by
      dsimp only [X₁, C4]
      rw [Real.mul_rpow hC3_pos.le (by positivity), ← Real.rpow_mul hAsbar_nn]
      congr 2
      dsimp only [θ]; field_simp [hn_pos.ne', hp.ne', hna_pos.ne']
    have hX₂_pow : X₂ ^ θ = C5 * Asbar * φ_sub sbar ^ θ := by
      dsimp only [X₂, C5]
      rw [Real.mul_rpow (by positivity) (hφ_sub_nn sbar),
        Real.mul_rpow hC2_pos.le (by positivity), ← Real.rpow_mul hAsbar_nn, hθ_prod,
        Real.rpow_one]
    rw [← hX₁_pow, ← hX₂_pow]
    exact hadd_rpow
  have hφ_1θ : φ_sub sbar ^ (1 - θ) ≤ V_rem :=
    (Real.rpow_le_rpow (hφ_sub_nn sbar) (hφ_sub_le_VX sbar) (by linarith)).trans (le_max_right _ _)
  have hφ_comb : φ_sub sbar ^ θ * φ_sub sbar ^ (1 - θ) = φ_sub sbar := by
    rcases eq_or_lt_of_le (hφ_sub_nn sbar) with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ_pos.ne', zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  -- By definition of `sbar`, `C5 * volRatio * φ_sub sbar ≤ 1 / 2`.
  have hsmall_φ : C5 * volRatio * φ_sub sbar ≤ (2 : ℝ)⁻¹ := by
    have hlog_ge : (2 * C1 * C5 * Mvol) ^ ((1 : ℝ) / p) ≤ Real.log sbar := by
      have hexp_le : Real.exp ((2 * C1 * C5 * Mvol) ^ ((1 : ℝ) / p)) ≤ sbar := le_max_right _ _
      exact (Real.log_le_log (Real.exp_pos _) hexp_le).trans_eq' (Real.log_exp _)
    have hlogp_ge : 2 * C1 * C5 * Mvol ≤ Real.log sbar ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_ge hp.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
      exact h1
    have hlogp_pos : 0 < Real.log sbar ^ p := Real.rpow_pos_of_pos (Real.log_pos hsbar_gt1) p
    have hφ_le_half : φ_sub sbar ≤ (2 * C5 * Mvol)⁻¹ := by
      calc φ_sub sbar ≤ C1 / Real.log sbar ^ p := hL2_φ hsbar_gt1
        _ ≤ C1 / (2 * C1 * C5 * Mvol) :=
            div_le_div_of_nonneg_left hC1.le (by positivity) hlogp_ge
        _ = (2 * C5 * Mvol)⁻¹ := by
            have h1 : 2 * C1 * C5 * Mvol = C1 * (2 * C5 * Mvol) := by ring
            rw [h1, div_mul_eq_div_div, div_self hC1.ne', one_div]
    calc C5 * volRatio * φ_sub sbar
        ≤ C5 * Mvol * (2 * C5 * Mvol)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvolRatio_le hC5_pos.le)
            hφ_le_half (hφ_sub_nn sbar) (mul_nonneg hC5_pos.le hMvol.le)
      _ = (2 : ℝ)⁻¹ := by
          have h1 : 2 * C5 * Mvol = 2 * (C5 * Mvol) := by ring
          rw [h1, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  -- Deduce `Isbar ≤ C6_base * Mvol^(a/n)` and `Asbar ≤ C6_base * Mvol^((n+a)/n)`.
  have hAs_ineq : Asbar ≤
      C4 * volRatio * V_rem * Asbar ^ (a / ((n : ℝ) + a)) + (2 : ℝ)⁻¹ * Asbar := by
    have hstep3_nn :
        0 ≤ ∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
          ∂hωX.kahlerVolMeasure :=
      setIntegral_nonneg hΩsbar_open.measurableSet fun x hx ↦
        mul_nonneg
          (Real.rpow_nonneg (show 0 ≤ -φ x - sbar from (show 0 < -φ x - sbar from hx).le) _)
          (Real.exp_pos _).le
    have hpow_step := Real.rpow_le_rpow hstep3_nn hstep3_lim hθ_pos.le
    calc Asbar = volRatio * Isbar := rfl
      _ ≤ volRatio * ((∫ x in Ωsbar, (-φ x - sbar) ^ exp_step3 * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure) ^ θ * φ_sub sbar ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hholder hvolRatio_pos.le
      _ ≤ volRatio * ((C4 * Asbar ^ (a / ((n : ℝ) + a)) + C5 * Asbar * φ_sub sbar ^ θ) *
            φ_sub sbar ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow_step.trans hsubadd)
            (Real.rpow_nonneg (hφ_sub_nn sbar) _)) hvolRatio_pos.le
      _ = C4 * volRatio * Asbar ^ (a / ((n : ℝ) + a)) * φ_sub sbar ^ (1 - θ) +
            (C5 * volRatio * (φ_sub sbar ^ θ * φ_sub sbar ^ (1 - θ))) * Asbar := by ring
      _ ≤ C4 * volRatio * Asbar ^ (a / ((n : ℝ) + a)) * V_rem +
            (C5 * volRatio * φ_sub sbar) * Asbar := by
          rw [hφ_comb]
          have h1 : C4 * volRatio * Asbar ^ (a / ((n : ℝ) + a)) * φ_sub sbar ^ (1 - θ) ≤
              C4 * volRatio * Asbar ^ (a / ((n : ℝ) + a)) * V_rem :=
            mul_le_mul_of_nonneg_left hφ_1θ
              (mul_nonneg (mul_nonneg hC4_pos.le hvolRatio_pos.le) (Real.rpow_nonneg hAsbar_nn _))
          linarith
      _ ≤ C4 * volRatio * V_rem * Asbar ^ (a / ((n : ℝ) + a)) + (2 : ℝ)⁻¹ * Asbar := by
          have h2 : (C5 * volRatio * φ_sub sbar) * Asbar ≤ (2 : ℝ)⁻¹ * Asbar :=
            mul_le_mul_of_nonneg_right hsmall_φ hAsbar_nn
          linarith
  have hIsbar_le : Isbar ≤ C6_base * Mvol ^ (a / (n : ℝ)) := by
    rcases eq_or_lt_of_le hIsbar_nn with hI0 | hI_pos
    · rw [← hI0]; exact mul_nonneg hC6b_pos.le (Real.rpow_nonneg hMvol.le _)
    · have hAs_pos : 0 < Asbar := mul_pos hvolRatio_pos hI_pos
      have hhalf : Asbar ≤ (2 * C4 * V_rem * volRatio) * Asbar ^ (a / ((n : ℝ) + a)) := by
        linarith
      have hsplit_As : Asbar = Asbar ^ b * Asbar ^ (a / ((n : ℝ) + a)) := by
        rw [← Real.rpow_add hAs_pos]
        have he : b + a / ((n : ℝ) + a) = 1 := by
          dsimp only [b]; field_simp [hna_pos.ne']
        rw [he, Real.rpow_one]
      have hhalf' : Asbar ^ b * Asbar ^ (a / ((n : ℝ) + a)) ≤
          (2 * C4 * V_rem * volRatio) * Asbar ^ (a / ((n : ℝ) + a)) :=
        hsplit_As ▸ hhalf
      have hb_le : Asbar ^ b ≤ 2 * C4 * V_rem * volRatio :=
        le_of_mul_le_mul_right hhalf' (Real.rpow_pos_of_pos hAs_pos _)
      have hpow_b := Real.rpow_le_rpow (Real.rpow_nonneg hAs_pos.le b) hb_le
        (by positivity : 0 ≤ ((n : ℝ) + a) / (n : ℝ))
      rw [← Real.rpow_mul hAs_pos.le,
        show b * (((n : ℝ) + a) / (n : ℝ)) = 1 by
          dsimp only [b]; field_simp [hn_pos.ne', hna_pos.ne'],
        Real.rpow_one,
        Real.mul_rpow (mul_nonneg (mul_nonneg zero_le_two hC4_pos.le) hVrem_pos.le)
          hvolRatio_pos.le] at hpow_b
      have hsplit_vol :
          volRatio ^ (((n : ℝ) + a) / (n : ℝ)) = volRatio * volRatio ^ (a / (n : ℝ)) := by
        rw [show ((n : ℝ) + a) / (n : ℝ) = 1 + a / (n : ℝ) by field_simp [hn_pos.ne'],
          Real.rpow_add hvolRatio_pos, Real.rpow_one]
      rw [hsplit_vol] at hpow_b
      have hI_le_vol : Isbar ≤ C6_base * volRatio ^ (a / (n : ℝ)) := by
        have h1 : volRatio * Isbar ≤ volRatio * (C6_base * volRatio ^ (a / (n : ℝ))) := by
          calc volRatio * Isbar = Asbar := rfl
            _ ≤ C6_base * (volRatio * volRatio ^ (a / (n : ℝ))) := hpow_b
            _ = volRatio * (C6_base * volRatio ^ (a / (n : ℝ))) := by ring
        exact le_of_mul_le_mul_left h1 hvolRatio_pos
      exact hI_le_vol.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hvolRatio_pos.le hvolRatio_le (by positivity)) hC6b_pos.le)
  have hAsbar_le : Asbar ≤ C6_base * Mvol ^ (((n : ℝ) + a) / (n : ℝ)) := by
    calc Asbar = volRatio * Isbar := rfl
      _ ≤ Mvol * (C6_base * Mvol ^ (a / (n : ℝ))) :=
          mul_le_mul hvolRatio_le hIsbar_le hIsbar_nn hMvol.le
      _ = C6_base * (Mvol ^ (1 : ℝ) * Mvol ^ (a / (n : ℝ))) := by rw [Real.rpow_one]; ring
      _ = C6_base * Mvol ^ (((n : ℝ) + a) / (n : ℝ)) := by
          rw [← Real.rpow_add hMvol]
          congr 2; field_simp [hn_pos.ne']
  refine ⟨?_, ?_⟩
  · -- Step 4: Trudinger-like inequality `\label{eqn:inequality}`.
    exact theorem1_step4_trudinger hωX hn0 hp hq hCε_pos hCΛ_pos hsbar_pos
      hAsbar_bd_pos hβ hTian hω hω_le hφ_c2 hφ_np hψbar_mem hψbar_sup hAskbar_pos
      hAskbar_lim hbar_pt hψbar_np hq_le_inv_b (by dsimp only [Asbar_bd]; linarith)
  · -- Step 3 conclusion: energy-like inequality `\label{eqn:inequality 2}`.
    let g_en : X → ℝ := fun x ↦ (-φ x) ^ a * Real.exp ((n : ℝ) * F x)
    have hg_cont : Continuous g_en :=
      ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr ha_pos.le).mul
        (Real.continuous_exp.comp (continuous_const.mul hF))
    have hsplit : ∫ x : X, g_en x ∂hωX.kahlerVolMeasure =
        (∫ x in Ωsbar, g_en x ∂hωX.kahlerVolMeasure) +
          ∫ x in Ωsbarᶜ, g_en x ∂hωX.kahlerVolMeasure := by
      rw [← setIntegral_univ, ← Set.union_compl_self Ωsbar,
        setIntegral_union disjoint_compl_right hΩsbar_open.measurableSet.compl
          (continuous_integrable hg_cont).integrableOn
          (continuous_integrable hg_cont).integrableOn]
    have hpt_Ωsbar : ∀ x ∈ Ωsbar,
        g_en x ≤ (2 : ℝ) ^ a * ((-φ x - sbar) ^ a * Real.exp ((n : ℝ) * F x)) +
          ((2 : ℝ) ^ a * sbar ^ a) * Real.exp ((n : ℝ) * F x) := by
      intro x hx
      have hx_pos : 0 < -φ x - sbar := hx
      let u₁ : ℝ := -φ x - sbar
      let u₂ : ℝ := sbar
      have hsum : -φ x = u₁ + u₂ := by dsimp only [u₁, u₂]; ring
      have hmax : u₁ + u₂ ≤ 2 * max u₁ u₂ := by
        linarith [le_max_left u₁ u₂, le_max_right u₁ u₂]
      have hpow : (-φ x) ^ a ≤ (2 : ℝ) ^ a * (u₁ ^ a + u₂ ^ a) := by
        rw [hsum]
        calc (u₁ + u₂) ^ a ≤ (2 * max u₁ u₂) ^ a :=
              Real.rpow_le_rpow (by linarith) hmax ha_pos.le
          _ = (2 : ℝ) ^ a * (max u₁ u₂) ^ a :=
              Real.mul_rpow zero_le_two (le_trans hx_pos.le (le_max_left _ _))
          _ ≤ (2 : ℝ) ^ a * (u₁ ^ a + u₂ ^ a) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total u₁ u₂ with h12 | h12
              · rw [max_eq_right h12]; linarith [Real.rpow_nonneg hx_pos.le a]
              · rw [max_eq_left h12]; linarith [Real.rpow_nonneg hsbar_pos.le a]
      dsimp only [g_en]
      calc (-φ x) ^ a * Real.exp ((n : ℝ) * F x)
          ≤ ((2 : ℝ) ^ a * (u₁ ^ a + u₂ ^ a)) * Real.exp ((n : ℝ) * F x) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ a * ((-φ x - sbar) ^ a * Real.exp ((n : ℝ) * F x)) +
              ((2 : ℝ) ^ a * sbar ^ a) * Real.exp ((n : ℝ) * F x) := by
            dsimp only [u₁, u₂]; ring
    have hint1 : ∫ x in Ωsbar, g_en x ∂hωX.kahlerVolMeasure ≤
        (2 : ℝ) ^ a * (C6_base * Mvol ^ (a / (n : ℝ)) + VX * sbar ^ a) := by
      have h1_cont :
          Continuous (fun x : X ↦ (max (-φ x - sbar) 0) ^ a * Real.exp ((n : ℝ) * F x)) :=
        ((hφ_c2.continuous.neg.sub continuous_const).max continuous_const).rpow_const
          (fun _ ↦ Or.inr ha_pos.le) |>.mul
          (Real.continuous_exp.comp (continuous_const.mul hF))
      have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      have h1_eq : ∫ x in Ωsbar, (max (-φ x - sbar) 0) ^ a * Real.exp ((n : ℝ) * F x)
          ∂hωX.kahlerVolMeasure = Isbar := by
        refine setIntegral_congr_fun hΩsbar_open.measurableSet fun x hx ↦ ?_
        have hx_pos : 0 < -φ x - sbar := hx
        simp [max_eq_left hx_pos.le]
      calc ∫ x in Ωsbar, g_en x ∂hωX.kahlerVolMeasure
          ≤ ∫ x in Ωsbar, ((2 : ℝ) ^ a * ((max (-φ x - sbar) 0) ^ a * Real.exp ((n : ℝ) * F x)) +
              ((2 : ℝ) ^ a * sbar ^ a) * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
            refine setIntegral_mono_on (continuous_integrable hg_cont).integrableOn
              (((continuous_integrable h1_cont).integrableOn.const_mul _).add
                ((continuous_integrable h2_cont).integrableOn.const_mul _))
              hΩsbar_open.measurableSet fun x hx ↦ ?_
            have hx_pos : 0 < -φ x - sbar := hx
            simpa [max_eq_left hx_pos.le] using hpt_Ωsbar x hx
        _ = (2 : ℝ) ^ a * Isbar + ((2 : ℝ) ^ a * sbar ^ a) * φ_sub sbar := by
            rw [integral_add ((continuous_integrable h1_cont).integrableOn.const_mul _)
              ((continuous_integrable h2_cont).integrableOn.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1_eq]
        _ ≤ (2 : ℝ) ^ a * (C6_base * Mvol ^ (a / (n : ℝ))) +
              ((2 : ℝ) ^ a * sbar ^ a) * VX :=
            add_le_add (mul_le_mul_of_nonneg_left hIsbar_le (by positivity))
              (mul_le_mul_of_nonneg_left (hφ_sub_le_VX sbar) (by positivity))
        _ = (2 : ℝ) ^ a * (C6_base * Mvol ^ (a / (n : ℝ)) + VX * sbar ^ a) := by ring
    have hint2 : ∫ x in Ωsbarᶜ, g_en x ∂hωX.kahlerVolMeasure ≤ VX * sbar ^ a := by
      have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      calc ∫ x in Ωsbarᶜ, g_en x ∂hωX.kahlerVolMeasure
          ≤ ∫ x in Ωsbarᶜ, sbar ^ a * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
            refine setIntegral_mono_on (continuous_integrable hg_cont).integrableOn
              ((continuous_integrable h2_cont).integrableOn.const_mul _)
              hΩsbar_open.measurableSet.compl fun x hx ↦ ?_
            have hx_le : -φ x ≤ sbar := by
              have : ¬ 0 < -φ x - sbar := hx; linarith
            have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx_nn hx_le ha_pos.le)
              (Real.exp_pos _).le
        _ = sbar ^ a * ∫ x in Ωsbarᶜ, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ sbar ^ a * ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (continuous_integrable h2_cont)
                (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by positivity)
        _ = VX * sbar ^ a := by rw [hF_norm]; ring
    change ∫ x : X, g_en x ∂hωX.kahlerVolMeasure ≤ Ce
    rw [hsplit]
    dsimp only [a, Ce] at hint1 hint2 ⊢
    linarith

/-- **Theorem 1** (`\label{thm:main1}` / `\label{thm:main}` in `main.tex` Section 2):
Let $(X, \omega_X)$ be a compact $n$-dimensional Kähler manifold, and let $\omega$ be any Kähler
form on $X$ satisfying $\omega \le \kappa \omega_X$ for some $\kappa > 0$. Consider the fully
nonlinear equation
$$f(\lambda[h_\varphi]) = c_\omega e^{F_\omega}, \quad \sup_X \varphi = 0, \quad
\lambda[h_\varphi] \in \Gamma$$
where $(f, \Gamma)$ satisfies structural conditions (1)–(4) with constant $\gamma > 0$. Then for
any $p > 0$, any $C^2$ solution $\varphi$ satisfies:
1. **Trudinger-like inequality**:
   $$\int_X e^{\alpha (-\varphi)^q} \, \omega_X^n \le C_T,$$
2. **Energy-like inequality**:
   $$\int_X (-\varphi)^{pq} e^{n F_\omega} \, \omega_X^n \le C_e,$$
where $q = \frac{n}{n-p}$ if $p < n$ and $q > 0$ is any strictly positive exponent if $p \ge n$,
and $\alpha > 0$, $C_T > 0$, $C_e > 0$ depend only on $(n, p, q, \omega_X, \kappa, \gamma)$ and
upper bounds for $c_\omega^n / V_\omega$ and $\mathrm{Ent}_p(e^{n F_\omega})$. -/
theorem theorem1_trudinger_and_energy
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p q Mvol K : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hq_eq : p < (n : ℝ) → q = (n : ℝ) / ((n : ℝ) - p))
    (hMvol : 0 < Mvol) (hK : 0 < K) :
    ∃ α CT Ce : ℝ, 0 < α ∧ 0 < CT ∧ 0 < Ce ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ},
        IsAdmissibleConeOperator n Γ f γ →
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
            Continuous F →
            cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
            ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
              (hωX.kahlerVolMeasure Set.univ).toReal →
            ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K →
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
            sSup (Set.range φ) = 0 →
            (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
            (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                cω * Real.exp (F x)) →
            (∫ x : X, Real.exp (α * (-φ x) ^ q) ∂hωX.kahlerVolMeasure ≤ CT) ∧
            (∫ x : X, (-φ x) ^ (p * q) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ Ce) := by
  by_cases hp_le : p ≤ (n : ℝ)
  · exact theorem1_of_le_dim hωX hn hn0 hγ hκ hp hp_le hq hq_eq hMvol hK
  · push Not at hp_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
    have hVX_pos : 0 < VX :=
      ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
    let q' : ℝ := (p / (n : ℝ)) * q
    have hq'_pos : 0 < q' := by positivity
    obtain ⟨α, CT', Ce, hα, hCT', hCe, hbound⟩ :=
      theorem1_of_le_dim hωX hn hn0 hγ hκ hn_pos le_rfl hq'_pos
        (fun hlt ↦ (lt_irrefl _ hlt).elim) hMvol (by positivity : 0 < VX + K)
    refine ⟨α, Real.exp α * CT', Ce, hα, by positivity, hCe, ?_⟩
    intro Γ f hOp ω₀ hω hω_le cω F φ hF hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn
    have hEnt_n :
        ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ (n : ℝ) ∂hωX.kahlerVolMeasure ≤ VX + K := by
      have ha_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      have hb_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ p) :=
        ha_cont.mul ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr hp.le)
      have hlhs_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ (n : ℝ)) :=
        ha_cont.mul ((continuous_abs.comp hF).rpow_const
          fun _ ↦ Or.inr hn_pos.le)
      calc ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ (n : ℝ) ∂hωX.kahlerVolMeasure
          ≤ ∫ x : X, (Real.exp ((n : ℝ) * F x) + Real.exp ((n : ℝ) * F x) * |F x| ^ p)
              ∂hωX.kahlerVolMeasure := by
            refine integral_mono (continuous_integrable hlhs_cont)
              (continuous_integrable (ha_cont.add hb_cont)) fun x ↦ ?_
            have hpow_le : |F x| ^ (n : ℝ) ≤ 1 + |F x| ^ p := by
              rcases le_total |F x| 1 with hle1 | hgt1
              · linarith [Real.rpow_le_one (abs_nonneg (F x)) hle1 hn_pos.le,
                  Real.rpow_nonneg (abs_nonneg (F x)) p]
              · linarith [Real.rpow_le_rpow_of_exponent_le hgt1 hp_le.le]
            nlinarith [Real.exp_pos ((n : ℝ) * F x),
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos ((n : ℝ) * F x)).le]
        _ = VX + ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure := by
            rw [integral_add (continuous_integrable ha_cont) (continuous_integrable hb_cont),
              hF_norm]
        _ ≤ VX + K := add_le_add_right hF_ent VX
    obtain ⟨hTrud', hEn'⟩ :=
      hbound hOp hω hω_le hF hMvol_le hF_norm hEnt_n hφ_c2 hφ_sup hlam heqn
    have hφ_np : ∀ x : X, φ x ≤ 0 := by
      intro x
      have hbdd : BddAbove (Set.range φ) := by
        rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
      rw [← hφ_sup]
      exact le_csSup hbdd ⟨x, rfl⟩
    have hq_le_q' : q ≤ q' := by
      dsimp only [q']
      have h1 : 1 ≤ p / (n : ℝ) := (one_le_div hn_pos).mpr hp_le.le
      nlinarith
    refine ⟨?_, ?_⟩
    · have hlhs_cont : Continuous (fun x : X ↦ Real.exp (α * (-φ x) ^ q)) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hq.le))
      have hrhs_cont : Continuous (fun x : X ↦ Real.exp α * Real.exp (α * (-φ x) ^ q')) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hq'_pos.le)))
      calc ∫ x : X, Real.exp (α * (-φ x) ^ q) ∂hωX.kahlerVolMeasure
          ≤ ∫ x : X, Real.exp α * Real.exp (α * (-φ x) ^ q') ∂hωX.kahlerVolMeasure := by
            refine integral_mono (continuous_integrable hlhs_cont)
              (continuous_integrable hrhs_cont) fun x ↦ ?_
            have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
            have hpow_le : (-φ x) ^ q ≤ 1 + (-φ x) ^ q' := by
              rcases le_total (-φ x) 1 with hle1 | hgt1
              · linarith [Real.rpow_le_one hx_nn hle1 hq.le, Real.rpow_nonneg hx_nn q']
              · linarith [Real.rpow_le_rpow_of_exponent_le hgt1 hq_le_q']
            calc Real.exp (α * (-φ x) ^ q)
                ≤ Real.exp (α + α * (-φ x) ^ q') :=
                  Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hpow_le hα.le])
              _ = Real.exp α * Real.exp (α * (-φ x) ^ q') := Real.exp_add _ _
        _ = Real.exp α * ∫ x : X, Real.exp (α * (-φ x) ^ q') ∂hωX.kahlerVolMeasure :=
            integral_const_mul _ _
        _ ≤ Real.exp α * CT' := mul_le_mul_of_nonneg_left hTrud' (Real.exp_pos α).le
    · have hexp_eq : (n : ℝ) * q' = p * q := by
        dsimp only [q']; field_simp [hn_pos.ne']
      rwa [hexp_eq] at hEn'

end Theorem1Main

end Papers.arxiv_2207_08983
end
