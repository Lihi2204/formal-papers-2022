module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_14525.InexactProx

import TauCeti.Analysis.Convex.Subdifferential

/-!
# Type-1 Inexact Proximity Approximations and Single-Tolerance Bounds

Formalization of the second half of Section 4 of
Bednarczuk–Bruccola–Scrivanti–Tran, *Calculus rules for proximal $\varepsilon$-subdifferentials and
inexact proximity operators for weakly convex functions* (`arXiv:2211.14525v2`), covering the
quadratic $\varepsilon$-subdifferential identity (Remark 7, ), Type-1
proximal $\varepsilon$-subdifferential inclusions and exact ($\varepsilon = 0$) equivalences
for $1 / \alpha > \rho$ (Prop. 5, ), the general-$\varepsilon$ Type-1
equivalence with tightened slack, the Type-1 $\to$ Type-2 implication (Remark 9), and
single-tolerance Type-1 approximation (Cor. 1, ).

## Main declarations

* `Papers.arxiv_2211_14525.mem_epsSubdifferential_half_norm_sub_sq_div_iff`,
  `Papers.arxiv_2211_14525.epsSubdifferential_half_norm_sub_sq_div_eq`:
  exact $\varepsilon$-subdifferential of $\frac{1}{2\alpha}\Vert\cdot - y\Vert^2$
  (Remark 7, ).
* `Papers.arxiv_2211_14525.exists_norm_sq_le_mem_proxEpsSubdiff_sum_of_mem_epsProxSet`,
  `Papers.arxiv_2211_14525.mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half`,
  `Papers.arxiv_2211_14525.mem_epsProxSet_zero_iff_exists_type1`,
  `Papers.arxiv_2211_14525.mem_epsProxSet_iff_exists_type1`:
  Type-1 inclusion (Prop. 5, , `\eqref{eq:eps:prox_inclusion}`), exact
  ($\varepsilon = 0$) equivalences for $\rho < 1/\alpha$, and the general-$\varepsilon$ Type-1
  equivalence with tightened slack.
* `Papers.arxiv_2211_14525.smul_sub_mem_proxEpsSubdiff_of_type1_approx`,
  `Papers.arxiv_2211_14525.exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet`,
  `Papers.arxiv_2211_14525.exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet_of_isGammaRho`:
  Type-1 $\to$ Type-2 implication (Remark 9) and single-tolerance approximation
  (Cor. 1, , `\eqref{eq:eps:prox_inclusion:2}`).

## Source correspondence

* Remark 7 (, `eccarx.tex` lines 768–775):
  `mem_epsSubdifferential_half_norm_sub_sq_div_iff`,
  `epsSubdifferential_half_norm_sub_sq_div_eq`.
* Proposition 5 (, `eccarx.tex` lines 779–833):
  `exists_norm_sq_le_mem_proxEpsSubdiff_sum_of_mem_epsProxSet`,
  `mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half`,
  `mem_epsProxSet_zero_iff_exists_type1`,
  `mem_epsProxSet_iff_exists_type1`.
* Remark 9 (`eccarx.tex` lines 840–869): `smul_sub_mem_proxEpsSubdiff_of_type1_approx`.
* Corollary 1 (, `eccarx.tex` lines 874–890):
  `exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet`,
  `exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet_of_isGammaRho`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2211_14525

/-! ### Quadratic `ε`-subdifferential -/

section QuadraticEpsSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise characterization of the `ε`-subdifferential of `z ↦ ‖z - y‖ ^ 2 / (2 * α)`: `v ∈
∂^ε_0 (‖· - y‖² / (2α))(x)` iff
`∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧ v = α⁻¹ • (x - y) + α⁻¹ • e`. -/
theorem mem_epsSubdifferential_half_norm_sub_sq_div_iff {α : ℝ} (hα : 0 < α) (ε : ℝ) (y x v : H) :
    v ∈ TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal))
        ε x ↔
      ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧ v = α⁻¹ • (x - y) + α⁻¹ • e := by
  rw [TauCeti.mem_epsSubdifferential_coe_iff]
  have hid (e z : H) :
      ‖z - y‖ ^ 2 / (2 * α) -
          (‖x - y‖ ^ 2 / (2 * α) + ⟪z - x, α⁻¹ • (x - y) + α⁻¹ • e⟫ - ε) =
        ‖z - x - e‖ ^ 2 / (2 * α) + (ε - ‖e‖ ^ 2 / (2 * α)) := by
    have h1 : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * ⟪z - x, x - y⟫ + ‖x - y‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (z - x) (x - y)
    have h2 : ‖z - x - e‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * ⟪z - x, e⟫ + ‖e‖ ^ 2 :=
      norm_sub_sq_real (z - x) e
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    field_simp [hα.ne']
    ring
  constructor
  · intro hv
    set e : H := α • v - (x - y)
    have hv_eq : v = α⁻¹ • (x - y) + α⁻¹ • e := by
      simp only [e, smul_sub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      abel
    refine ⟨e, ?_, hv_eq⟩
    have hze := hv (x + e)
    rw [innerₗ_apply_apply, hv_eq, add_sub_cancel_left] at hze
    have hid_ze := hid e (x + e)
    simp only [add_sub_cancel_left, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, zero_add] at hid_ze
    linarith
  · rintro ⟨e, he, rfl⟩ z
    rw [innerₗ_apply_apply]
    have hnonneg : 0 ≤ ‖z - x - e‖ ^ 2 / (2 * α) := by positivity
    linarith [hid e z]

/-- Set identity for Remark 7:
`∂^ε_0 (‖· - y‖² / (2α))(x) = { α⁻¹ • (x - y) + α⁻¹ • e | ‖e‖² / (2α) ≤ ε }`. -/
theorem epsSubdifferential_half_norm_sub_sq_div_eq {α : ℝ} (hα : 0 < α) (ε : ℝ) (y x : H) :
    TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) ε x =
      {v : H | ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧ v = α⁻¹ • (x - y) + α⁻¹ • e} := by
  ext v
  exact mem_epsSubdifferential_half_norm_sub_sq_div_iff hα ε y x v

end QuadraticEpsSubdiff

/-! ### Type-1 approximation, Remark 9, and Corollary 1 -/

section Type1Approximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isWeaklyConvexEReal_zero_quad_shift {ρ : ℝ} {f : H → EReal}
    (hbot : ∀ x : H, f x ≠ ⊥) (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) (y : H) :
    VariationalAnalysis.IsWeaklyConvexEReal 0
      (fun z ↦ f z + ((ρ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal)) := by
  rw [isWeaklyConvexEReal_zero_iff
    (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot z, EReal.coe_ne_bot _⟩)]
  set g : H → EReal := fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have heq : ∀ z : H, f z + ((ρ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) =
      g z + ((innerₗ H z (-ρ • y) + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
    intro z
    induction hfz : f z using EReal.rec with
    | bot => dsimp only [g]; rw [hfz, EReal.bot_add, EReal.bot_add, EReal.bot_add]
    | top => dsimp only [g]; rw [hfz, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe s =>
      dsimp only [g]
      rw [hfz, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
        innerₗ_apply_apply, real_inner_smul_right, norm_sub_sq_real]
      ring
  simp_rw [heq]
  exact (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (f := g) (-ρ • y)
    (ρ / 2 * ‖y‖ ^ 2)).2 (hf.convex_epigraph_add hbot)

private lemma isWeaklyConvexEReal_zero_half_norm_sub_sq_div {β : ℝ} (hβ : 0 < β) (y : H) :
    VariationalAnalysis.IsWeaklyConvexEReal 0
      (fun z : H ↦ ((‖z - y‖ ^ 2 / (2 * β) : ℝ) : EReal)) := by
  rw [isWeaklyConvexEReal_zero_iff (fun _ ↦ EReal.coe_ne_bot _)]
  have hconv : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z - y‖ ^ 2 / (2 * β)) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsub : (s • a + t • b) - y = s • (a - y) + t • (b - y) := by
      calc (s • a + t • b) - y = (s • a + t • b) - (s + t) • y := by rw [hst, one_smul]
        _ = s • (a - y) + t • (b - y) := by module
    have htri : ‖(s • a + t • b) - y‖ ≤ s * ‖a - y‖ + t * ‖b - y‖ := by
      rw [hsub]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
    have hsq : ‖(s • a + t • b) - y‖ ^ 2 ≤ s * ‖a - y‖ ^ 2 + t * ‖b - y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : s * ‖a - y‖ ^ 2 + t * ‖b - y‖ ^ 2 - (s * ‖a - y‖ + t * ‖b - y‖) ^ 2 =
          s * t * (‖a - y‖ - ‖b - y‖) ^ 2 := by
        linear_combination (s * ‖a - y‖ ^ 2 + t * ‖b - y‖ ^ 2) * hst.symm
      nlinarith [sq_nonneg (‖a - y‖ - ‖b - y‖), mul_nonneg hs ht]
    calc ‖(s • a + t • b) - y‖ ^ 2 / (2 * β)
        ≤ (s * ‖a - y‖ ^ 2 + t * ‖b - y‖ ^ 2) / (2 * β) := by gcongr
      _ = s * (‖a - y‖ ^ 2 / (2 * β)) + t * (‖b - y‖ ^ 2 / (2 * β)) := by ring
  convert hconv.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma mem_epsSubdifferential_add_half_norm_sub_sq_iff (ρ : ℝ) (f : H → EReal)
    (ε : ℝ) (y x₀ v : H) :
    v ∈ TauCeti.epsSubdifferential (innerₗ H)
        (fun z ↦ f z + ((ρ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal)) ε x₀ ↔
      v - ρ • (x₀ - y) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀ := by
  rw [TauCeti.mem_epsSubdifferential_iff, VariationalAnalysis.mem_proxEpsSubdiff_iff]
  rcases eq_or_ne (f x₀) ⊥ with hbot | hbot
  · simp [hbot, EReal.bot_add]
  rcases eq_or_ne (f x₀) ⊤ with htop | htop
  · simp only [htop, ne_eq, not_true_eq_false, false_and, and_false, EReal.top_add_coe]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨(f x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [hr, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, innerₗ_apply_apply]
  refine forall_congr' fun x ↦ ?_
  induction f x using EReal.rec with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe s =>
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : ρ / 2 * ‖x - y‖ ^ 2 - ρ / 2 * ‖x₀ - y‖ ^ 2 =
        ⟪x - x₀, ρ • (x₀ - y)⟫ + ρ / 2 * ‖x - x₀‖ ^ 2 := by
      have hadd : x - y = (x - x₀) + (x₀ - y) := by abel
      rw [hadd, norm_add_sq_real (x - x₀) (x₀ - y), real_inner_smul_right]
      ring
    have hinner1 : ⟪v - ρ • (x₀ - y), x - x₀⟫ =
        ⟪x - x₀, v⟫ - ρ * ⟪x - x₀, x₀ - y⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x - x₀) v,
        real_inner_comm (x - x₀) (x₀ - y)]
    rw [hinner1]
    rw [real_inner_smul_right] at hsq
    constructor <;> intro h <;> linarith

/-- **Type-1 proximal `ε`-subdifferential inclusion** (,
`\eqref{eq:eps:prox_inclusion}`): if `f` never takes `⊥` and satisfies
`VariationalAnalysis.IsWeaklyConvexEReal ρ f` on a Hilbert space `H`, `α > 0`, and
`xε ∈ VariationalAnalysis.epsProxSet ε α f y`, then there exist `ε₀, ε₁ ≥ 0` with `ε₀ + ε₁ ≤ ε`
and `e : H` with `‖e‖ ^ 2 / (2 * α) ≤ ε₀` such that
`α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f xε`. -/
theorem exists_norm_sq_le_mem_proxEpsSubdiff_sum_of_mem_epsProxSet
    [CompleteSpace H] {ρ α ε : ℝ} (hα : 0 < α) {f : H → EReal}
    (hbot : ∀ x : H, f x ≠ ⊥) (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f)
    {y xε : H} (hxε : xε ∈ VariationalAnalysis.epsProxSet ε α f y) :
    ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ ε ∧
      ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε₀ ∧
        α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f xε := by
  have hρ : 0 ≤ ρ := hf.nonneg
  have hxε_top : f xε ≠ ⊤ := fun ht ↦
    hxε.2.1 (by dsimp only; rw [ht, EReal.top_add_coe])
  have hfun : (fun z : H ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) + f =
      fun z ↦ f z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal) :=
    funext fun z ↦ by rw [Pi.add_apply, add_comm]
  have hfermat : (0 : H) ∈ VariationalAnalysis.proxEpsSubdiff ((0 + ρ) / 2) ε
      ((fun z ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) + f) xε := by
    rw [zero_add]
    have hcrit := isEpsCritical_of_isEpsSolution (by positivity : 0 ≤ ρ / 2)
      (VariationalAnalysis.mem_epsProxSet_iff.1 hxε)
    rw [VariationalAnalysis.isEpsCritical_iff] at hcrit
    rwa [hfun]
  have hqual : ∃ x₀ : H,
      ((‖x₀ - y‖ ^ 2 / (2 * α) : ℝ) : EReal) ≠ ⊤ ∧ f x₀ ≠ ⊤ ∧
      (ContinuousAt (fun z : H ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal) +
          ((0 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ∨
        ContinuousAt (fun z : H ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀) := by
    refine ⟨xε, EReal.coe_ne_top _, hxε_top, Or.inl ?_⟩
    simp only [← EReal.coe_add]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt
  rw [proxEpsSubdiff_add_eq_biUnion (fun _ ↦ EReal.coe_ne_bot _)
    (isWeaklyConvexEReal_zero_half_norm_sub_sq_div hα y) hbot hf hqual ε xε] at hfermat
  simp only [mem_iUnion, exists_prop, zero_div, proxEpsSubdiff_zero_modulus] at hfermat
  rcases hfermat with ⟨ε₀, hε₀, ε₁, hε₁, hsum, w₀, hw₀, w₁, hw₁, hadd⟩
  obtain ⟨e, he, hw₀_eq⟩ := (mem_epsSubdifferential_half_norm_sub_sq_div_iff hα ε₀ y xε w₀).1 hw₀
  have hw₁_eq : w₁ = α⁻¹ • (y - xε - e) := by
    calc w₁ = -w₀ := eq_neg_of_add_eq_zero_right hadd
      _ = -(α⁻¹ • (xε - y) + α⁻¹ • e) := by rw [hw₀_eq]
      _ = α⁻¹ • (y - xε - e) := by rw [← smul_add]; simp [smul_sub]; abel
  rw [hw₁_eq] at hw₁
  exact ⟨ε₀, ε₁, hε₀, hε₁, hsum, e, he, hw₁⟩

/-- **Exact (`ε = 0`) Type-1 proximal-point equivalence** (Prop. 5, ,
`eccarx.tex` lines 786, 811–832): when `α > 0`, `ρ < α⁻¹`, `f` never takes `⊥`, and `f` is
`ρ`-weakly convex, `x₀ ∈ VariationalAnalysis.epsProxSet 0 α f y` iff
`α⁻¹ • (y - x₀) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) 0 f x₀`. -/
theorem mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half {ρ α : ℝ} (hα : 0 < α)
    (hstep : ρ < α⁻¹) {f : H → EReal} (hbot : ∀ x : H, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) (y x₀ : H) :
    x₀ ∈ VariationalAnalysis.epsProxSet 0 α f y ↔
      α⁻¹ • (y - x₀) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) 0 f x₀ := by
  constructor
  · intro hx₀
    exact mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal hbot hf
      (smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet hf.nonneg hα hx₀)
  · intro hv
    rw [mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff hα hstep.le hbot hf]
    exact proxEpsSubdiff_mono le_rfl (le_add_of_nonneg_right (by positivity)) hv

/-- **Exact (`ε = 0`) Type-1 equivalence in existential form** (Prop. 5, ,
`eccarx.tex` lines 782–786, 811–832): specializing `\eqref{eq:eps:prox_inclusion}` at `ε = 0`
when `α > 0` and `ρ < α⁻¹` yields a full equivalence. -/
theorem mem_epsProxSet_zero_iff_exists_type1 {ρ α : ℝ} (hα : 0 < α) (hstep : ρ < α⁻¹)
    {f : H → EReal} (hbot : ∀ x : H, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) (y x₀ : H) :
    x₀ ∈ VariationalAnalysis.epsProxSet 0 α f y ↔
      ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 0 ∧
        ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε₀ ∧
          α⁻¹ • (y - x₀ - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f x₀ := by
  rw [mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half hα hstep hbot hf]
  constructor
  · intro hv
    refine ⟨0, 0, le_rfl, le_rfl, by norm_num, 0, by simp, ?_⟩
    simpa only [sub_zero] using hv
  · rintro ⟨ε₀, ε₁, hε₀, hε₁, hsum, e, he, hv⟩
    have hε₀0 : ε₀ = 0 := by linarith
    have hε₁0 : ε₁ = 0 := by linarith
    have he0 : e = 0 := by
      have hpos : 0 < 2 * α := by positivity
      have hsq : ‖e‖ ^ 2 ≤ 0 := by
        rw [hε₀0, div_le_iff₀ hpos, zero_mul] at he
        exact he
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    rw [hε₁0, he0, sub_zero] at hv
    exact hv

/-- **General-`ε` Type-1 equivalence with tightened slack (`1 / α > ρ`)**:
general-`ε` counterpart to Prop. 5 under `α > 0` and `ρ < α⁻¹`,
showing `xε ∈ VariationalAnalysis.epsProxSet ε α f y` iff there exist `ε₀, ε₁ ≥ 0` with
`ε₀ + ε₁ ≤ ε` and `e : H` with tightened slack `‖e‖ ^ 2 / (2 * α * (1 - α * ρ)) ≤ ε₀` such that
`α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f xε`. -/
theorem mem_epsProxSet_iff_exists_type1 [CompleteSpace H] {ρ α ε : ℝ} (hα : 0 < α)
    (hstep : ρ < α⁻¹) {f : H → EReal} (hbot : ∀ x : H, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) (y xε : H) :
    xε ∈ VariationalAnalysis.epsProxSet ε α f y ↔
      ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ ε ∧
        ∃ e : H, ‖e‖ ^ 2 / (2 * α * (1 - α * ρ)) ≤ ε₀ ∧
          α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f xε := by
  have h1αρ : 0 < 1 - α * ρ := by
    have hmul : α * ρ < α * α⁻¹ := mul_lt_mul_of_pos_left hstep hα
    rw [mul_inv_cancel₀ hα.ne'] at hmul
    linarith
  set αtilde : ℝ := α / (1 - α * ρ)
  have hαtilde : 0 < αtilde := div_pos hα h1αρ
  set h₀ : H → EReal := fun z ↦ ((‖z - y‖ ^ 2 / (2 * αtilde) : ℝ) : EReal)
  set h₁ : H → EReal := fun z ↦ f z + ((ρ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal)
  have hsum_obj : (fun z : H ↦ f z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) = h₀ + h₁ := by
    ext z
    simp only [Pi.add_apply, h₀, h₁]
    induction f z using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.bot_add, EReal.add_bot]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.coe_add_top]
    | coe s =>
      simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp only [αtilde]
      field_simp [hα.ne', h1αρ.ne']
      ring
  have heq_norm (e : H) :
      ‖(1 - α * ρ)⁻¹ • e‖ ^ 2 / (2 * αtilde) = ‖e‖ ^ 2 / (2 * α * (1 - α * ρ)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1αρ.le), mul_pow]
    dsimp only [αtilde]
    field_simp [hα.ne', h1αρ.ne']
  have hstep_smul (e : H) :
      αtilde⁻¹ • (xε - y) + αtilde⁻¹ • ((1 - α * ρ)⁻¹ • e) + ρ • (xε - y) =
        -(α⁻¹ • (y - xε - e)) := by
    have h1 : (1 - α * ρ) / α + ρ = α⁻¹ := by field_simp [hα.ne']; ring
    have h2 : (1 - α * ρ) / α * (1 - α * ρ)⁻¹ = α⁻¹ := by field_simp [hα.ne', h1αρ.ne']
    calc αtilde⁻¹ • (xε - y) + αtilde⁻¹ • ((1 - α * ρ)⁻¹ • e) + ρ • (xε - y)
        = ((1 - α * ρ) / α + ρ) • (xε - y) + ((1 - α * ρ) / α * (1 - α * ρ)⁻¹) • e := by
            dsimp only [αtilde]; rw [inv_div, smul_smul]; module
      _ = α⁻¹ • (xε - y) + α⁻¹ • e := by rw [h1, h2]
      _ = -(α⁻¹ • (y - xε - e)) := by module
  constructor
  · intro hxε
    have hxε_top : f xε ≠ ⊤ := fun ht ↦
      hxε.2.1 (by dsimp only; rw [ht, EReal.top_add_coe])
    have hfermat : (0 : H) ∈ VariationalAnalysis.proxEpsSubdiff ((0 + 0) / 2) ε (h₀ + h₁) xε := by
      rw [zero_add, zero_div, proxEpsSubdiff_zero_modulus]
      have hcrit := isEpsCritical_of_isEpsSolution le_rfl
        (VariationalAnalysis.mem_epsProxSet_iff.1 hxε)
      rw [VariationalAnalysis.isEpsCritical_iff, proxEpsSubdiff_zero_modulus] at hcrit
      rwa [← hsum_obj]
    have hqual : ∃ x₀ : H, h₀ x₀ ≠ ⊤ ∧ h₁ x₀ ≠ ⊤ ∧
        (ContinuousAt (fun z : H ↦ h₀ z + ((0 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ∨
          ContinuousAt (fun z : H ↦ h₁ z + ((0 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀) := by
      refine ⟨xε, EReal.coe_ne_top _,
        EReal.add_ne_top hxε_top (EReal.coe_ne_top _), Or.inl ?_⟩
      dsimp only [h₀]
      simp only [← EReal.coe_add]
      exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt
    rw [proxEpsSubdiff_add_eq_biUnion (fun _ ↦ EReal.coe_ne_bot _)
      (isWeaklyConvexEReal_zero_half_norm_sub_sq_div hαtilde y)
      (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot z, EReal.coe_ne_bot _⟩)
      (isWeaklyConvexEReal_zero_quad_shift hbot hf y) hqual ε xε] at hfermat
    simp only [mem_iUnion, exists_prop, zero_div, proxEpsSubdiff_zero_modulus] at hfermat
    rcases hfermat with ⟨ε₀, hε₀, ε₁, hε₁, hsum, w₀, hw₀, w₁, hw₁, hadd⟩
    obtain ⟨e', he', hw₀_eq⟩ :=
      (mem_epsSubdifferential_half_norm_sub_sq_div_iff hαtilde ε₀ y xε w₀).1 hw₀
    set e : H := (1 - α * ρ) • e'
    have he'_eq : e' = (1 - α * ρ)⁻¹ • e := by
      simp [e, smul_smul, inv_mul_cancel₀ h1αρ.ne']
    rw [he'_eq, heq_norm] at he'
    have hw₁_eq : w₁ - ρ • (xε - y) = α⁻¹ • (y - xε - e) := by
      have hw1_neg : w₁ = -w₀ := eq_neg_of_add_eq_zero_right hadd
      have hsum_id := hstep_smul e
      rw [← he'_eq, ← hw₀_eq] at hsum_id
      calc w₁ - ρ • (xε - y) = -(w₀ + ρ • (xε - y)) := by rw [hw1_neg]; abel
        _ = -(-(α⁻¹ • (y - xε - e))) := by rw [hsum_id]
        _ = α⁻¹ • (y - xε - e) := neg_neg _
    rw [mem_epsSubdifferential_add_half_norm_sub_sq_iff, hw₁_eq] at hw₁
    exact ⟨ε₀, ε₁, hε₀, hε₁, hsum, e, he', hw₁⟩
  · rintro ⟨ε₀, ε₁, hε₀, hε₁, hsum, e, he, hsub⟩
    set w₀ : H := αtilde⁻¹ • (xε - y) + αtilde⁻¹ • ((1 - α * ρ)⁻¹ • e)
    have hw₀ : w₀ ∈ VariationalAnalysis.proxEpsSubdiff (0 / 2) ε₀ h₀ xε := by
      rw [zero_div, proxEpsSubdiff_zero_modulus,
        mem_epsSubdifferential_half_norm_sub_sq_div_iff hαtilde]
      refine ⟨(1 - α * ρ)⁻¹ • e, ?_, rfl⟩
      rwa [heq_norm]
    have hw₁ : -w₀ ∈ VariationalAnalysis.proxEpsSubdiff (0 / 2) ε₁ h₁ xε := by
      rw [zero_div, proxEpsSubdiff_zero_modulus,
        mem_epsSubdifferential_add_half_norm_sub_sq_iff]
      have hneg_id : -w₀ - ρ • (xε - y) = α⁻¹ • (y - xε - e) := by
        have hs := hstep_smul e
        calc -w₀ - ρ • (xε - y) = -(w₀ + ρ • (xε - y)) := by abel
          _ = -(-(α⁻¹ • (y - xε - e))) := by rw [hs]
          _ = α⁻¹ • (y - xε - e) := neg_neg _
      rwa [hneg_id]
    have hzero : (0 : H) ∈ VariationalAnalysis.proxEpsSubdiff (0 / 2) ε (h₀ + h₁) xε := by
      have hinc := proxEpsSubdiff_add_subset h₀ h₁ hsum
        (by norm_num : (0 : ℝ) + 0 ≤ 0) xε ⟨w₀, hw₀, -w₀, hw₁, add_neg_cancel w₀⟩
      simpa using hinc
    rw [zero_div, proxEpsSubdiff_zero_modulus, TauCeti.mem_epsSubdifferential_iff,
      ← hsum_obj] at hzero
    rcases hzero with ⟨hbot', htop', hineq⟩
    dsimp only at hbot' htop' hineq
    have hfxε_bot : f xε ≠ ⊥ := fun hb ↦ hbot' (by rw [hb, EReal.bot_add])
    have hfxε_top : f xε ≠ ⊤ := fun ht ↦ htop' (by rw [ht, EReal.top_add_coe])
    rw [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hfxε_bot, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hfxε_top (EReal.coe_ne_top _), fun x ↦ ?_⟩
    have hx := hineq x
    rw [map_zero, zero_sub] at hx
    induction hfx : f x using EReal.rec with
    | bot =>
      rw [hfx, EReal.bot_add, le_bot_iff, ← EReal.coe_toReal hfxε_top hfxε_bot, ← EReal.coe_add,
        ← EReal.coe_add] at hx
      exact absurd hx (EReal.coe_ne_bot _)
    | top =>
      rw [EReal.top_add_coe, EReal.top_add_coe]
      exact le_top
    | coe s =>
      rw [hfx, ← EReal.coe_toReal hfxε_top hfxε_bot, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_toReal hfxε_top hfxε_bot, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- **Remark 9 (`eccarx.tex` lines 840–869)**: Cauchy–Schwarz and Young's inequality yield the
Type-2 condition `\eqref{eq:eps:prox_inclusion:kruger}` directly from the Type-1 condition
`\eqref{eq:eps:prox_inclusion}`. -/
theorem smul_sub_mem_proxEpsSubdiff_of_type1_approx {ρ α ε₀ ε₁ ε : ℝ} (hα : 0 < α)
    (hε : ε₀ + ε₁ ≤ ε) {f : H → EReal} {y xε e : H} (he : ‖e‖ ^ 2 / (2 * α) ≤ ε₀)
    (hsub : α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε₁ f xε) :
    α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2 + 1 / (2 * α)) ε f xε := by
  refine ⟨hsub.1, hsub.2.1, fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
  · rw [hx_top]; exact le_top
  have hx_bot := VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hsub x
  have h1 := toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff hsub hx_top
  rw [real_inner_smul_left, inner_sub_left] at h1
  have hcs : ⟪α⁻¹ • e, x - xε⟫ ≤ ε₀ + 1 / (2 * α) * ‖x - xε‖ ^ 2 := by
    rw [real_inner_smul_left]
    have hnorm : ⟪e, x - xε⟫ ≤ ‖e‖ * ‖x - xε‖ := real_inner_le_norm e (x - xε)
    have hyoung : 0 ≤ (‖x - xε‖ - ‖e‖) ^ 2 := sq_nonneg _
    have h2 : α⁻¹ * ⟪e, x - xε⟫ ≤ ‖e‖ ^ 2 / (2 * α) + 1 / (2 * α) * ‖x - xε‖ ^ 2 := by
      have h3 : 2 * (‖e‖ * ‖x - xε‖) ≤ ‖e‖ ^ 2 + ‖x - xε‖ ^ 2 := by nlinarith
      rw [show ‖e‖ ^ 2 / (2 * α) + 1 / (2 * α) * ‖x - xε‖ ^ 2 =
          α⁻¹ * ((‖e‖ ^ 2 + ‖x - xε‖ ^ 2) / 2) by field_simp [hα.ne']]
      gcongr
      linarith
    linarith
  rw [← EReal.coe_toReal hsub.2.1 hsub.1, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left]
  rw [real_inner_smul_left] at hcs
  linarith

/-- **Corollary 1 (, `\eqref{eq:eps:prox_inclusion:2}`)**:
`xε ∈ VariationalAnalysis.epsProxSet ε α f y` yields `e : H` with `‖e‖ ^ 2 / (2 * α) ≤ ε`
and `α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f xε`. -/
theorem exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet
    [CompleteSpace H] {ρ α ε : ℝ} (hα : 0 < α) {f : H → EReal}
    (hbot : ∀ x : H, f x ≠ ⊥) (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f)
    {y xε : H} (hxε : xε ∈ VariationalAnalysis.epsProxSet ε α f y) :
    ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧
      α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f xε := by
  obtain ⟨ε₀, ε₁, hε₀, hε₁, hsum, e, he, hw⟩ :=
    exists_norm_sq_le_mem_proxEpsSubdiff_sum_of_mem_epsProxSet hα hbot hf hxε
  exact ⟨e, he.trans (by linarith), proxEpsSubdiff_mono (by linarith) le_rfl hw⟩

/-- **Corollary 1** for `VariationalAnalysis.IsGammaRho ρ f`:
direct recall of `VariationalAnalysis.exists_mem_proxEpsSubdiff_of_mem_epsProxSet`. -/
theorem exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet_of_isGammaRho
    [CompleteSpace H] {ρ α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) {f : H → EReal}
    (hh : VariationalAnalysis.IsGammaRho ρ f) {y xε : H}
    (hxε : xε ∈ VariationalAnalysis.epsProxSet ε α f y) :
    ∃ e : H, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧
      α⁻¹ • (y - xε - e) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f xε :=
  VariationalAnalysis.exists_mem_proxEpsSubdiff_of_mem_epsProxSet hh hα hε hxε

end Type1Approximation

end Papers.arxiv_2211_14525

end

end
