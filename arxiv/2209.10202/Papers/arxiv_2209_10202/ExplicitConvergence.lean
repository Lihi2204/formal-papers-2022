module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10202.ImplicitConvergence

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Sequences
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Explicit Viscosity Approximation Method (Section 4, Theorem 4.1)

Formalization of the explicit iterative viscosity algorithm and its strong convergence theorem
(Theorem 4.1) from Section 4 of Ramzi May, *Viscosity approximation method for a
variational problem* (`arXiv:2209.10202v1`), verified under standard Lean axioms:

1. **Explicit viscosity iteration (`explicitViscositySeq`)**: recursive sequence
   `x 0 = x₀`, `x (n + 1) = α n • f (x n) + (1 - α n) • S (P_Q(x n - λ n • A (x n)))`, with
   invariance in `Q` (`explicitViscositySeq_mem`) and uniform boundedness
   (`norm_explicitViscositySeq_sub_le`).
2. **Parameter sensitivity of `viscosityOp` (`norm_viscosityOp_params_sub_le`)**: Lipschitz
   variation bound in `(t, μ)` used to control successive step differences `‖x (n + 1) - x n‖`.
3. **Strong convergence (`tendsto_explicitViscositySeq`, Theorem 4.1)**: under assumptions
   (A1)–(A5) and parameter conditions (i)–(iv), for every initial point `x₀ ∈ Q`,
   `explicitViscositySeq ... x₀ n` converges strongly in `H` as `n → ∞` to the unique solution
   `variationalSol ...` of the variational problem `(VP)`.

## Main declarations

- `Papers.arxiv_2209_10202.explicitViscositySeq`,
  `Papers.arxiv_2209_10202.explicitViscositySeq_zero`,
  `Papers.arxiv_2209_10202.explicitViscositySeq_succ`,
  `Papers.arxiv_2209_10202.explicitViscositySeq_mem`,
  `Papers.arxiv_2209_10202.norm_explicitViscositySeq_sub_le`.
- `Papers.arxiv_2209_10202.norm_viscosityOp_params_sub_le`.
- `Papers.arxiv_2209_10202.tendsto_explicitViscositySeq`.

## Source correspondence

Anchored to
`Viscosity_approximation_method_for_a_variational_prblem.tex`
(`arXiv:2209.10202v1`, Section 4):
- Iterative process (Eq. `(0.1)` / Eq. `(1.6)`): `explicitViscositySeq`,
  `explicitViscositySeq_zero`, `explicitViscositySeq_succ`, `explicitViscositySeq_mem`,
  `norm_explicitViscositySeq_sub_le`.
- Theorem 4.1: `norm_viscosityOp_params_sub_le`,
  `tendsto_explicitViscositySeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open scoped InnerProductSpace NNReal

section ExplicitViscosity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit viscosity iterative sequence
`x (n + 1) = α n • f (x n) + (1 - α n) • S (P_Q(x n - λ n • A (x n)))` starting from `x 0 = x₀`. -/
@[expose]
noncomputable def explicitViscositySeq (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 =>
    viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n)
      (explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ n)

/-- Initial value `explicitViscositySeq ... 0 = x₀`. -/
@[simp]
theorem explicitViscositySeq_zero (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (x₀ : H) :
    explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ 0 = x₀ := rfl

/-- Recursive step `explicitViscositySeq ... (n + 1)`. -/
@[simp]
theorem explicitViscositySeq_succ (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (α lam : ℕ → ℝ) (x₀ : H) (n : ℕ) :
    explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ (n + 1) =
      viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n)
        (explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ n) := rfl

/-- Every iterate of `explicitViscositySeq` remains in `Q` when `x₀ ∈ Q`, `S` and `f` map `Q` into
`Q`, and `α n ∈ [0, 1]`. -/
theorem explicitViscositySeq_mem {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hf_maps : ∀ x ∈ Q, f x ∈ Q)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (lam : ℕ → ℝ)
    {x₀ : H} (hx₀ : x₀ ∈ Q) (n : ℕ) :
    explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ n ∈ Q := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [explicitViscositySeq_succ]
    exact viscosityOp_mem Q hQ_ne hQ_cl hQ_conv hS_maps hf_maps (hα n) (lam n) ih

/-- Fixed-point identity `viscosityOp ... t μ q = t • f q + (1 - t) • q`
for `q ∈ commonSolSet Q S A` and any `0 ≤ μ`. -/
private lemma viscosityOp_eq_of_mem_commonSolSet_of_nonneg {Q : Set H} (hQ_ne : Q.Nonempty)
    (hQ_cl : IsClosed Q) (hQ_conv : Convex ℝ Q) {S A f : H → H} {q : H}
    (hq : q ∈ commonSolSet Q S A) (t : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ q = t • f q + (1 - t) • q := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · obtain ⟨hqQ, hSq, _⟩ := mem_commonSolSet_iff.mp hq
    have hp : projGradientStep Q hQ_ne hQ_cl hQ_conv A 0 q = q := by
      symm
      refine (eq_projSet_iff hQ_ne hQ_cl hQ_conv).mpr ⟨hqQ, fun y _ ↦ ?_⟩
      simp
    rw [viscosityOp_def, hp, hSq]
  · exact viscosityOp_eq_of_mem_commonSolSet hQ_ne hQ_cl hQ_conv hq t hμ_pos

/-- Uniform distance bound
`‖explicitViscositySeq ... n - q‖ ≤ max ‖x₀ - q‖ (‖f q - q‖ / (1 - ρ))` for every
`q ∈ commonSolSet Q S A` and `n : ℕ`. -/
theorem norm_explicitViscositySeq_sub_le {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {α lam : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (2 * ν))
    {x₀ : H} (hx₀ : x₀ ∈ Q) {q : H} (hq : q ∈ commonSolSet Q S A) (n : ℕ) :
    ‖explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀ n - q‖ ≤
      max ‖x₀ - q‖ (‖f q - q‖ / (1 - ρ)) := by
  set R : ℝ := max ‖x₀ - q‖ (‖f q - q‖ / (1 - ρ))
  have hσ : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  have hqQ : q ∈ Q := (mem_commonSolSet_iff.mp hq).1
  have hfq_le : ‖f q - q‖ ≤ (1 - ρ) * R := by
    have hdiv : ‖f q - q‖ / (1 - ρ) ≤ R := le_max_right _ _
    exact (div_le_iff₀' hσ).mp hdiv
  induction n with
  | zero =>
    rw [explicitViscositySeq_zero]
    exact le_max_left _ _
  | succ n ih =>
    set x := explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀
    have hxQ : x n ∈ Q :=
      explicitViscositySeq_mem hQ_ne hQ_cl hQ_conv hS_maps hf_maps
        (fun k ↦ Set.Ioc_subset_Icc_self (hα k)) lam hx₀ n
    have hqeq := viscosityOp_eq_of_mem_commonSolSet_of_nonneg hQ_ne hQ_cl hQ_conv (f := f) hq (α n)
      (hlam n).1
    have hsplit :
        x (n + 1) - q =
          (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) q) + α n • (f q - q) := by
      change viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) - q = _
      rw [hqeq, smul_sub, sub_smul, one_smul]
      abel
    have hcontr := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
      (Set.Ioc_subset_Icc_self (hα n)) (hlam n) hxQ hqQ
    have hcoeff0 : 0 ≤ 1 - (1 - ρ) * α n := viscosityContractionCoeff_nonneg hf (hα n)
    calc
      ‖x (n + 1) - q‖ ≤
          ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) q‖ +
            ‖α n • (f q - q)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (1 - (1 - ρ) * α n) * ‖x n - q‖ + α n * ‖f q - q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα n).1.le]
          gcongr
      _ ≤ (1 - (1 - ρ) * α n) * R + α n * ((1 - ρ) * R) := by
          gcongr
          exact (hα n).1.le
      _ = R := by ring

/-- Parameter sensitivity bound for `viscosityOp` in `(t, μ)`:
`‖T_{t₂, μ₂}(y) - T_{t₁, μ₁}(y)‖ ≤ |t₂ - t₁| * ‖f y - S (P_Q(y - μ₂ • A y))‖ + |μ₂ - μ₁| * ‖A y‖`
whenever `t₁ ∈ [0, 1]` and `S` is nonexpansive on `Q`. -/
theorem norm_viscosityOp_params_sub_le {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (t₂ μ₁ μ₂ : ℝ) (y : H) :
    ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₂ μ₂ y -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₁ μ₁ y‖ ≤
      |t₂ - t₁| * ‖f y - S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ₂ y)‖ +
        |μ₂ - μ₁| * ‖A y‖ := by
  set z₁ := projGradientStep Q hQ_ne hQ_cl hQ_conv A μ₁ y
  set z₂ := projGradientStep Q hQ_ne hQ_cl hQ_conv A μ₂ y
  have hsplit :
      viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₂ μ₂ y -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₁ μ₁ y =
      (t₂ - t₁) • (f y - S z₂) + (1 - t₁) • (S z₂ - S z₁) := by
    simp only [viscosityOp_def, z₁, z₂, sub_smul, smul_sub]
    abel
  have hS_le : ‖S z₂ - S z₁‖ ≤ ‖z₂ - z₁‖ :=
    hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ₂ y)
      (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ₁ y)
  have hz_le : ‖z₂ - z₁‖ ≤ |μ₂ - μ₁| * ‖A y‖ := by
    calc
      ‖z₂ - z₁‖ ≤ ‖(y - μ₂ • A y) - (y - μ₁ • A y)‖ :=
        norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
      _ = ‖(μ₁ - μ₂) • A y‖ := by congr 1; rw [sub_smul]; abel
      _ = |μ₂ - μ₁| * ‖A y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have h1t : |1 - t₁| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₁.2)]
    linarith [ht₁.1]
  calc
    ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₂ μ₂ y -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t₁ μ₁ y‖
      ≤ ‖(t₂ - t₁) • (f y - S z₂)‖ + ‖(1 - t₁) • (S z₂ - S z₁)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = |t₂ - t₁| * ‖f y - S z₂‖ + |1 - t₁| * ‖S z₂ - S z₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |t₂ - t₁| * ‖f y - S z₂‖ + 1 * (|μ₂ - μ₁| * ‖A y‖) := by
        gcongr
        exact hS_le.trans hz_le
    _ = |t₂ - t₁| * ‖f y - S z₂‖ + |μ₂ - μ₁| * ‖A y‖ := by ring

omit [CompleteSpace H] in
private lemma norm_convexComb_sq_le_exp {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (u v : H) :
    ‖t • u + (1 - t) • v‖ ^ 2 ≤ t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 := by
  have ht0 : 0 ≤ t := ht.1
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsq : 0 ≤ t * (1 - t) * ‖u - v‖ ^ 2 := by positivity
  rw [@norm_add_sq ℝ, @norm_sub_sq ℝ, norm_smul, norm_smul, inner_smul_left, inner_smul_right] at *
  simp only [RCLike.re_to_real, Real.norm_eq_abs, conj_trivial] at *
  nlinarith [sq_abs t, sq_abs (1 - t)]

omit [CompleteSpace H] in
private lemma norm_add_sq_le_add_two_inner_exp (u v : H) :
    ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪v, u + v⟫_ℝ := by
  rw [@norm_add_sq ℝ, inner_add_right, real_inner_comm v u]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖v‖]

private lemma tendsto_abs_div_next_of_tendsto_div {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0)) :
    Tendsto (fun n ↦ |α (n + 1) - α n| / α (n + 1)) atTop (nhds 0) := by
  have hratio : Tendsto (fun n ↦ α (n + 1) / α n) atTop (nhds 1) := by
    have heq : (fun n ↦ α (n + 1) / α n) = fun n ↦ 1 + (α (n + 1) - α n) / α n := by
      ext n
      field_simp [(hα_pos n).ne']
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add hα_reg
  have hquot :
      Tendsto (fun n ↦ |(α (n + 1) - α n) / α n| / (α (n + 1) / α n)) atTop (nhds (0 / 1)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hα_reg).div hratio one_ne_zero
  rw [zero_div] at hquot
  have heq2 :
      (fun n ↦ |(α (n + 1) - α n) / α n| / (α (n + 1) / α n)) =
        fun n ↦ |α (n + 1) - α n| / α (n + 1) := by
    ext n
    rw [abs_div, abs_of_pos (hα_pos n)]
    field_simp [(hα_pos n).ne', (hα_pos (n + 1)).ne']
  rwa [heq2] at hquot

private lemma tendsto_abs_div_next_of_seq_div {α u : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0))
    (hu_reg : Tendsto (fun n ↦ u n / α n) atTop (nhds 0)) :
    Tendsto (fun n ↦ |u n| / α (n + 1)) atTop (nhds 0) := by
  have hratio : Tendsto (fun n ↦ α (n + 1) / α n) atTop (nhds 1) := by
    have heq : (fun n ↦ α (n + 1) / α n) = fun n ↦ 1 + (α (n + 1) - α n) / α n := by
      ext n
      field_simp [(hα_pos n).ne']
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add hα_reg
  have hquot :
      Tendsto (fun n ↦ |u n / α n| / (α (n + 1) / α n)) atTop (nhds (0 / 1)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hu_reg).div hratio one_ne_zero
  rw [zero_div] at hquot
  have heq2 :
      (fun n ↦ |u n / α n| / (α (n + 1) / α n)) = fun n ↦ |u n| / α (n + 1) := by
    ext n
    rw [abs_div, abs_of_pos (hα_pos n)]
    field_simp [(hα_pos n).ne', (hα_pos (n + 1)).ne']
  rwa [heq2] at hquot

private lemma tendsto_zero_of_shifted_sq_recurrence
    {a_seq r_vp α : ℕ → ℝ} {σ R₀ C_r : ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a_seq n)
    (hσ : 0 < σ)
    (hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hα_lim : Tendsto α atTop (nhds 0))
    (hα_div : ¬ Summable α)
    (hr_bdd_le : IsBoundedUnder (· ≤ ·) atTop r_vp)
    (hr_abs : ∀ n, |r_vp n| ≤ C_r)
    (hr_limsup : Filter.limsup r_vp atTop ≤ 0)
    (hsq_rec : ∀ n,
      a_seq (n + 1) ≤
        (1 - 2 * σ * α n) * a_seq n + α n * (2 * r_vp (n + 1) + σ ^ 2 * R₀ ^ 2 * α n)) :
    Tendsto a_seq atTop (nhds 0) := by
  have h2σα_lim : Tendsto (fun n ↦ 2 * σ * α n) atTop (nhds 0) := by
    have hmul := (tendsto_const_nhds (x := 2 * σ)).mul hα_lim
    simpa only [mul_zero] using hmul
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (h2σα_lim (Iio_mem_nhds zero_lt_one))
  let a_sh : ℕ → ℝ := fun k ↦ a_seq (N₂ + k)
  let γ_sh : ℕ → ℝ := fun k ↦ 2 * σ * α (N₂ + k)
  let r_sh : ℕ → ℝ := fun k ↦
    (2 * r_vp (N₂ + k + 1) + σ ^ 2 * R₀ ^ 2 * α (N₂ + k)) / (2 * σ)
  have hr_sh_bdd_ge : IsBoundedUnder (· ≥ ·) atTop r_sh := by
    refine ⟨-(2 * C_r) / (2 * σ), Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * σ)
    have habs := hr_abs (N₂ + k + 1)
    have hprod0 : 0 ≤ σ ^ 2 * R₀ ^ 2 * α (N₂ + k) := by
      have : 0 ≤ α (N₂ + k) := (hα_mem (N₂ + k)).1.le
      positivity
    linarith [(abs_le.mp habs).1]
  have ha_sh_tendsto : Tendsto a_sh atTop (nhds 0) := by
    refine tendsto_zero_of_xu_recurrence (r := r_sh) (fun k ↦ ha_nonneg (N₂ + k))
      (fun k ↦ ⟨by have := (hα_mem (N₂ + k)).1; positivity,
        (hN₂ (N₂ + k) (Nat.le_add_right N₂ k)).le⟩)
      (fun hsum ↦ by
        have hsum' : Summable (fun k ↦ 2 * σ * α (k + N₂)) := by
          simpa only [Nat.add_comm N₂] using hsum
        exact hα_div ((summable_nat_add_iff N₂).mp
          ((summable_mul_left_iff (by positivity : 2 * σ ≠ 0)).mp hsum')))
      (by
        have h0 : (fun _ : ℕ ↦ |(0 : ℝ)|) = fun _ ↦ 0 := funext fun _ ↦ abs_zero
        rw [h0]
        exact summable_zero) ?_ ?_ fun k ↦ ?_
    · obtain ⟨B, hB⟩ := hr_bdd_le
      obtain ⟨N_b, hN_b⟩ := eventually_atTop.mp hB
      let M_r : ℝ :=
        max ((2 * max B (Finset.sup' (Finset.range (N_b + 1))
          ⟨0, Finset.mem_range.mpr (by omega)⟩ r_vp) + σ ^ 2 * R₀ ^ 2 * 1) / (2 * σ)) 0
      refine ⟨M_r, Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩⟩
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * σ))
        (le_max_left _ _)
      have hrk : r_vp (N₂ + k + 1) ≤ max B (Finset.sup' (Finset.range (N_b + 1))
          ⟨0, Finset.mem_range.mpr (by omega)⟩ r_vp) := by
        by_cases hlt : N₂ + k + 1 < N_b + 1
        · exact le_max_of_le_right (Finset.le_sup' r_vp (Finset.mem_range.mpr hlt))
        · exact le_max_of_le_left (hN_b (N₂ + k + 1) (by omega))
      have hαk : α (N₂ + k) ≤ 1 := (hα_mem (N₂ + k)).2
      have hnonneg_c : 0 ≤ σ ^ 2 * R₀ ^ 2 := by positivity
      nlinarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hδ₁ : Filter.limsup r_vp atTop < σ * ε / 2 :=
        lt_of_le_of_lt hr_limsup (by positivity)
      obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp
        (Filter.eventually_lt_of_limsup_lt hδ₁ hr_bdd_le)
      have hrem_tendsto :
          Tendsto (fun k ↦ σ ^ 2 * R₀ ^ 2 * α (k + N₂)) atTop (nhds 0) := by
        have hmul := (tendsto_const_nhds (x := σ ^ 2 * R₀ ^ 2)).mul
          (hα_lim.comp (tendsto_add_atTop_nat N₂))
        simpa only [Function.comp_apply, mul_zero] using hmul
      obtain ⟨N_α, hN_α⟩ := eventually_atTop.mp
        (hrem_tendsto (Iio_mem_nhds (by positivity : (0 : ℝ) < σ * ε)))
      refine Filter.limsup_le_of_le hr_sh_bdd_ge.isCoboundedUnder_le
        (Filter.eventually_atTop.mpr ⟨max N_r N_α, fun k hk ↦ ?_⟩)
      have hk_nr : N_r ≤ k := le_trans (le_max_left _ _) hk
      have hk_na : N_α ≤ k := le_trans (le_max_right _ _) hk
      have hrk := hN_r (N₂ + k + 1) (by omega)
      have hαk : σ ^ 2 * R₀ ^ 2 * α (k + N₂) < σ * ε := hN_α k hk_na
      rw [Nat.add_comm k N₂] at hαk
      dsimp [r_sh]
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hrec := hsq_rec (N₂ + k)
      have heq1 : N₂ + (k + 1) = N₂ + k + 1 := by omega
      have hcancel : γ_sh k * r_sh k =
          α (N₂ + k) * (2 * r_vp (N₂ + k + 1) + σ ^ 2 * R₀ ^ 2 * α (N₂ + k)) := by
        dsimp [γ_sh, r_sh]
        field_simp [hσ.ne']
      dsimp [a_sh]
      rw [heq1, hcancel]
      linarith
  have ha_sh_tendsto' : Tendsto (fun n ↦ a_seq (n + N₂)) atTop (nhds 0) := by
    have heq : (fun n ↦ a_seq (n + N₂)) = a_sh := funext fun n ↦ by
      dsimp [a_sh]; rw [Nat.add_comm]
    rwa [heq]
  exact (tendsto_add_atTop_iff_nat N₂).mp ha_sh_tendsto'

/-- **Theorem 4.1**: under standing assumptions (A1)–(A5) and parameter
conditions (i)–(iv), for every initial point `x₀ ∈ Q`, the explicit viscosity sequence
`explicitViscositySeq Q ... S A f α lam x₀` converges strongly in `H` as `n → ∞` to the unique
solution `variationalSol ...` of the variational problem `(VP)`. -/
theorem tendsto_explicitViscositySeq {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty)
    {α lam : ℕ → ℝ} (hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hlam_mem : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (2 * ν))
    (hα_lim : Tendsto α atTop (nhds 0)) (hα_div : ¬ Summable α)
    (hlam_liminf : 0 < Filter.liminf lam atTop) (hlam_limsup : Filter.limsup lam atTop < 2 * ν)
    (hα_reg : Tendsto (fun n ↦ (α (n + 1) - α n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |α (n + 1) - α n|))
    (hlam_reg : Tendsto (fun n ↦ (lam (n + 1) - lam n) / α n) atTop (nhds 0) ∨
      Summable (fun n ↦ |lam (n + 1) - lam n|))
    {x₀ : H} (hx₀ : x₀ ∈ Q) :
    Tendsto (explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀) atTop
      (nhds (variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne)) := by
  set x : ℕ → H := explicitViscositySeq Q hQ_ne hQ_cl hQ_conv S A f α lam x₀
  set z : ℕ → H := fun n ↦ projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) (x n)
  set qStar : H := variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  have hqΩ : qStar ∈ commonSolSet Q S A :=
    variationalSol_mem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  obtain ⟨hqQ, hSq, hqVI⟩ := mem_commonSolSet_iff.mp hqΩ
  have hxQ : ∀ n, x n ∈ Q :=
    explicitViscositySeq_mem hQ_ne hQ_cl hQ_conv hS_maps hf_maps
      (fun n ↦ Set.Ioc_subset_Icc_self (hα_mem n)) lam hx₀
  have hσ : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  set R₀ : ℝ := max ‖x₀ - qStar‖ (‖f qStar - qStar‖ / (1 - ρ))
  have hR₀ : 0 ≤ R₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hx_bdd : ∀ n, ‖x n - qStar‖ ≤ R₀ :=
    norm_explicitViscositySeq_sub_le hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf hα_mem hlam_mem
      hx₀ hqΩ
  set M_fq : ℝ := ρ * R₀ + ‖f qStar - qStar‖
  have hM_fq : 0 ≤ M_fq := by have := hf.1; positivity
  have hfx_bdd : ∀ n, ‖f (x n) - qStar‖ ≤ M_fq := fun n ↦ by
    calc
      ‖f (x n) - qStar‖ ≤ ‖f (x n) - f qStar‖ + ‖f qStar - qStar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ * ‖x n - qStar‖ + ‖f qStar - qStar‖ := by gcongr; exact hf.2.2 (hxQ n) hqQ
      _ ≤ M_fq := by have := hf.1; have := hx_bdd n; dsimp [M_fq]; nlinarith
  have hz_bdd : ∀ n, ‖z n - qStar‖ ≤ R₀ := fun n ↦ by
    have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) qStar = qStar := by
      rcases eq_or_lt_of_le (hlam_mem n).1 with h0 | hpos
      · symm
        refine (eq_projSet_iff hQ_ne hQ_cl hQ_conv).mpr ⟨hqQ, fun y _ ↦ ?_⟩
        simp [← h0]
      · have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hpos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
    calc
      ‖z n - qStar‖ = ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) (x n) -
          projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) qStar‖ := by rw [hq_fix]
      _ ≤ ‖x n - qStar‖ :=
          isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA (hlam_mem n).1 (hlam_mem n).2
            (hxQ n) hqQ
      _ ≤ R₀ := hx_bdd n
  have hA_lip : ∀ {u v : H}, u ∈ Q → v ∈ Q → ‖A u - A v‖ ≤ (1 / ν) * ‖u - v‖ := by
    intro u v hu hv
    have hcoco : ν * ‖A u - A v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫_ℝ := hA hu hv
    have hcs : ⟪A u - A v, u - v⟫_ℝ ≤ ‖A u - A v‖ * ‖u - v‖ := real_inner_le_norm _ _
    have hsq : ν * ‖A u - A v‖ ^ 2 ≤ ‖A u - A v‖ * ‖u - v‖ := hcoco.trans hcs
    have hmul : ν * ‖A u - A v‖ ≤ ‖u - v‖ := by
      by_cases h0 : ‖A u - A v‖ = 0
      · simp [h0, norm_nonneg]
      · have hpos : 0 < ‖A u - A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_left (by nlinarith) hpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hν]
    exact hmul
  set M_Ax : ℝ := (1 / ν) * R₀ + ‖A qStar‖
  have hAx_bdd : ∀ n, ‖A (x n)‖ ≤ M_Ax := fun n ↦ by
    calc
      ‖A (x n)‖ = ‖(A (x n) - A qStar) + A qStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (x n) - A qStar‖ + ‖A qStar‖ := norm_add_le _ _
      _ ≤ (1 / ν) * ‖x n - qStar‖ + ‖A qStar‖ := by gcongr; exact hA_lip (hxQ n) hqQ
      _ ≤ M_Ax := by
          have : 0 ≤ (1 / ν) := by positivity
          have := hx_bdd n
          dsimp [M_Ax]
          nlinarith
  set M_fSz : ℝ := M_fq + R₀
  have hM_fSz : 0 ≤ M_fSz := by positivity
  have hfSz_bdd : ∀ (n : ℕ) {μ : ℝ}, μ ∈ Set.Icc (0 : ℝ) (2 * ν) →
      ‖f (x n) - S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n))‖ ≤ M_fSz := by
    intro n μ hμ
    have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A μ qStar = qStar := by
      rcases eq_or_lt_of_le hμ.1 with h0 | hpos
      · symm
        refine (eq_projSet_iff hQ_ne hQ_cl hQ_conv).mpr ⟨hqQ, fun y _ ↦ ?_⟩
        simp [← h0]
      · have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hpos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
    have hp_le : ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n) - qStar‖ ≤ R₀ := by
      calc
        ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n) - qStar‖
          = ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n) -
              projGradientStep Q hQ_ne hQ_cl hQ_conv A μ qStar‖ := by rw [hq_fix]
        _ ≤ ‖x n - qStar‖ :=
            isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hμ.1 hμ.2 (hxQ n) hqQ
        _ ≤ R₀ := hx_bdd n
    have hS_le : ‖S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n)) - qStar‖ ≤ R₀ := by
      rw [← hSq]
      exact (hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ (x n)) hqQ).trans hp_le
    calc
      ‖f (x n) - S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n))‖
        ≤ ‖f (x n) - qStar‖ + ‖qStar - S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖f (x n) - qStar‖ + ‖S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ (x n)) - qStar‖ := by
          rw [norm_sub_rev qStar _]
      _ ≤ M_fq + R₀ := add_le_add (hfx_bdd n) hS_le
  set M_step : ℝ := max M_fSz M_Ax
  have hM_step : 0 ≤ M_step := le_trans hM_fSz (le_max_left _ _)
  have hdx_rec : ∀ n : ℕ,
      ‖x (n + 2) - x (n + 1)‖ ≤
        (1 - (1 - ρ) * α (n + 1)) * ‖x (n + 1) - x n‖ +
          M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := fun n ↦ by
    have hsplit :
        x (n + 2) - x (n + 1) =
          (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x (n + 1)) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x n)) +
          (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x n) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n)) := by
      change viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x (n + 1)) -
          viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) = _
      abel
    have h1 := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
      (Set.Ioc_subset_Icc_self (hα_mem (n + 1))) (hlam_mem (n + 1)) (hxQ (n + 1)) (hxQ n)
    have h2 := norm_viscosityOp_params_sub_le hQ_ne hQ_cl hQ_conv (A := A) (f := f) hS
      (Set.Ioc_subset_Icc_self (hα_mem n)) (α (n + 1)) (lam n) (lam (n + 1)) (x n)
    have h3 : |α (n + 1) - α n| *
          ‖f (x n) - S (projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam (n + 1)) (x n))‖ +
        |lam (n + 1) - lam n| * ‖A (x n)‖ ≤
        M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := by
      have hb1 := hfSz_bdd n (hlam_mem (n + 1))
      have hb2 := hAx_bdd n
      have hm1 : M_fSz ≤ M_step := le_max_left _ _
      have hm2 : M_Ax ≤ M_step := le_max_right _ _
      nlinarith [abs_nonneg (α (n + 1) - α n), abs_nonneg (lam (n + 1) - lam n)]
    calc
      ‖x (n + 2) - x (n + 1)‖
        ≤ ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x (n + 1)) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x n)‖ +
            ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α (n + 1)) (lam (n + 1)) (x n) -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (1 - (1 - ρ) * α (n + 1)) * ‖x (n + 1) - x n‖ +
            M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := by linarith
  have hdx_tendsto : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (nhds 0) := by
    let γ : ℕ → ℝ := fun n ↦ (1 - ρ) * α (n + 1)
    have hγ_mem : ∀ n, γ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      refine ⟨mul_nonneg hσ.le (hα_mem (n + 1)).1.le, ?_⟩
      have h1 : 1 - ρ ≤ 1 := by linarith [hf.1]
      have h2 : α (n + 1) ≤ 1 := (hα_mem (n + 1)).2
      nlinarith [(hα_mem (n + 1)).1]
    have hγ_div : ¬ Summable γ := by
      intro hsum
      have hsum1 : Summable (fun n ↦ α (n + 1)) :=
        (summable_mul_left_iff hσ.ne').mp hsum
      exact hα_div ((summable_nat_add_iff 1).mp hsum1)
    have hex_split : ∃ (r δ : ℕ → ℝ),
        Summable (fun n ↦ |δ n|) ∧
        Tendsto r atTop (nhds 0) ∧
        ∀ n, M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) ≤ γ n * r n + δ n := by
      rcases hα_reg with hα_lim_reg | hα_sum_reg
      · rcases hlam_reg with hlam_lim_reg | hlam_sum_reg
        · refine ⟨fun n ↦ (M_step / (1 - ρ)) *
              (|α (n + 1) - α n| / α (n + 1) + |lam (n + 1) - lam n| / α (n + 1)),
            fun _ ↦ 0, by simp, ?_, fun n ↦ ?_⟩
          · have h1 := tendsto_abs_div_next_of_tendsto_div (fun k ↦ (hα_mem k).1) hα_lim_reg
            have h2 := tendsto_abs_div_next_of_seq_div (fun k ↦ (hα_mem k).1) hα_lim_reg
              hlam_lim_reg
            simpa using tendsto_const_nhds.mul (h1.add h2)
          · dsimp [γ]
            have hα1 : α (n + 1) ≠ 0 := (hα_mem (n + 1)).1.ne'
            have heq :
                (1 - ρ) * α (n + 1) * ((M_step / (1 - ρ)) *
                  (|α (n + 1) - α n| / α (n + 1) + |lam (n + 1) - lam n| / α (n + 1))) + 0 =
                M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := by
              simp only [add_zero]
              field_simp [hσ.ne', hα1]
            linarith
        · refine ⟨fun n ↦ (M_step / (1 - ρ)) * (|α (n + 1) - α n| / α (n + 1)),
            fun n ↦ M_step * |lam (n + 1) - lam n|, ?_, ?_, fun n ↦ ?_⟩
          · have habs : (fun n ↦ abs (M_step * |lam (n + 1) - lam n|)) =
                fun n ↦ M_step * |lam (n + 1) - lam n| := by
              ext n; rw [abs_of_nonneg (mul_nonneg hM_step (abs_nonneg _))]
            rw [habs]
            exact hlam_sum_reg.mul_left M_step
          · have h1 := tendsto_abs_div_next_of_tendsto_div (fun k ↦ (hα_mem k).1) hα_lim_reg
            simpa using tendsto_const_nhds.mul h1
          · dsimp [γ]
            have hα1 : α (n + 1) ≠ 0 := (hα_mem (n + 1)).1.ne'
            have heq :
                (1 - ρ) * α (n + 1) * ((M_step / (1 - ρ)) * (|α (n + 1) - α n| / α (n + 1))) +
                  M_step * |lam (n + 1) - lam n| =
                M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := by
              field_simp [hσ.ne', hα1]
            linarith
      · rcases hlam_reg with hlam_lim_reg | hlam_sum_reg
        · let v : ℕ → ℝ := fun n ↦ |lam (n + 1) - lam n| / α n
          have hv_tendsto : Tendsto v atTop (nhds 0) := by
            have heq : v = fun n ↦ |(lam (n + 1) - lam n) / α n| := by
              ext n; dsimp [v]; rw [abs_div, abs_of_pos (hα_mem n).1]
            rw [heq]
            exact tendsto_zero_iff_norm_tendsto_zero.mp hlam_lim_reg
          obtain ⟨M_v, hM_v⟩ := Metric.tendsto_atTop.mp hv_tendsto 1 zero_lt_one
          let C_v : ℝ :=
            max 1 (Finset.sup' (Finset.range (M_v + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩ v)
          have hC_v : ∀ n, v n ≤ C_v := fun n ↦ by
            by_cases hn : n < M_v + 1
            · exact le_trans (Finset.le_sup' v (Finset.mem_range.mpr hn)) (le_max_right _ _)
            · have hd := hM_v n (by omega)
              rw [Real.dist_eq, sub_zero, abs_lt] at hd
              exact le_trans hd.2.le (le_max_left _ _)
          refine ⟨fun n ↦ (M_step / (1 - ρ)) * v n,
            fun n ↦ M_step * (1 + C_v) * |α (n + 1) - α n|, ?_, ?_, fun n ↦ ?_⟩
          · have hnonneg : 0 ≤ M_step * (1 + C_v) := by
              have : 0 ≤ C_v := le_trans zero_le_one (le_max_left _ _)
              positivity
            have habs : (fun n ↦ abs (M_step * (1 + C_v) * |α (n + 1) - α n|)) =
                fun n ↦ M_step * (1 + C_v) * |α (n + 1) - α n| := by
              ext n; rw [abs_of_nonneg (mul_nonneg hnonneg (abs_nonneg _))]
            rw [habs]
            exact hα_sum_reg.mul_left _
          · simpa using tendsto_const_nhds.mul hv_tendsto
          · have hα_le : α n ≤ α (n + 1) + |α (n + 1) - α n| := by
              linarith [neg_le_abs (α (n + 1) - α n)]
            have hv0 : 0 ≤ v n := div_nonneg (abs_nonneg _) (hα_mem n).1.le
            have hlam_eq : |lam (n + 1) - lam n| = v n * α n := by
              dsimp [v]; exact (div_mul_cancel₀ _ (hα_mem n).1.ne').symm
            have hlam_bound :
                |lam (n + 1) - lam n| ≤ α (n + 1) * v n + C_v * |α (n + 1) - α n| := by
              calc
                |lam (n + 1) - lam n| = v n * α n := hlam_eq
                _ ≤ v n * (α (n + 1) + |α (n + 1) - α n|) :=
                    mul_le_mul_of_nonneg_left hα_le hv0
                _ = α (n + 1) * v n + v n * |α (n + 1) - α n| := by ring
                _ ≤ α (n + 1) * v n + C_v * |α (n + 1) - α n| := by
                    gcongr
                    exact hC_v n
            dsimp [γ]
            have hcancel : (1 - ρ) * α (n + 1) * ((M_step / (1 - ρ)) * v n) =
                M_step * (α (n + 1) * v n) := by
              field_simp [hσ.ne']
            nlinarith
        · refine ⟨fun _ ↦ 0,
            fun n ↦ M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|), ?_,
            tendsto_const_nhds, fun n ↦ by simp⟩
          have habs :
              (fun n ↦ abs (M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|))) =
                fun n ↦ M_step * (|α (n + 1) - α n| + |lam (n + 1) - lam n|) := by
            ext n
            exact abs_of_nonneg (mul_nonneg hM_step (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          rw [habs]
          exact (hα_sum_reg.add hlam_sum_reg).mul_left M_step
    obtain ⟨r, δ, hδ_sum, hr_tendsto, hsplit_bound⟩ := hex_split
    refine tendsto_zero_of_xu_recurrence (fun _ ↦ norm_nonneg _) hγ_mem hγ_div hδ_sum
      hr_tendsto.isBoundedUnder_le (le_of_eq hr_tendsto.limsup_eq) fun n ↦ ?_
    exact (hdx_rec n).trans (by linarith [hsplit_bound n])
  set a : ℝ := Filter.liminf lam atTop / 2
  set b : ℝ := (Filter.limsup lam atTop + 2 * ν) / 2
  have ha : 0 < a := half_pos hlam_liminf
  have hb : b < 2 * ν := by change (Filter.limsup lam atTop + 2 * ν) / 2 < 2 * ν; linarith
  have hlam_bdd_ge : IsBoundedUnder (· ≥ ·) atTop lam :=
    ⟨0, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ (hlam_mem n).1⟩⟩
  have hlam_bdd_le : IsBoundedUnder (· ≤ ·) atTop lam :=
    ⟨2 * ν, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ (hlam_mem n).2⟩⟩
  have hlam_ev : ∀ᶠ n in atTop, lam n ∈ Set.Icc a b := by
    have ha_lt : a < Filter.liminf lam atTop := by
      change Filter.liminf lam atTop / 2 < Filter.liminf lam atTop
      linarith
    have hb_gt : Filter.limsup lam atTop < b := by
      change Filter.limsup lam atTop < (Filter.limsup lam atTop + 2 * ν) / 2
      linarith
    have h1 := Filter.eventually_lt_of_lt_liminf ha_lt hlam_bdd_ge
    have h2 := Filter.eventually_lt_of_limsup_lt hb_gt hlam_bdd_le
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  set c_step : ℝ := a * (2 * ν - b)
  have hc_step : 0 < c_step := mul_pos ha (sub_pos.mpr hb)
  have hN_bound : ∀ n,
      ‖x (n + 1) - qStar‖ ^ 2 ≤ α n * M_fq ^ 2 + ‖z n - qStar‖ ^ 2 := fun n ↦ by
    have hα_icc : α n ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (hα_mem n)
    have hsucc : x (n + 1) = α n • f (x n) + (1 - α n) • S (z n) := rfl
    have hsplit : x (n + 1) - qStar = α n • (f (x n) - qStar) + (1 - α n) • (S (z n) - qStar) := by
      calc
        x (n + 1) - qStar =
            (α n • f (x n) + (1 - α n) • S (z n)) - (α n + (1 - α n)) • qStar := by
          conv_lhs => rw [hsucc]
          rw [add_sub_cancel, one_smul]
        _ = α n • (f (x n) - qStar) + (1 - α n) • (S (z n) - qStar) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    have hS_le : ‖S (z n) - qStar‖ ≤ ‖z n - qStar‖ := by
      conv_lhs => rw [← hSq]
      exact hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A (lam n) (x n)) hqQ
    have hS_sq : ‖S (z n) - qStar‖ ^ 2 ≤ ‖z n - qStar‖ ^ 2 := by
      nlinarith [norm_nonneg (S (z n) - qStar)]
    have hfx_sq : ‖f (x n) - qStar‖ ^ 2 ≤ M_fq ^ 2 := by
      have := hfx_bdd n
      nlinarith [norm_nonneg (f (x n) - qStar)]
    have h1a_le : 1 - α n ≤ 1 := by linarith [(hα_mem n).1]
    have h1a_nonneg : 0 ≤ 1 - α n := sub_nonneg.mpr (hα_mem n).2
    calc
      ‖x (n + 1) - qStar‖ ^ 2
        ≤ α n * ‖f (x n) - qStar‖ ^ 2 + (1 - α n) * ‖S (z n) - qStar‖ ^ 2 := by
          rw [hsplit]; exact norm_convexComb_sq_le_exp hα_icc _ _
      _ ≤ α n * M_fq ^ 2 + 1 * ‖z n - qStar‖ ^ 2 := by nlinarith [(hα_mem n).1]
      _ = α n * M_fq ^ 2 + ‖z n - qStar‖ ^ 2 := by ring
  have hnorm_sq_diff : ∀ n,
      ‖x n - qStar‖ ^ 2 - ‖x (n + 1) - qStar‖ ^ 2 ≤ (2 * R₀) * ‖x (n + 1) - x n‖ := fun n ↦ by
    have htri : ‖x n - qStar‖ - ‖x (n + 1) - qStar‖ ≤ ‖x (n + 1) - x n‖ := by
      calc
        ‖x n - qStar‖ - ‖x (n + 1) - qStar‖ ≤ ‖(x n - qStar) - (x (n + 1) - qStar)‖ :=
          norm_sub_norm_le _ _
        _ = ‖x (n + 1) - x n‖ := by
          have : (x n - qStar) - (x (n + 1) - qStar) = -(x (n + 1) - x n) := by abel
          rw [this, norm_neg]
    have hsum_le : ‖x n - qStar‖ + ‖x (n + 1) - qStar‖ ≤ 2 * R₀ := by
      linarith [hx_bdd n, hx_bdd (n + 1)]
    calc
      ‖x n - qStar‖ ^ 2 - ‖x (n + 1) - qStar‖ ^ 2
        = (‖x n - qStar‖ - ‖x (n + 1) - qStar‖) * (‖x n - qStar‖ + ‖x (n + 1) - qStar‖) := by ring
      _ ≤ ‖x (n + 1) - x n‖ * (‖x n - qStar‖ + ‖x (n + 1) - qStar‖) :=
          mul_le_mul_of_nonneg_right htri (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖x (n + 1) - x n‖ * (2 * R₀) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = (2 * R₀) * ‖x (n + 1) - x n‖ := by ring
  have hAx_tendsto : Tendsto (fun n ↦ ‖A (x n) - A qStar‖) atTop (nhds 0) := by
    have hsq_le : ∀ᶠ n in atTop,
        ‖A (x n) - A qStar‖ ^ 2 ≤
          (α n * M_fq ^ 2 + (2 * R₀) * ‖x (n + 1) - x n‖) / c_step := by
      filter_upwards [hlam_ev] with n hn
      have hlam_pos : 0 < lam n := lt_of_lt_of_le ha hn.1
      have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) qStar = qStar := by
        have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam_pos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
      have hz_le : ‖z n - qStar‖ ≤ ‖(x n - lam n • A (x n)) - (qStar - lam n • A qStar)‖ := by
        calc
          ‖z n - qStar‖ = ‖projSet Q hQ_ne hQ_cl hQ_conv (x n - lam n • A (x n)) -
              projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam n • A qStar)‖ := by
            conv_lhs => rw [← hq_fix]
            rfl
          _ ≤ ‖(x n - lam n • A (x n)) - (qStar - lam n • A qStar)‖ :=
            norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
      have hz_sq : ‖z n - qStar‖ ^ 2 ≤
          ‖(x n - lam n • A (x n)) - (qStar - lam n • A qStar)‖ ^ 2 := by
        nlinarith [norm_nonneg (z n - qStar)]
      have hcoco := norm_sub_smul_sq_le_of_cocoercive hA hlam_pos.le (hxQ n) hqQ
      have hN := hN_bound n
      have hprod : c_step ≤ lam n * (2 * ν - lam n) := by
        have h1 : a ≤ lam n := hn.1
        have h2 : 2 * ν - b ≤ 2 * ν - lam n := by linarith [hn.2]
        have h3 : 0 ≤ 2 * ν - b := by linarith
        dsimp [c_step]
        nlinarith
      have h1 : c_step * ‖A (x n) - A qStar‖ ^ 2 ≤
          α n * M_fq ^ 2 + (‖x n - qStar‖ ^ 2 - ‖x (n + 1) - qStar‖ ^ 2) := by
        nlinarith [sq_nonneg ‖A (x n) - A qStar‖]
      rw [le_div_iff₀ hc_step]
      linarith [hnorm_sq_diff n]
    have hrhs :
        Tendsto (fun n ↦ (α n * M_fq ^ 2 + (2 * R₀) * ‖x (n + 1) - x n‖) / c_step)
          atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ α n * M_fq ^ 2) atTop (nhds 0) := by
        simpa using hα_lim.mul tendsto_const_nhds
      have h2 : Tendsto (fun n ↦ (2 * R₀) * ‖x (n + 1) - x n‖) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hdx_tendsto
      simpa using (h1.add h2).div_const c_step
    have hsq_tendsto : Tendsto (fun n ↦ ‖A (x n) - A qStar‖ ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt
  have hxz_tendsto : Tendsto (fun n ↦ ‖x n - z n‖) atTop (nhds 0) := by
    have hsq_le : ∀ᶠ n in atTop,
        ‖x n - z n‖ ^ 2 ≤
          α n * M_fq ^ 2 + (2 * R₀) * ‖x (n + 1) - x n‖ + 2 * b * R₀ * ‖A (x n) - A qStar‖ := by
      filter_upwards [hlam_ev] with n hn
      have hlam_pos : 0 < lam n := lt_of_lt_of_le ha hn.1
      have hlam_b : lam n ≤ b := hn.2
      have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam n) qStar = qStar := by
        have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam_pos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
      have hfirm :
          ‖z n - qStar‖ ^ 2 ≤
            ⟪z n - qStar, (x n - lam n • A (x n)) - (qStar - lam n • A qStar)⟫_ℝ := by
        calc
          ‖z n - qStar‖ ^ 2 = ‖projSet Q hQ_ne hQ_cl hQ_conv (x n - lam n • A (x n)) -
              projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam n • A qStar)‖ ^ 2 := by
            conv_lhs => rw [← hq_fix]
            rfl
          _ ≤ ⟪projSet Q hQ_ne hQ_cl hQ_conv (x n - lam n • A (x n)) -
                projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam n • A qStar),
              (x n - lam n • A (x n)) - (qStar - lam n • A qStar)⟫_ℝ :=
            norm_projSet_sub_sq_le_inner Q hQ_ne hQ_cl hQ_conv _ _
          _ = ⟪z n - qStar, (x n - lam n • A (x n)) - (qStar - lam n • A qStar)⟫_ℝ := by
            congr 1
            exact congrArg₂ _ rfl hq_fix
      have hdiff :
          (x n - lam n • A (x n)) - (qStar - lam n • A qStar) =
            (x n - qStar) - lam n • (A (x n) - A qStar) := by
        rw [smul_sub]; abel
      rw [hdiff, inner_sub_right, inner_smul_right] at hfirm
      have hcs :
          -⟪z n - qStar, A (x n) - A qStar⟫_ℝ ≤ ‖z n - qStar‖ * ‖A (x n) - A qStar‖ := by
        rw [← inner_neg_left, neg_sub]
        calc
          ⟪qStar - z n, A (x n) - A qStar⟫_ℝ ≤ ‖qStar - z n‖ * ‖A (x n) - A qStar‖ :=
            real_inner_le_norm _ _
          _ = ‖z n - qStar‖ * ‖A (x n) - A qStar‖ := by rw [norm_sub_rev]
      have hzB := hz_bdd n
      have hcs_mul :
          lam n * (-⟪z n - qStar, A (x n) - A qStar⟫_ℝ) ≤
            b * R₀ * ‖A (x n) - A qStar‖ := by
        have h1 : lam n * (-⟪z n - qStar, A (x n) - A qStar⟫_ℝ) ≤
            lam n * (‖z n - qStar‖ * ‖A (x n) - A qStar‖) :=
          mul_le_mul_of_nonneg_left hcs hlam_pos.le
        have h2 : lam n * (‖z n - qStar‖ * ‖A (x n) - A qStar‖) ≤
            b * (R₀ * ‖A (x n) - A qStar‖) := by
          gcongr
          exact ((ha.trans_le hn.1).trans_le hn.2).le
        linarith
      have hpol :
          2 * ⟪z n - qStar, x n - qStar⟫_ℝ =
            ‖z n - qStar‖ ^ 2 + ‖x n - qStar‖ ^ 2 - ‖x n - z n‖ ^ 2 := by
        have hxz : x n - z n = (x n - qStar) - (z n - qStar) := by abel
        rw [hxz, norm_sub_sq_real (x n - qStar) (z n - qStar),
          real_inner_comm (x n - qStar) (z n - qStar)]
        ring
      have hN := hN_bound n
      have hd := hnorm_sq_diff n
      linarith
    have hrhs :
        Tendsto
          (fun n ↦ α n * M_fq ^ 2 + (2 * R₀) * ‖x (n + 1) - x n‖ + 2 * b * R₀ * ‖A (x n) - A qStar‖)
          atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ α n * M_fq ^ 2) atTop (nhds 0) := by
        simpa using hα_lim.mul tendsto_const_nhds
      have h2 : Tendsto (fun n ↦ (2 * R₀) * ‖x (n + 1) - x n‖) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hdx_tendsto
      have h3 : Tendsto (fun n ↦ 2 * b * R₀ * ‖A (x n) - A qStar‖) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hAx_tendsto
      simpa using (h1.add h2).add h3
    have hsq_tendsto : Tendsto (fun n ↦ ‖x n - z n‖ ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ sq_nonneg _⟩) hsq_le
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt
  have hxS_tendsto : Tendsto (fun n ↦ ‖x n - S (x n)‖) atTop (nhds 0) := by
    have hle : ∀ n, ‖x n - S (x n)‖ ≤
        ‖x (n + 1) - x n‖ + α n * M_fSz + ‖x n - z n‖ := fun n ↦ by
      have hsucc : x (n + 1) = α n • f (x n) + (1 - α n) • S (z n) := rfl
      have hsplit : x n - S (x n) =
          (x n - x (n + 1)) + α n • (f (x n) - S (z n)) + (S (z n) - S (x n)) := by
        have h1 : x (n + 1) - S (z n) = α n • (f (x n) - S (z n)) := by
          calc
            x (n + 1) - S (z n) =
                (α n • f (x n) + (1 - α n) • S (z n)) - (α n + (1 - α n)) • S (z n) := by
              conv_lhs => rw [hsucc]
              rw [add_sub_cancel, one_smul]
            _ = α n • (f (x n) - S (z n)) := by
              rw [add_smul, smul_sub]
              abel
        calc
          x n - S (x n) = (x n - x (n + 1)) + (x (n + 1) - S (z n)) + (S (z n) - S (x n)) := by
            abel
          _ = (x n - x (n + 1)) + α n • (f (x n) - S (z n)) + (S (z n) - S (x n)) := by rw [h1]
      have hfSz : ‖f (x n) - S (z n)‖ ≤ M_fSz := hfSz_bdd n (hlam_mem n)
      have hS_xz : ‖S (z n) - S (x n)‖ ≤ ‖x n - z n‖ := by
        rw [norm_sub_rev (x n) (z n)]
        exact hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A (lam n) (x n)) (hxQ n)
      calc
        ‖x n - S (x n)‖
          ≤ ‖(x n - x (n + 1)) + α n • (f (x n) - S (z n))‖ + ‖S (z n) - S (x n)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖x n - x (n + 1)‖ + ‖α n • (f (x n) - S (z n))‖ + ‖S (z n) - S (x n)‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖x (n + 1) - x n‖ + α n * ‖f (x n) - S (z n)‖ + ‖S (z n) - S (x n)‖ := by
            rw [norm_sub_rev (x n) (x (n + 1)), norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (hα_mem n).1.le]
        _ ≤ ‖x (n + 1) - x n‖ + α n * M_fSz + ‖x n - z n‖ := by
            gcongr
            exact (hα_mem n).1.le
    have hrhs : Tendsto (fun n ↦ ‖x (n + 1) - x n‖ + α n * M_fSz + ‖x n - z n‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ α n * M_fSz) atTop (nhds 0) := by
        simpa using hα_lim.mul tendsto_const_nhds
      simpa using (hdx_tendsto.add h1).add hxz_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hle n⟩)
  let r_vp : ℕ → ℝ := fun n ↦ ⟪f qStar - qStar, x n - qStar⟫_ℝ
  have hr_vp_bdd_le : IsBoundedUnder (· ≤ ·) atTop r_vp := by
    refine ⟨‖f qStar - qStar‖ * R₀, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hx_bdd n) (norm_nonneg _))
  have hr_vp_bdd_ge : IsBoundedUnder (· ≥ ·) atTop r_vp := by
    refine ⟨-(‖f qStar - qStar‖ * R₀), Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    have habs : |⟪f qStar - qStar, x n - qStar⟫_ℝ| ≤ ‖f qStar - qStar‖ * R₀ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hx_bdd n) (norm_nonneg _))
    exact (abs_le.mp habs).1
  have hr_vp_limsup : Filter.limsup r_vp atTop ≤ 0 := by
    by_contra! hpos
    set L : ℝ := Filter.limsup r_vp atTop
    have hfreq : ∃ᶠ n in atTop, L / 2 < r_vp n :=
      Filter.frequently_lt_of_lt_limsup hr_vp_bdd_ge.isCoboundedUnder_le (by dsimp [L]; linarith)
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlam_ev
    let u : ℕ → ℕ := fun k ↦ φ (k + N₀)
    have hu_ge : ∀ k, N₀ ≤ u k := fun k ↦
      le_trans (Nat.le_add_left N₀ k) (hφ_mono.id_le (k + N₀))
    have hu_mono : StrictMono u := fun i j hij ↦ hφ_mono (by omega)
    have hcomp_ball : IsCompact (toWeakSpace ℝ H '' Metric.closedBall qStar R₀) :=
      InnerProductSpace.isCompact_toWeakSpace_closedBall qStar R₀
    have hseq_comp := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp_ball
    obtain ⟨-, ⟨xInf, -, rfl⟩, ψ₁, hψ₁_mono, hψ₁_weak⟩ :=
      hseq_comp (x := fun k ↦ toWeakSpace ℝ H (x (u k))) fun k ↦
        mem_image_of_mem _ (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_bdd (u k)))
    obtain ⟨lamStar, hlamStar_mem, ψ₂, hψ₂_mono, hψ₂_lam⟩ :=
      isCompact_Icc.tendsto_subseq (fun m ↦ hN₀ (u (ψ₁ m)) (hu_ge (ψ₁ m)))
    let w : ℕ → ℕ := fun m ↦ u (ψ₁ (ψ₂ m))
    have hw_mono : StrictMono w := hu_mono.comp (hψ₁_mono.comp hψ₂_mono)
    have hw_weak :
        Tendsto (fun m ↦ toWeakSpace ℝ H (x (w m))) atTop (nhds (toWeakSpace ℝ H xInf)) :=
      hψ₁_weak.comp hψ₂_mono.tendsto_atTop
    have hxInf_Q : xInf ∈ Q :=
      hQ_conv.mem_of_tendsto_weak hQ_cl (fun m ↦ hxQ (w m)) hw_weak
    have hxInf_S : xInf ∈ fixedPointsOn Q S :=
      mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero hQ_cl hQ_conv hS
        (fun m ↦ hxQ (w m)) hw_weak
        (tendsto_zero_iff_norm_tendsto_zero.mpr (hxS_tendsto.comp hw_mono.tendsto_atTop))
    have hxInf_VI : xInf ∈ viSolSet Q A := by
      have hlamStar_pos : 0 < lamStar := lt_of_lt_of_le ha hlamStar_mem.1
      have hlamStar_icc : lamStar ∈ Set.Icc (0 : ℝ) (2 * ν) :=
        ⟨hlamStar_pos.le, le_trans hlamStar_mem.2 hb.le⟩
      rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlamStar_pos]
      refine mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero hQ_cl hQ_conv
        (isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hlamStar_icc.1 hlamStar_icc.2)
        (fun m ↦ hxQ (w m)) hw_weak ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ m, ‖x (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ ≤
          ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax := fun m ↦ by
        have h1 :
            ‖z (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ ≤
              |lam (w m) - lamStar| * M_Ax := by
          calc
            ‖projSet Q hQ_ne hQ_cl hQ_conv (x (w m) - lam (w m) • A (x (w m))) -
                projSet Q hQ_ne hQ_cl hQ_conv (x (w m) - lamStar • A (x (w m)))‖
              ≤ ‖(x (w m) - lam (w m) • A (x (w m))) - (x (w m) - lamStar • A (x (w m)))‖ :=
                norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
            _ = ‖(lamStar - lam (w m)) • A (x (w m))‖ := by congr 1; rw [sub_smul]; abel
            _ = |lam (w m) - lamStar| * ‖A (x (w m))‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
            _ ≤ |lam (w m) - lamStar| * M_Ax :=
                mul_le_mul_of_nonneg_left (hAx_bdd (w m)) (abs_nonneg _)
        calc
          ‖x (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖
            ≤ ‖x (w m) - z (w m)‖ +
                ‖z (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax := by linarith
      have hrhs : Tendsto (fun m ↦ ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax)
          atTop (nhds 0) := by
        have h1 := hxz_tendsto.comp hw_mono.tendsto_atTop
        have h2 : Tendsto (fun m ↦ |lam (w m) - lamStar| * M_Ax) atTop (nhds 0) := by
          have hsub : Tendsto (fun m ↦ lam (w m) - lamStar) atTop (nhds 0) := by
            simpa [w, sub_self] using hψ₂_lam.sub (tendsto_const_nhds (x := lamStar))
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsub).mul tendsto_const_nhds
        simpa using h1.add h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hle)
    have hvp : ⟪f qStar - qStar, xInf - qStar⟫_ℝ ≤ 0 :=
      variationalSol_spec hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne ⟨hxInf_S, hxInf_VI⟩
    have hinner_tendsto :
        Tendsto (fun m ↦ r_vp (w m)) atTop (nhds ⟪f qStar - qStar, xInf - qStar⟫_ℝ) := by
      have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
        (InnerProductSpace.toDual ℝ H (f qStar - qStar))
      simp only [InnerProductSpace.toDual_apply_apply] at hev
      have hsub := hev.sub (tendsto_const_nhds (x := ⟪f qStar - qStar, qStar⟫_ℝ))
      simpa only [r_vp, inner_sub_right] using hsub
    have hlim_ge : L / 2 ≤ ⟪f qStar - qStar, xInf - qStar⟫_ℝ :=
      ge_of_tendsto hinner_tendsto (Eventually.of_forall fun m ↦ (hφ_gt (ψ₁ (ψ₂ m) + N₀)).le)
    linarith
  have hsq_rec : ∀ n,
      ‖x (n + 1) - qStar‖ ^ 2 ≤
        (1 - 2 * (1 - ρ) * α n) * ‖x n - qStar‖ ^ 2 +
          α n * (2 * r_vp (n + 1) + (1 - ρ) ^ 2 * R₀ ^ 2 * α n) := fun n ↦ by
    have hlam_n := hlam_mem n
    have hqeq := viscosityOp_eq_of_mem_commonSolSet_of_nonneg hQ_ne hQ_cl hQ_conv (f := f) hqΩ (α n)
      hlam_n.1
    have hsplit :
        x (n + 1) - qStar =
          (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) qStar) +
          α n • (f qStar - qStar) := by
      change viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) - qStar = _
      rw [hqeq, smul_sub, sub_smul, one_smul]
      abel
    have hcontr := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
      (Set.Ioc_subset_Icc_self (hα_mem n)) hlam_n (hxQ n) hqQ
    have hcontr_sq :
        ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) qStar‖ ^ 2 ≤
          (1 - (1 - ρ) * α n) ^ 2 * ‖x n - qStar‖ ^ 2 := by
      have h0 := viscosityContractionCoeff_nonneg hf (hα_mem n)
      nlinarith [norm_nonneg (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) qStar)]
    have hstep := norm_add_sq_le_add_two_inner_exp
      (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) (x n) -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (α n) (lam n) qStar)
      (α n • (f qStar - qStar))
    rw [← hsplit, inner_smul_left] at hstep
    simp only [conj_trivial] at hstep
    have hR_sq : ‖x n - qStar‖ ^ 2 ≤ R₀ ^ 2 := by
      have := hx_bdd n
      nlinarith [norm_nonneg (x n - qStar)]
    have hsq_exp :
        (1 - (1 - ρ) * α n) ^ 2 * ‖x n - qStar‖ ^ 2 =
          (1 - 2 * (1 - ρ) * α n) * ‖x n - qStar‖ ^ 2 +
            (1 - ρ) ^ 2 * α n ^ 2 * ‖x n - qStar‖ ^ 2 := by ring
    have hcoeff : 0 ≤ (1 - ρ) ^ 2 * α n ^ 2 := by positivity
    have h1 : (1 - ρ) ^ 2 * α n ^ 2 * ‖x n - qStar‖ ^ 2 ≤
        α n * ((1 - ρ) ^ 2 * R₀ ^ 2 * α n) := by
      have : (1 - ρ) ^ 2 * α n ^ 2 * R₀ ^ 2 = α n * ((1 - ρ) ^ 2 * R₀ ^ 2 * α n) := by ring
      nlinarith
    have h2 : 2 * α n * ⟪f qStar - qStar, x (n + 1) - qStar⟫_ℝ = α n * (2 * r_vp (n + 1)) := by
      dsimp [r_vp]; ring
    linarith
  have hsq_tendsto : Tendsto (fun n ↦ ‖x n - qStar‖ ^ 2) atTop (nhds 0) :=
    tendsto_zero_of_shifted_sq_recurrence (fun _ ↦ sq_nonneg _) hσ hα_mem hα_lim hα_div
      hr_vp_bdd_le
      (fun n ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hx_bdd n) (norm_nonneg _)))
      hr_vp_limsup hsq_rec
  have hnorm_tendsto : Tendsto (fun n ↦ ‖x n - qStar‖) atTop (nhds 0) := by
    have heq : (fun n ↦ ‖x n - qStar‖) = fun n ↦ Real.sqrt (‖x n - qStar‖ ^ 2) :=
      funext fun n ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    simpa only [Real.sqrt_zero] using hsq_tendsto.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

end ExplicitViscosity

end Papers.arxiv_2209_10202
