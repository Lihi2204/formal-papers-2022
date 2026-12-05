module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
public import Papers.arxiv_2206_09095.ConeProfile
public import Papers.arxiv_2206_09095.MongeAmpereWitness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.OrderClosed

/-!
# Harmonic-Mean Hessian Quotient Counterexample for Lemma 2.3

Constructs the harmonic-mean Hessian quotient operator `(f, Γ) = (σ_n / σ_{n-1}, Γ_n)` on the
positive orthant `Γ_n = {λ ∈ ℝⁿ | ∀ j, λ_j > 0}` and verifies under standard Lean axioms that it
satisfies `IsEllipticHessianOperator`, `NonDegenerateCone`, and `HasUnitDiagonalValue` with
`c_* = n` and threshold `γ₀ = n - 1 > 0` for all `2 ≤ n`.

Consequently, for every `α ∈ (0, n - 1)` (in particular `α = 1 / 2`), there is no radial ODE
solution `W` on `[1, ∞)` with `W(1) = α` and `W(r) > γ₀` for `r > 1`, showing that the literal
hypothesis `α > 0` in Lemma 2.3 requires the stronger condition `α > γ₀`.

## Main declarations

- `Papers.arxiv_2206_09095.harmonicQuotientOp`: the harmonic-mean operator
  `λ ↦ (∑ j, λ_j⁻¹)⁻¹` on `Γ_n` extended by `0` outside `Γ_n`.
- `Papers.arxiv_2206_09095.isEllipticHessianOperator_harmonicQuotientOp`: `(Γ_n, σ_n / σ_{n-1})`
  satisfies `IsEllipticHessianOperator` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.hasUnitDiagonalValue_harmonicQuotientOp`: normalization `c_* = n`.
- `Papers.arxiv_2206_09095.sliceThreshold_harmonicQuotientOp`: exact threshold `γ₀ = n - 1`
  for `2 ≤ n`.
- `Papers.arxiv_2206_09095.not_exists_isRadialOdeSol_of_lt`: non-existence of `IsRadialOdeSol`
  whenever `α < γ₀`.
- `Papers.arxiv_2206_09095.harmonicQuotientOp_no_radialOdeSol_of_pos_lt`: family of
  counterexamples for `0 < α < n - 1`.
- `Papers.arxiv_2206_09095.harmonicQuotientOp_counterexample_half`: explicit counterexample
  witness at `α = 1 / 2` for every `2 ≤ n`.

## Source correspondence

- `main.tex`: line 95 (`σ_n / σ_{n-1}` on `Γ_n`) and Lemma 2.3
  (`\label{lemW}`, lines 198–206).
-/

public section

namespace Papers.arxiv_2206_09095

open scoped Topology

/-- The harmonic-mean Hessian quotient operator `σ_n / σ_{n-1}` on `Γ_n`, given by
`λ ↦ (∑ j, λ_j⁻¹)⁻¹` for `λ ∈ Γ_n` and `0` outside `Γ_n`. -/
noncomputable def harmonicQuotientOp (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  if ∀ j : Fin n, 0 < lam j then (∑ j : Fin n, (lam j)⁻¹)⁻¹ else 0

/-- Definitional unfolding of `harmonicQuotientOp`. -/
theorem harmonicQuotientOp_def (n : ℕ) :
    harmonicQuotientOp n =
      fun lam : Fin n → ℝ ↦ if ∀ j : Fin n, 0 < lam j then (∑ j : Fin n, (lam j)⁻¹)⁻¹ else 0 := by
  rfl

/-- Evaluation of `harmonicQuotientOp` on the positive orthant `Γ_n`. -/
theorem harmonicQuotientOp_eq_of_mem {n : ℕ} {lam : Fin n → ℝ} (hlam : lam ∈ mongeAmpereCone n) :
    harmonicQuotientOp n lam = (∑ j : Fin n, (lam j)⁻¹)⁻¹ := by
  rw [harmonicQuotientOp_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_mongeAmpereCone_iff.mp hlam) hnot

/-- Vanishing of `harmonicQuotientOp` outside the positive orthant `Γ_n`. -/
theorem harmonicQuotientOp_eq_zero_of_not_mem {n : ℕ} {lam : Fin n → ℝ}
    (hlam : lam ∉ mongeAmpereCone n) :
    harmonicQuotientOp n lam = 0 := by
  rw [harmonicQuotientOp_def]
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd (mem_mongeAmpereCone_iff.mpr hmem) hlam

private theorem sum_inv_pos_of_mem {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ mongeAmpereCone n) :
    0 < ∑ j : Fin n, (lam j)⁻¹ :=
  Finset.sum_pos (fun j _ ↦ inv_pos.mpr (mem_mongeAmpereCone_iff.mp hlam j))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private theorem nonneg_of_mem_closure_mongeAmpereCone {n : ℕ} {lam : Fin n → ℝ}
    (hlam : lam ∈ closure (mongeAmpereCone n)) (j : Fin n) :
    0 ≤ lam j := by
  have hsub : mongeAmpereCone n ⊆ {x : Fin n → ℝ | 0 ≤ x j} :=
    fun x hx ↦ le_of_lt (mem_mongeAmpereCone_iff.mp hx j)
  have hclosed : IsClosed {x : Fin n → ℝ | 0 ≤ x j} :=
    isClosed_le continuous_const (continuous_apply j)
  exact closure_minimal hsub hclosed hlam

private theorem harmonicQuotientOp_nonneg {n : ℕ} (lam : Fin n → ℝ) :
    0 ≤ harmonicQuotientOp n lam := by
  by_cases hlam : lam ∈ mongeAmpereCone n
  · rw [harmonicQuotientOp_eq_of_mem hlam]
    exact inv_nonneg.mpr
      (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (le_of_lt (mem_mongeAmpereCone_iff.mp hlam j)))
  · rw [harmonicQuotientOp_eq_zero_of_not_mem hlam]

private theorem harmonicQuotientOp_le_coord_of_mem_closure {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closure (mongeAmpereCone n)) (j : Fin n) :
    harmonicQuotientOp n x ≤ x j := by
  by_cases hmem : x ∈ mongeAmpereCone n
  · rw [harmonicQuotientOp_eq_of_mem hmem]
    have hxpos : ∀ k : Fin n, 0 < x k := mem_mongeAmpereCone_iff.mp hmem
    have hinv_pos : 0 < (x j)⁻¹ := inv_pos.mpr (hxpos j)
    have hle : (x j)⁻¹ ≤ ∑ k : Fin n, (x k)⁻¹ :=
      Finset.single_le_sum (f := fun k : Fin n ↦ (x k)⁻¹)
        (fun k _ ↦ inv_nonneg.mpr (le_of_lt (hxpos k))) (Finset.mem_univ j)
    simpa only [inv_inv] using inv_anti₀ hinv_pos hle
  · rw [harmonicQuotientOp_eq_zero_of_not_mem hmem]
    exact nonneg_of_mem_closure_mongeAmpereCone hx j

private theorem contDiffAt_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ mongeAmpereCone n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (harmonicQuotientOp n) lam := by
  have hopen : IsOpen (mongeAmpereCone n) := (openConvexSymmetricCone_mongeAmpereCone hn).1
  have heq : harmonicQuotientOp n =ᶠ[𝓝 lam] fun x : Fin n → ℝ ↦ (∑ j : Fin n, (x j)⁻¹)⁻¹ := by
    filter_upwards [hopen.mem_nhds hlam] with x hx
    exact harmonicQuotientOp_eq_of_mem hx
  have hsum_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∑ j : Fin n, (x j)⁻¹) lam :=
    ContDiffAt.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).contDiffAt).inv
        (ne_of_gt (mem_mongeAmpereCone_iff.mp hlam j))
  have hsum_ne : (∑ j : Fin n, (lam j)⁻¹) ≠ 0 := ne_of_gt (sum_inv_pos_of_mem hn hlam)
  exact (hsum_cd.inv hsum_ne).congr_of_eventuallyEq heq

private theorem continuousOn_closure_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (harmonicQuotientOp n) (closure (mongeAmpereCone n)) := by
  intro lam hlam
  by_cases hmem : lam ∈ mongeAmpereCone n
  · exact (contDiffAt_harmonicQuotientOp hn hmem).continuousAt.continuousWithinAt
  · have hnot : ¬ ∀ j : Fin n, 0 < lam j := mem_mongeAmpereCone_iff.not.mp hmem
    push Not at hnot
    obtain ⟨j₀, hj₀_le⟩ := hnot
    have hj₀_ge : 0 ≤ lam j₀ := nonneg_of_mem_closure_mongeAmpereCone hlam j₀
    have hj₀_eq : lam j₀ = 0 := le_antisymm hj₀_le hj₀_ge
    have hval : harmonicQuotientOp n lam = 0 := harmonicQuotientOp_eq_zero_of_not_mem hmem
    rw [ContinuousWithinAt, hval]
    have hupper : Filter.Tendsto (fun x : Fin n → ℝ ↦ x j₀)
        (𝓝[closure (mongeAmpereCone n)] lam) (𝓝 0) := by
      have h := ((continuous_apply j₀).continuousWithinAt
        (s := closure (mongeAmpereCone n)) (x := lam)).tendsto
      rwa [hj₀_eq] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ harmonicQuotientOp_nonneg x
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact harmonicQuotientOp_le_coord_of_mem_closure hx j₀

private theorem harmonicQuotientOp_le_weighted_sq {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : u ∈ mongeAmpereCone n) {c : Fin n → ℝ} (hc : ∑ j : Fin n, c j = 1) :
    harmonicQuotientOp n u ≤ ∑ j : Fin n, c j ^ 2 * u j := by
  have hupos : ∀ j : Fin n, 0 < u j := mem_mongeAmpereCone_iff.mp hu
  set F : ℝ := harmonicQuotientOp n u
  have hS_pos : 0 < ∑ j : Fin n, (u j)⁻¹ := sum_inv_pos_of_mem hn hu
  have hF_eq : F = (∑ j : Fin n, (u j)⁻¹)⁻¹ := harmonicQuotientOp_eq_of_mem hu
  have hFS : F * ∑ j : Fin n, (u j)⁻¹ = 1 := by
    rw [hF_eq, inv_mul_cancel₀ (ne_of_gt hS_pos)]
  have hnonneg : 0 ≤ ∑ j : Fin n, u j * (c j - F * (u j)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_of_lt (hupos j)) (sq_nonneg _)
  have hexpand :
      ∑ j : Fin n, u j * (c j - F * (u j)⁻¹) ^ 2 = (∑ j : Fin n, c j ^ 2 * u j) - F := by
    have hterm : ∀ j : Fin n,
        u j * (c j - F * (u j)⁻¹) ^ 2 = c j ^ 2 * u j - 2 * F * c j + F ^ 2 * (u j)⁻¹ := by
      intro j
      have huj : u j ≠ 0 := ne_of_gt (hupos j)
      field_simp [huj]
      ring
    calc
      ∑ j : Fin n, u j * (c j - F * (u j)⁻¹) ^ 2
        = ∑ j : Fin n, (c j ^ 2 * u j - 2 * F * c j + F ^ 2 * (u j)⁻¹) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (∑ j : Fin n, c j ^ 2 * u j) - (∑ j : Fin n, 2 * F * c j) +
            ∑ j : Fin n, F ^ 2 * (u j)⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ j : Fin n, c j ^ 2 * u j) - 2 * F * (∑ j : Fin n, c j) +
            F ^ 2 * (∑ j : Fin n, (u j)⁻¹) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ j : Fin n, c j ^ 2 * u j) - 2 * F * 1 + F * (F * ∑ j : Fin n, (u j)⁻¹) := by
            rw [hc]
            ring
      _ = (∑ j : Fin n, c j ^ 2 * u j) - F := by
            rw [hFS]
            ring
  linarith

private theorem concaveOn_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (mongeAmpereCone n) (harmonicQuotientOp n) := by
  have hconv : Convex ℝ (mongeAmpereCone n) := (openConvexSymmetricCone_mongeAmpereCone hn).2.1
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  set z : Fin n → ℝ := a • x + b • y
  have hz : z ∈ mongeAmpereCone n := hconv hx hy ha hb hab
  set Sz : ℝ := ∑ k : Fin n, (z k)⁻¹
  have hSz_pos : 0 < Sz := sum_inv_pos_of_mem hn hz
  have hSz_ne : Sz ≠ 0 := ne_of_gt hSz_pos
  let c : Fin n → ℝ := fun j ↦ (z j)⁻¹ / Sz
  have hc_sum : ∑ j : Fin n, c j = 1 := by
    simp only [c, ← Finset.sum_div]
    exact div_self hSz_ne
  have hle_x : harmonicQuotientOp n x ≤ ∑ j : Fin n, c j ^ 2 * x j :=
    harmonicQuotientOp_le_weighted_sq hn hx hc_sum
  have hle_y : harmonicQuotientOp n y ≤ ∑ j : Fin n, c j ^ 2 * y j :=
    harmonicQuotientOp_le_weighted_sq hn hy hc_sum
  have hcomb :
      a * harmonicQuotientOp n x + b * harmonicQuotientOp n y ≤ harmonicQuotientOp n z := by
    calc
      a * harmonicQuotientOp n x + b * harmonicQuotientOp n y
        ≤ a * (∑ j : Fin n, c j ^ 2 * x j) + b * (∑ j : Fin n, c j ^ 2 * y j) := by
            gcongr
      _ = ∑ j : Fin n, c j ^ 2 * z j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hzj : z j = a * x j + b * y j := rfl
            rw [hzj]
            ring
      _ = ∑ j : Fin n, (z j)⁻¹ / Sz ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hzj_ne : z j ≠ 0 := ne_of_gt (mem_mongeAmpereCone_iff.mp hz j)
            dsimp only [c]
            field_simp [hzj_ne, hSz_ne]
      _ = Sz / Sz ^ 2 := by
            rw [← Finset.sum_div]
      _ = Sz⁻¹ := by
            field_simp [hSz_ne]
      _ = harmonicQuotientOp n z := (harmonicQuotientOp_eq_of_mem hz).symm
  simpa only [smul_eq_mul] using hcomb

private theorem fderiv_single_pos_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {lam : Fin n → ℝ} (hlam : lam ∈ mongeAmpereCone n) :
    0 < fderiv ℝ (harmonicQuotientOp n) lam (Pi.single j 1) := by
  have hlampos : ∀ k : Fin n, 0 < lam k := mem_mongeAmpereCone_iff.mp hlam
  have hopen : IsOpen (mongeAmpereCone n) := (openConvexSymmetricCone_mongeAmpereCone hn).1
  let S : ℝ := ∑ k ∈ Finset.univ.erase j, (lam k)⁻¹
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (le_of_lt (hlampos k))
  let γ : ℝ → Fin n → ℝ := fun t ↦ lam + t • Pi.single j 1
  have hγ_cont : ContinuousAt γ 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hγ0 : γ 0 = lam := by simp [γ]
  have hev : (harmonicQuotientOp n ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ((lam j + t)⁻¹ + S)⁻¹ := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ mongeAmpereCone n :=
      hγ_cont.preimage_mem_nhds (hopen.mem_nhds (by rwa [hγ0]))
    filter_upwards [hmem] with t ht
    change harmonicQuotientOp n (γ t) = ((lam j + t)⁻¹ + S)⁻¹
    rw [harmonicQuotientOp_eq_of_mem ht]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (γ t k)⁻¹) (Finset.mem_univ j)]
    have hj_val : γ t j = lam j + t := by simp [γ]
    have herase : ∑ k ∈ Finset.univ.erase j, (γ t k)⁻¹ = S := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [γ, Pi.single_eq_of_ne hne]
    rw [hj_val, herase]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam j + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (lam j)
  have hlamj_pos : 0 < lam j + 0 := by simpa using hlampos j
  have hinv1 : HasDerivAt (fun t : ℝ ↦ (lam j + t)⁻¹) (-1 / (lam j + 0) ^ 2) 0 :=
    hlin.inv (ne_of_gt hlamj_pos)
  have hadd : HasDerivAt (fun t : ℝ ↦ (lam j + t)⁻¹ + S) (-1 / (lam j + 0) ^ 2) 0 :=
    hinv1.add_const S
  have hden_pos : 0 < (lam j + 0)⁻¹ + S := by
    have h1 : 0 < (lam j + 0)⁻¹ := inv_pos.mpr hlamj_pos
    linarith
  have hg_deriv :
      HasDerivAt (fun t : ℝ ↦ ((lam j + t)⁻¹ + S)⁻¹)
        (-(-1 / (lam j + 0) ^ 2) / ((lam j + 0)⁻¹ + S) ^ 2) 0 :=
    hadd.inv (ne_of_gt hden_pos)
  have hcomp_deriv1 :
      HasDerivAt (harmonicQuotientOp n ∘ γ)
        (-(-1 / (lam j + 0) ^ 2) / ((lam j + 0)⁻¹ + S) ^ 2) 0 :=
    hg_deriv.congr_of_eventuallyEq hev
  have hdiff : DifferentiableAt ℝ (harmonicQuotientOp n) lam :=
    (contDiffAt_harmonicQuotientOp hn hlam).differentiableAt (by simp)
  have hγ_deriv : HasDerivAt γ (Pi.single j 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (Pi.single j (1 : ℝ) : Fin n → ℝ))
        ((1 : ℝ) • Pi.single j 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)
    simpa [γ] using h1.const_add lam
  have hcomp_deriv2 :
      HasDerivAt (harmonicQuotientOp n ∘ γ)
        (fderiv ℝ (harmonicQuotientOp n) lam (Pi.single j 1)) 0 := by
    have hf : HasFDerivAt (harmonicQuotientOp n) (fderiv ℝ (harmonicQuotientOp n) lam) (γ 0) := by
      simpa [hγ0] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hγ_deriv
  rw [hcomp_deriv2.unique hcomp_deriv1]
  have hpos_num : 0 < -(-1 / (lam j + 0) ^ 2) := by
    rw [neg_div, neg_neg]
    positivity
  exact div_pos hpos_num (sq_pos_of_pos hden_pos)

/-- The harmonic-mean Hessian quotient operator `(Γ_n, σ_n / σ_{n-1})` satisfies all elliptic
Hessian operator hypotheses `IsEllipticHessianOperator` for every `1 ≤ n`. -/
theorem isEllipticHessianOperator_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) :
    IsEllipticHessianOperator n (mongeAmpereCone n) (harmonicQuotientOp n) := by
  have hcone := openConvexSymmetricCone_mongeAmpereCone hn
  refine ⟨hcone, ?_, continuousOn_closure_harmonicQuotientOp hn,
    concaveOn_harmonicQuotientOp hn, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    exact (contDiffAt_harmonicQuotientOp hn hlam).contDiffWithinAt
  · intro σ lam _
    by_cases hmem : lam ∈ mongeAmpereCone n
    · have hmem' : lam ∘ σ ∈ mongeAmpereCone n := hcone.2.2.1 σ lam hmem
      rw [harmonicQuotientOp_eq_of_mem hmem', harmonicQuotientOp_eq_of_mem hmem]
      congr 1
      exact Equiv.sum_comp σ (fun j ↦ (lam j)⁻¹)
    · have hmem' : lam ∘ σ ∉ mongeAmpereCone n := by
        intro h
        apply hmem
        have hcomp : (lam ∘ σ) ∘ σ.symm = lam := by
          ext j
          simp
        rw [← hcomp]
        exact hcone.2.2.1 σ.symm (lam ∘ σ) h
      rw [harmonicQuotientOp_eq_zero_of_not_mem hmem', harmonicQuotientOp_eq_zero_of_not_mem hmem]
  · intro lam hlam
    rw [harmonicQuotientOp_eq_of_mem hlam]
    exact inv_pos.mpr (sum_inv_pos_of_mem hn hlam)
  · intro lam hlam
    have hnot : lam ∉ mongeAmpereCone n := by
      have hfr := hlam.2
      rwa [hcone.1.interior_eq] at hfr
    exact harmonicQuotientOp_eq_zero_of_not_mem hnot
  · intro j lam hlam
    exact fderiv_single_pos_harmonicQuotientOp hn j hlam

/-- The harmonic-mean Hessian quotient operator satisfies the unit diagonal normalization with
`c_* = n` for every `1 ≤ n`. -/
theorem hasUnitDiagonalValue_harmonicQuotientOp {n : ℕ} (hn : 1 ≤ n) :
    HasUnitDiagonalValue n (mongeAmpereCone n) (harmonicQuotientOp n) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmem : (fun _ : Fin n ↦ (n : ℝ)) ∈ mongeAmpereCone n :=
    mem_mongeAmpereCone_iff.mpr fun _ ↦ hn_pos
  refine ⟨hmem, ?_⟩
  rw [harmonicQuotientOp_eq_of_mem hmem]
  have hsum : ∑ _j : Fin n, ((n : ℝ))⁻¹ = 1 := by
    simp [ne_of_gt hn_pos]
  rw [hsum, inv_one]

private theorem sum_inv_oneAndConst {n : ℕ} [NeZero n] (hn : 1 ≤ n) (β γ : ℝ) :
    ∑ j : Fin n, (oneAndConst β γ j)⁻¹ = β⁻¹ + ((n : ℝ) - 1) * γ⁻¹ := by
  have h0 : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ 0
  rw [← Finset.add_sum_erase Finset.univ _ h0, oneAndConst_zero]
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin n), (oneAndConst β γ j)⁻¹ =
      ∑ _j ∈ Finset.univ.erase (0 : Fin n), γ⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [oneAndConst_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

private theorem harmonicQuotientOp_slice_gt_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {β γ : ℝ} (hmem : oneAndConst β γ ∈ mongeAmpereCone n)
    (hf1 : harmonicQuotientOp n (oneAndConst β γ) = 1) :
    (n : ℝ) - 1 < γ := by
  have hpos : ∀ j : Fin n, 0 < oneAndConst β γ j := mem_mongeAmpereCone_iff.mp hmem
  have hβ_pos : 0 < β := by
    simpa using hpos (0 : Fin n)
  have hγ_pos : 0 < γ := by
    have hne : (⟨1, by omega⟩ : Fin n) ≠ 0 := by
      intro h0
      have : (1 : ℕ) = 0 := congrArg Fin.val h0
      omega
    simpa [hne] using hpos ⟨1, by omega⟩
  rw [harmonicQuotientOp_eq_of_mem hmem, sum_inv_oneAndConst (by omega), inv_eq_one] at hf1
  have hβ_inv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have hlt1 : ((n : ℝ) - 1) * γ⁻¹ < 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hlt1 hγ_pos
  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hγ_pos), mul_one, one_mul] at hmul
  exact hmul

private theorem harmonicQuotientOp_exists_slice_of_gt {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {γ : ℝ} (hγ : (n : ℝ) - 1 < γ) :
    ∃ β : ℝ, oneAndConst β γ ∈ mongeAmpereCone n ∧
      harmonicQuotientOp n (oneAndConst β γ) = 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hγ_pos : 0 < γ := by linarith
  have hfrac_lt : ((n : ℝ) - 1) * γ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hγ_pos]
    exact hγ
  have hdiff_pos : 0 < 1 - ((n : ℝ) - 1) * γ⁻¹ := by linarith
  have hmem : oneAndConst ((1 - ((n : ℝ) - 1) * γ⁻¹)⁻¹) γ ∈ mongeAmpereCone n := by
    rw [mem_mongeAmpereCone_iff]
    intro j
    by_cases hj : j = 0
    · subst hj
      simpa using inv_pos.mpr hdiff_pos
    · simpa [hj] using hγ_pos
  refine ⟨(1 - ((n : ℝ) - 1) * γ⁻¹)⁻¹, hmem, ?_⟩
  rw [harmonicQuotientOp_eq_of_mem hmem, sum_inv_oneAndConst (by omega), inv_inv]
  have hsum : 1 - ((n : ℝ) - 1) * γ⁻¹ + ((n : ℝ) - 1) * γ⁻¹ = 1 := by ring
  rw [hsum, inv_one]

/-- Exact slice threshold `γ₀ = n - 1` for the harmonic-mean Hessian quotient operator
`(Γ_n, σ_n / σ_{n-1})` when `2 ≤ n`. -/
theorem sliceThreshold_harmonicQuotientOp {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n) = (n : ℝ) - 1 := by
  have hf := isEllipticHessianOperator_harmonicQuotientOp (n := n) (by omega)
  have hnd := nonDegenerateCone_mongeAmpereCone (n := n) hn
  have hc := hasUnitDiagonalValue_harmonicQuotientOp (n := n) (by omega)
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_between hlt
    obtain ⟨β, hmem, hf1⟩ := harmonicQuotientOp_exists_slice_of_gt hn hγ_gt
    have hgt := (sliceProfile_unique hn hf hnd hc hmem hf1).1
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_between hlt
    have hmem := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ_gt
    have hf1 := f_oneAndConst_sliceProfile hn hf hnd hc hγ_gt
    have hgt := harmonicQuotientOp_slice_gt_sub_one hn hmem hf1
    linarith

/-- Any radial ODE solution `W` on `[1, ∞)` with `W(1) = α` and `W(r) > γ₀` for `r > 1` forces
`γ₀ ≤ α`; hence no solution exists whenever `α < γ₀`. -/
theorem not_exists_isRadialOdeSol_of_lt {g : ℝ → ℝ} {γ₀ α : ℝ} (hα : α < γ₀) :
    ¬ ∃ W : ℝ → ℝ, IsRadialOdeSol g γ₀ α W := by
  rintro ⟨W, hcont, hW1, hode⟩
  have hlim_ici : Filter.Tendsto W (𝓝[Set.Ici (1 : ℝ)] 1) (𝓝 α) := by
    have h := (hcont.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto
    rwa [hW1] at h
  have hlim : Filter.Tendsto W (𝓝[>] (1 : ℝ)) (𝓝 α) :=
    hlim_ici.mono_left (nhdsWithin_mono 1 Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), γ₀ ≤ W r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact le_of_lt (hode r hr).1
  have hle : γ₀ ≤ α := ge_of_tendsto hlim hev
  linarith

/-- For every `2 ≤ n` and every `α ∈ (0, n - 1)`, the harmonic-mean Hessian quotient operator
`(Γ_n, σ_n / σ_{n-1})` satisfies all standing operator hypotheses with `γ₀ = n - 1`, yet admits
no radial ODE solution with initial value `W(1) = α`. -/
theorem harmonicQuotientOp_no_radialOdeSol_of_pos_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < (n : ℝ) - 1) :
    IsEllipticHessianOperator n (mongeAmpereCone n) (harmonicQuotientOp n) ∧
    NonDegenerateCone n (mongeAmpereCone n) ∧
    HasUnitDiagonalValue n (mongeAmpereCone n) (harmonicQuotientOp n) (n : ℝ) ∧
    0 < α ∧
    α < sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n) ∧
    ¬ ∃ W : ℝ → ℝ,
      IsRadialOdeSol (sliceProfile n (mongeAmpereCone n) (harmonicQuotientOp n))
        (sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n)) α W := by
  have hthresh : sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n) = (n : ℝ) - 1 :=
    sliceThreshold_harmonicQuotientOp hn
  have hα_lt_thresh : α < sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n) := by
    rwa [hthresh]
  exact ⟨isEllipticHessianOperator_harmonicQuotientOp (by omega),
    nonDegenerateCone_mongeAmpereCone hn,
    hasUnitDiagonalValue_harmonicQuotientOp (by omega),
    hα_pos, hα_lt_thresh, not_exists_isRadialOdeSol_of_lt hα_lt_thresh⟩

/-- Explicit counterexample witness at `α = 1 / 2` for every `2 ≤ n`, refuting the literal
hypothesis `α > 0` in Lemma 2.3 when `γ₀ > 0`. -/
theorem harmonicQuotientOp_counterexample_half {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsEllipticHessianOperator n (mongeAmpereCone n) (harmonicQuotientOp n) ∧
    NonDegenerateCone n (mongeAmpereCone n) ∧
    HasUnitDiagonalValue n (mongeAmpereCone n) (harmonicQuotientOp n) (n : ℝ) ∧
    (0 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) < sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n) ∧
    ¬ ∃ W : ℝ → ℝ,
      IsRadialOdeSol (sliceProfile n (mongeAmpereCone n) (harmonicQuotientOp n))
        (sliceThreshold n (mongeAmpereCone n) (harmonicQuotientOp n)) (1 / 2) W := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact harmonicQuotientOp_no_radialOdeSol_of_pos_lt hn (by norm_num) (by linarith)

end Papers.arxiv_2206_09095
