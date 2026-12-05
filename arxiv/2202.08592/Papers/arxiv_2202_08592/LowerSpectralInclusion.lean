module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08592.FloquetBands
public import Papers.arxiv_2202_08592.HamiltonianTraceMap
public import Papers.arxiv_2202_08592.SeparatingNestedStructure

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Floquet Band Bridge, Weyl Criterion, and Lower Spectral Inclusion

This module formalizes the polynomial bridge between `tracePolyX` and `wordTracePoly`, the
transported Floquet–Toda band properties for generalized Thue–Morse trace polynomials, Weyl's
approximate-eigenvector criterion on $\ell^2(\mathbb{Z}; \mathbb{C})$, and the lower spectral
inclusion
$$\bigcap_{n \ge 1} \bigcup_{k \ge n} \sigma_k \subseteq \sigma(H_{m,\lambda})$$
of Section 2 of Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of spectrum of a class of
gerneralized Thue-Morse Hamiltonians"* (`arXiv:2202.08592`), under standard Lean axioms:

- **Polynomial word bridge** (`gtmWordPotential`, `tracePolyX_eq_wordTracePoly`): identification of
  $x_n(t)$ with `wordTracePoly (gtmWordPotential m lam n)`, monicity, exact degree $(2m)^n$,
  non-vanishing first derivative on $|x_n(t)| < 2$, Toda's concavity inequality
  `\eqref{Toda}` ($x_n''(t) < 0$ when $x_n'(t) = 0$ and $x_n(t) \ge 2$), exact band count
  $\#\mathscr{F}(x_n) = (2m)^n$, union identity $\bigcup \mathscr{F}(x_n) = \sigma_n$, and
  local-maximum band splitting.
- **Weyl's criterion on $\ell^2(\mathbb{Z}; \mathbb{C})$**
  (`exists_approx_eigenvector_of_mem_spectrum`,
  `exists_mem_spectrum_near_of_approx_eigenvector`).
- **Unimodular eigenvectors and lower spectral inclusion**
  (`iInter_iUnion_sigmaSet_subset_spectrum`, `snsLimitSet_subset_spectrum_of_subset_sigmaSet`):
  for $m \ge 2$ and $t \in \sigma_k$, unimodular transfer eigenvalues $|\mu| = 1$ and the
  two-block repetition of $\tau_m^k(a)$ yield compactly supported tent-cutoff approximate
  eigenvectors with residual $O((2m)^{-k})$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_08592

open Complex Filter Metric Polynomial Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

/-! ### 1. Polynomial Word Bridge and Transported Floquet Corollaries -/

/-- Finite potential word $[\lambda V(s_0), \dots, \lambda V(s_{(2m)^n - 1})]$ corresponding to
the iterated generalized Thue–Morse word $\tau_m^n(a)$. -/
def gtmWordPotential (m : ℕ) (lam : ℝ) (n : ℕ) : List ℝ :=
  (gtmIterWord m n).map fun s ↦ match s with
    | .a => lam
    | .b => -lam

/-- Definitional expansion of `gtmWordPotential`. -/
theorem gtmWordPotential_def (m : ℕ) (lam : ℝ) (n : ℕ) :
    gtmWordPotential m lam n = (gtmIterWord m n).map fun s ↦ match s with
      | .a => lam
      | .b => -lam := rfl

/-- Length of `gtmWordPotential m lam n` is $(2m)^n$. -/
@[simp, grind =]
theorem length_gtmWordPotential (m : ℕ) (lam : ℝ) (n : ℕ) :
    (gtmWordPotential m lam n).length = (2 * m) ^ n := by
  rw [gtmWordPotential_def, List.length_map, length_gtmIterWord]

private lemma eval_listTransferPoly_map_symbol (lam t : ℝ) (w : List Symbol) :
    (Polynomial.evalRingHom t).mapMatrix
        (listTransferPoly (w.map fun s ↦ match s with | .a => lam | .b => -lam)) =
      evalSymbolTransfer lam t w := by
  induction w with
  | nil => simp [listTransferPoly_nil, evalSymbolTransfer_nil]
  | cons s ws ih =>
    simp only [List.map_cons, listTransferPoly_cons, map_mul, ih, evalSymbolTransfer_cons]
    congr 1
    cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [stepTransferPoly_def, letterTransferMatrix_def]

/-- Polynomial bridge $x_n = \mathrm{wordTracePoly}(\mathrm{gtmWordPotential}(m, \lambda, n))$ in
$\mathbb{R}[X]$. -/
theorem tracePolyX_eq_wordTracePoly (m : ℕ) (lam : ℝ) (n : ℕ) :
    tracePolyX m lam n = wordTracePoly (gtmWordPotential m lam n) := by
  refine Polynomial.funext fun t ↦ ?_
  have h1 : (tracePolyX m lam n).eval t = (evalSymbolTransfer lam t (gtmIterWord m n)).trace := by
    rw [← traceX_def, traceX_eq_trace_matM, evalSymbolTransfer_gtmIterWord]
  have h2 : (wordTracePoly (gtmWordPotential m lam n)).eval t =
      (evalSymbolTransfer lam t (gtmIterWord m n)).trace := by
    rw [wordTracePoly_def, ← eval_listTransferPoly_map_symbol lam t (gtmIterWord m n),
      ← gtmWordPotential_def]
    simp [Matrix.trace_fin_two]
  exact h1.trans h2.symm

private lemma one_le_length_gtmWordPotential {m n : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    1 ≤ (gtmWordPotential m lam n).length := by
  rw [length_gtmWordPotential]; exact Nat.one_le_pow n (2 * m) (by omega)

/-- For $m \ge 1$, the trace polynomial `tracePolyX m lam n` is monic. -/
theorem monic_tracePolyX {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (n : ℕ) :
    (tracePolyX m lam n).Monic := by
  rw [tracePolyX_eq_wordTracePoly]
  exact monic_wordTracePoly (one_le_length_gtmWordPotential hm lam)

/-- Exact polynomial degree $\deg x_n = (2m)^n$. -/
@[simp, grind =]
theorem natDegree_tracePolyX (m : ℕ) (lam : ℝ) (n : ℕ) :
    (tracePolyX m lam n).natDegree = (2 * m) ^ n := by
  rw [tracePolyX_eq_wordTracePoly, natDegree_wordTracePoly, length_gtmWordPotential]

/-- Non-vanishing of the derivative $x_n'(t) \ne 0$ whenever $m \ge 1$ and $|x_n(t)| < 2$. -/
theorem deriv_tracePolyX_ne_zero_of_abs_lt_two {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} {n : ℕ}
    (ht : |traceX m lam t n| < 2) :
    (Polynomial.derivative (tracePolyX m lam n)).eval t ≠ 0 := by
  rw [traceX_def, tracePolyX_eq_wordTracePoly] at ht
  rw [tracePolyX_eq_wordTracePoly]
  exact deriv_wordTracePoly_ne_zero_of_abs_lt_two (one_le_length_gtmWordPotential hm lam) ht

/-- Toda's concavity inequality $x_n''(t) < 0$ at any critical point with $x_n'(t) = 0$ and
$x_n(t) \ge 2$ for $m \ge 1$. -/
theorem second_deriv_tracePolyX_neg {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} {n : ℕ}
    (hd : (Polynomial.derivative (tracePolyX m lam n)).eval t = 0)
    (hp : 2 ≤ traceX m lam t n) :
    (Polynomial.derivative^[2] (tracePolyX m lam n)).eval t < 0 := by
  rw [traceX_def, tracePolyX_eq_wordTracePoly] at hp
  rw [tracePolyX_eq_wordTracePoly] at hd ⊢
  exact second_deriv_wordTracePoly_neg (one_le_length_gtmWordPotential hm lam) hd hp

/-- Exact count of monotone Floquet bands $\#\mathscr{F}(x_n) = (2m)^n$ for $m \ge 1$. -/
theorem ncard_monotoneBandSet_tracePolyX {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (n : ℕ) :
    (monotoneBandSet (tracePolyX m lam n)).ncard = (2 * m) ^ n := by
  rw [tracePolyX_eq_wordTracePoly, ncard_monotoneBandSet (one_le_length_gtmWordPotential hm lam),
    length_gtmWordPotential]

/-- Floquet band union identity $\bigcup \mathscr{F}(x_n) = \sigma_n$ for $m \ge 1$. -/
theorem sUnion_monotoneBandSet_tracePolyX {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (n : ℕ) :
    ⋃₀ monotoneBandSet (tracePolyX m lam n) = sigmaSet m lam n := by
  rw [tracePolyX_eq_wordTracePoly, sUnion_monotoneBandSet (one_le_length_gtmWordPotential hm lam)]
  ext t; simp [mem_sigmaSet_iff, traceX_def, tracePolyX_eq_wordTracePoly]

/-- Local-maximum band splitting for `tracePolyX m lam n` ($m \ge 1$) at a point $s \in \mathbb{R}$
where $x_n(s) = 2$ and $x_n'(s) = 0$. -/
theorem exists_adjacent_bands_tracePolyX {m : ℕ} (hm : 1 ≤ m) {lam s : ℝ} {n : ℕ}
    (hp : traceX m lam s n = 2)
    (hd : (Polynomial.derivative (tracePolyX m lam n)).eval s = 0) :
    ∃ u_s v_s : ℝ, u_s < s ∧ s < v_s ∧ Set.Icc u_s s ∈ monotoneBandSet (tracePolyX m lam n) ∧
      traceX m lam u_s n = -2 ∧
      StrictMonoOn (fun t ↦ traceX m lam t n) (Set.Icc u_s s) ∧
      (∀ t ∈ Set.Ioo u_s s, |traceX m lam t n| < 2) ∧
      Set.Icc s v_s ∈ monotoneBandSet (tracePolyX m lam n) ∧
      traceX m lam v_s n = -2 ∧
      StrictAntiOn (fun t ↦ traceX m lam t n) (Set.Icc s v_s) ∧
      (∀ t ∈ Set.Ioo s v_s, |traceX m lam t n| < 2) ∧
      (∀ a : ℝ, a < s → 2 ≤ |traceX m lam a n| → a ≤ u_s) ∧
      (∀ a : ℝ, a < s → (traceX m lam a n = 2 ∨ traceX m lam a n < -2) → a < u_s) ∧
      (∀ b : ℝ, s < b → 2 ≤ |traceX m lam b n| → v_s ≤ b) ∧
      (∀ b : ℝ, s < b → (traceX m lam b n = 2 ∨ traceX m lam b n < -2) → v_s < b) ∧
      (∀ u' : ℝ, Set.Icc u' s ∈ monotoneBandSet (tracePolyX m lam n) → u' = u_s) ∧
      (∀ v' : ℝ, Set.Icc s v' ∈ monotoneBandSet (tracePolyX m lam n) → v' = v_s) := by
  simp only [traceX_def, tracePolyX_eq_wordTracePoly] at hp hd ⊢
  exact exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero
    (one_le_length_gtmWordPotential hm lam) hp hd

/-! ### 2. Weyl's Criterion for Self-Adjoint Operators on $\ell^2(\mathbb{Z}; \mathbb{C})$ -/

private lemma algebraMap_real_clm_eq_smul_one (E : ℝ) :
    algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E = (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by ext ψ n; rfl

/-- Necessary direction of Weyl's criterion on $\ell^2(\mathbb{Z}; \mathbb{C})$: if $E \in
\sigma_{\mathbb{R}}(T)$ for a self-adjoint bounded operator $T$, then for every $\delta > 0$ there
exists a unit vector $\psi$ with $\|(T - E I)\psi\| \le \delta$. -/
theorem exists_approx_eigenvector_of_mem_spectrum {T : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hT : IsSelfAdjoint T)
    {E δ : ℝ} (hE : E ∈ spectrum ℝ T) (hδ : 0 < δ) :
    ∃ ψ : ℓ²ℤ, ‖ψ‖ = 1 ∧ ‖(T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ‖ ≤ δ := by
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)
  have hS_not_unit : ¬ IsUnit S := fun hu ↦ by
    rw [spectrum.mem_iff] at hE
    apply hE
    rw [show algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T = -S by
      rw [algebraMap_real_clm_eq_smul_one]; dsimp [S]; abel]
    exact hu.neg
  have hS_sa : IsSelfAdjoint S := by
    refine hT.sub ?_
    change star ((E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) = _
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  by_contra hno; push Not at hno
  have hbound : ∀ ψ : ℓ²ℤ, δ * ‖ψ‖ ≤ ‖S ψ‖ := fun ψ ↦ by
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      have hgt : δ < ‖S (((‖ψ‖ : ℂ)⁻¹) • ψ)‖ := hno _ <| by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hgt
      have hmul := mul_le_mul_of_nonneg_left hgt.le hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul; linarith
  have hdense : (LinearMap.range (S : ℓ²ℤ →ₗ[ℂ] ℓ²ℤ)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro y hy
    have h0 : ⟪S (S y), y⟫_ℂ = 0 := hy (S (S y)) ⟨S y, rfl⟩
    rw [← ContinuousLinearMap.adjoint_inner_right S (S y) y,
      ← ContinuousLinearMap.star_eq_adjoint, hS_sa] at h0
    have hle := hbound y; rw [inner_self_eq_zero.mp h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg y]) (norm_nonneg y))
  have hinj : Function.Injective S := fun x₁ x₂ h ↦ by
    have hle := hbound (x₁ - x₂); rw [map_sub, h, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x₁ - x₂)])
      (norm_nonneg _)))
  have hsurj : Function.Surjective S := fun y ↦ by
    have hy : y ∈ closure (LinearMap.range (S : ℓ²ℤ →ₗ[ℂ] ℓ²ℤ) : Set ℓ²ℤ) := by
      rw [← Submodule.topologicalClosure_coe, hdense]; trivial
    have hseq : ∀ n : ℕ, ∃ u : ℓ²ℤ, dist (S u) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨w, ⟨u, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, by simpa [dist_comm] using hdist⟩
    choose u hu using hseq
    have hSu : Tendsto (fun n ↦ S (u n)) atTop (𝓝 y) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu n).le)
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hSu.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : δ * ‖u m - u n‖ ≤ ‖S (u m) - S (u n)‖ := by simpa [map_sub] using hbound (u m - u n)
      have h2 := hN m hm n hn; rw [dist_eq_norm] at h2 ⊢
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hδ.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨x, tendsto_nhds_unique (S.continuous.tendsto x |>.comp hx) hSu⟩
  exact hS_not_unit (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩)

/-- Sufficient direction of Weyl's criterion on $\ell^2(\mathbb{Z}; \mathbb{C})$: if $T$ is
self-adjoint and $\|(T - E I)\psi\| \le \delta$ for a unit vector $\psi$, then
$\mathrm{dist}(E, \sigma_{\mathbb{R}}(T)) \le \delta$. -/
theorem exists_mem_spectrum_near_of_approx_eigenvector {T : ℓ²ℤ →L[ℂ] ℓ²ℤ}
    (hT : IsSelfAdjoint T) {E δ : ℝ} (hδ : 0 ≤ δ) {ψ : ℓ²ℤ} (hψ : ‖ψ‖ = 1)
    (hres : ‖(T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ‖ ≤ δ) :
    ∃ E' ∈ spectrum ℝ T, |E' - E| ≤ δ := by
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hSψ : S ψ = 0 := norm_le_zero_iff.mp hres
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ; exact zero_ne_one hψ
    refine ⟨E, fun hu ↦ (ContinuousLinearMap.isUnit_iff_bijective.mp hu.neg).1.ne hψ_ne ?_, by simp⟩
    have heq : -(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T) = S := by
      rw [algebraMap_real_clm_eq_smul_one]; dsimp [S]; abel
    rw [heq, hSψ, map_zero]
  · by_contra hno; push Not at hno
    let f : ℝ → ℝ := fun t ↦ (t - E)⁻¹
    have hne : ∀ t ∈ spectrum ℝ T, t - E ≠ 0 := fun t ht h0 ↦ by
      have hgt := hno t ht; rw [h0, abs_zero] at hgt; linarith
    let R : ℓ²ℤ →L[ℂ] ℓ²ℤ := cfc f T
    have hR_norm : ‖R‖ < δ⁻¹ := norm_cfc_lt (inv_pos.mpr hδ_pos) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_inv]
      exact (inv_lt_inv₀ (lt_trans hδ_pos (hno t ht)) hδ_pos).mpr (hno t ht)
    have hRS : R * S = 1 := by
      have hS_cfc : S = cfc (fun t : ℝ ↦ t - E) T := by
        rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ E) T continuousOn_id continuousOn_const,
          cfc_id' ℝ T hT, cfc_const E T hT, algebraMap_real_clm_eq_smul_one]
      rw [hS_cfc]; change cfc f T * cfc (fun t : ℝ ↦ t - E) T = 1
      rw [← cfc_mul f (fun t : ℝ ↦ t - E) T ((continuousOn_id.sub continuousOn_const).inv₀ hne)
          (continuousOn_id.sub continuousOn_const),
        cfc_congr (fun t ht ↦ inv_mul_cancel₀ (hne t ht) :
          (spectrum ℝ T).EqOn (fun t : ℝ ↦ f t * (t - E)) (fun _ ↦ (1 : ℝ))), cfc_const_one ℝ T]
    have hψ_eq : ψ = R (S ψ) := by
      have := congrArg (fun A : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ A ψ) hRS
      simpa [mul_apply_eq_comp, one_apply_eq_self] using this.symm
    have h1 : (1 : ℝ) ≤ ‖R‖ * δ := calc (1 : ℝ) = ‖ψ‖ := hψ.symm
        _ = ‖R (S ψ)‖ := congrArg norm hψ_eq
        _ ≤ ‖R‖ * ‖S ψ‖ := R.le_opNorm (S ψ)
        _ ≤ ‖R‖ * δ := mul_le_mul_of_nonneg_left hres (norm_nonneg R)
    have hlt : ‖R‖ * δ < 1 := by
      simpa [inv_mul_cancel₀ hδ_pos.ne'] using mul_lt_mul_of_pos_right hR_norm hδ_pos
    linarith

/-! ### 3. Unimodular Eigenvectors and Tent-Cutoff Lower Spectral Inclusion -/

/-- Existence of a nonzero eigenvector in $\mathbb{C}^2$ for any matrix
$M \in \mathrm{SL}_2(\mathbb{C})$ and root $\mu$ of $\mu^2 - (\mathrm{tr}\,M)\mu + 1 = 0$. -/
theorem exists_eigenvector_sl2_vec (M : SL2ℂ) (μ : ℂ)
    (hroot : μ ^ 2 - (M : Mat2ℂ).trace * μ + 1 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (M : Mat2ℂ).mulVec v = μ • v := by
  set a : ℂ := (M : Mat2ℂ) 0 0; set b : ℂ := (M : Mat2ℂ) 0 1
  set c : ℂ := (M : Mat2ℂ) 1 0; set d : ℂ := (M : Mat2ℂ) 1 1
  have hdet : a * d - b * c = 1 := by have h := M.2; rw [Matrix.det_fin_two] at h; exact h
  have htr : μ ^ 2 - (a + d) * μ + 1 = 0 := by rw [Matrix.trace_fin_two] at hroot; exact hroot
  have hvec1 : (M : Mat2ℂ).mulVec ![b, μ - a] = μ • ![b, μ - a] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
    · ring
    · linear_combination -htr - hdet
  by_cases hb : b ≠ 0
  · exact ⟨![b, μ - a], fun h ↦ hb (by simpa using congrFun h 0), hvec1⟩
  · push Not at hb
    by_cases ha : a ≠ μ
    · refine ⟨![b, μ - a], fun h ↦ ha ?_, hvec1⟩
      have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    · push Not at ha
      by_cases had : a ≠ d
      · refine ⟨![a - d, c], fun h ↦ had (sub_eq_zero.mp (by simpa using congrFun h 0)), ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d, hb, ha]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, c, d, ha]; ring
      · push Not at had
        have h11 : (M : Mat2ℂ) 1 1 = μ := by
          dsimp [d] at had; exact had.symm.trans ha
        refine ⟨![0, 1], fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, hb, ha, h11]

private lemma exists_unit_eigenvalue_of_abs_trace_le_two {t₀ : ℝ} (ht₀ : |t₀| ≤ 2) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ ^ 2 - (t₀ : ℂ) * μ + 1 = 0 := by
  let θ : ℝ := Real.arccos (t₀ / 2)
  let μ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hcos : 2 * Real.cos θ = t₀ := by
    have hbounds := abs_le.mp ht₀
    linarith [Real.cos_arccos (x := t₀ / 2) (by linarith) (by linarith)]
  refine ⟨μ, Complex.norm_exp_I_mul_ofReal θ, ?_⟩
  have hμ_eq : μ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [μ, mul_comm]
  have hμ_inv : μ⁻¹ = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    simp [μ, ← Complex.exp_neg, mul_comm]
  have hsum : μ + μ⁻¹ = (t₀ : ℂ) := by
    rw [hμ_inv, hμ_eq, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hcosC : (2 : ℂ) * Complex.cos (θ : ℂ) = (t₀ : ℂ) := by exact_mod_cast hcos
    linear_combination hcosC
  calc μ ^ 2 - (t₀ : ℂ) * μ + 1
      = μ ^ 2 - (t₀ : ℂ) * μ + μ * μ⁻¹ := by rw [mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    _ = μ * (μ + μ⁻¹ - (t₀ : ℂ)) := by ring
    _ = 0 := by rw [hsum, sub_self, mul_zero]

/-- One-sided site transfer product $T_{k-1}(t) \cdots T_0(t)$ starting at site $0$. -/
def siteTransferZeroAux (m : ℕ) (lam t : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => siteTransferMatrix m lam t (k : ℤ) * siteTransferZeroAux m lam t k

/-- Base case `k = 0` of `siteTransferZeroAux`. -/
@[simp] theorem siteTransferZeroAux_zero (m : ℕ) (lam t : ℝ) :
    siteTransferZeroAux m lam t 0 = 1 := rfl

/-- Step case `k + 1` of `siteTransferZeroAux`. -/
@[simp] theorem siteTransferZeroAux_succ (m : ℕ) (lam t : ℝ) (k : ℕ) :
    siteTransferZeroAux m lam t (k + 1) =
      siteTransferMatrix m lam t (k : ℤ) * siteTransferZeroAux m lam t k := rfl

private lemma evalSymbolTransfer_take_aux {m n : ℕ} (hm : 1 ≤ m) (lam t : ℝ) :
    ∀ k ≤ (2 * m) ^ n,
      evalSymbolTransfer lam t ((gtmIterWord m n).take k) = siteTransferZeroAux m lam t k := by
  intro k hk; induction k with
  | zero => simp [siteTransferZeroAux]
  | succ k ih =>
    have hk_lt : k < (gtmIterWord m n).length := by rw [length_gtmIterWord]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
      evalSymbolTransfer_append, evalSymbolTransfer_cons, evalSymbolTransfer_nil, one_mul,
      ih (by omega), siteTransferZeroAux, siteTransferMatrix_eq_letterTransferMatrix,
      gtmSeq_nonneg_eq_getElem (n := n) hm (by omega)]

/-- Agreement of `siteTransferZeroAux m lam t ((2 * m) ^ n)` with the dynamical matrix $M_n(t)$. -/
theorem siteTransferZeroAux_eq_matM {m n : ℕ} (hm : 1 ≤ m) (lam t : ℝ) :
    siteTransferZeroAux m lam t ((2 * m) ^ n) = matM m lam t n := by
  have h := evalSymbolTransfer_take_aux hm lam t ((2 * m) ^ n) le_rfl
  rw [List.take_of_length_le (by rw [length_gtmIterWord])] at h
  exact h.symm.trans (evalSymbolTransfer_gtmIterWord m lam t n)

private lemma memℓp_of_finset_support {f : ℤ → ℂ} {S : Finset ℤ}
    (hf : ∀ n : ℤ, n ∉ S → f n = 0) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hf n hn]

private lemma tsum_norm_sq_eq_finset_sum {ψ : ℓ²ℤ} {S : Finset ℤ}
    (hψ : ∀ n : ℤ, n ∉ S → ψ n = 0) : ‖ψ‖ ^ 2 = ∑ n ∈ S, ‖ψ n‖ ^ 2 := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  rw [hnorm, tsum_eq_sum fun n hn ↦ by simp [hψ n hn]]

private lemma finset_sum_Ico_zero_eq_range (N : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Ico 0 (N : ℤ), f n = ∑ j ∈ Finset.range N, f (j : ℤ) :=
  (Finset.sum_bij (fun (j : ℕ) _ ↦ (j : ℤ))
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ by
      rw [Finset.mem_Ico] at hn; exact ⟨n.toNat, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma dist_spectrum_le_of_mem_sigmaSet {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) {lam t : ℝ}
    (ht : t ∈ sigmaSet m lam k) :
    ∃ t' ∈ spectrum ℝ (gtmHamiltonian m lam), |t' - t| ≤ 8 / (((2 * m) ^ k : ℕ) : ℝ) := by
  let L : ℕ := (2 * m) ^ k
  have hL4 : 4 ≤ L := (by simp; omega : 4 ≤ (2 * m) ^ 1).trans (Nat.pow_le_pow_right (by omega) hk)
  have hL_pos_nat : 0 < L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
  let M_R : Matrix (Fin 2) (Fin 2) ℝ := matM m lam t k
  let M_C : Mat2ℂ := M_R.map (algebraMap ℝ ℂ)
  have hMC_det : M_C.det = 1 := by
    have hdetR : M_R.det = 1 := det_matM m lam t k
    simpa [M_C, RingHom.mapMatrix_apply, hdetR] using (RingHom.map_det (algebraMap ℝ ℂ) M_R).symm
  have hMC_tr : M_C.trace = (traceX m lam t k : ℂ) := by
    rw [traceX_eq_trace_matM]; simp [M_C, M_R, Matrix.trace_fin_two]
  obtain ⟨μ, hμ_norm, hμ_root⟩ := exists_unit_eigenvalue_of_abs_trace_le_two ht
  obtain ⟨v, hv_ne, hMv⟩ :=
    exists_eigenvector_sl2_vec ⟨M_C, hMC_det⟩ μ (by rw [hMC_tr]; exact hμ_root)
  let T_C : ℤ → Mat2ℂ := fun n ↦ (siteTransferMatrix m lam t n).map (algebraMap ℝ ℂ)
  let U : ℕ → Fin 2 → ℂ := Nat.rec v fun j prev ↦ (T_C (j : ℤ)).mulVec prev
  let u : ℕ → ℂ := fun j ↦ U j 0
  have hU_succ : ∀ j : ℕ, U (j + 1) = (T_C (j : ℤ)).mulVec (U j) := fun _ ↦ rfl
  have hU_prod : ∀ j : ℕ, U j =
      ((siteTransferZeroAux m lam t j).map (algebraMap ℝ ℂ)).mulVec v := by
    intro j; induction j with
    | zero =>
      ext i; fin_cases i <;>
        simp [U, siteTransferZeroAux, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | succ j ih =>
      rw [hU_succ, ih, Matrix.mulVec_mulVec]; congr 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [T_C, siteTransferZeroAux, Matrix.mul_apply, Fin.sum_univ_two]
  have hUL : U L = μ • U 0 := by
    change U L = μ • v; rw [hU_prod L, siteTransferZeroAux_eq_matM (by omega) lam t]; exact hMv
  have hU_shift : ∀ j ≤ L, U (L + j) = μ • U j := by
    intro j hj; induction j with
    | zero => simpa using hUL
    | succ j ih =>
      have hjL : j < L := by omega
      have hseq : gtmSeq m ((L + j : ℕ) : ℤ) = gtmSeq m (j : ℤ) := by
        rw [gtmSeq_right_second_block hm hk hjL, gtmSeq_right_first_block hm hk hjL]
      have hT_eq : T_C ((L + j : ℕ) : ℤ) = T_C (j : ℤ) := by
        ext a b; simp only [T_C, Matrix.map_apply, siteTransferMatrix_eq_letterTransferMatrix, hseq]
      rw [show L + (j + 1) = (L + j) + 1 by omega, hU_succ, hT_eq, ih hjL.le,
        Matrix.mulVec_smul, ← hU_succ]
  have hu_norm_shift : ∀ j ≤ L, ‖u (L + j)‖ = ‖u j‖ := fun j hj ↦ by
    have h : u (L + j) = μ * u j := by
      simpa [u, Pi.smul_apply, smul_eq_mul] using congrFun (hU_shift j hj) 0
    rw [h, norm_mul, hμ_norm, one_mul]
  have hu_eq : ∀ j : ℕ, 1 ≤ j → u (j + 1) + u (j - 1) +
      ((lam : ℂ) * (gtmPotentialSeq m (j : ℤ) : ℂ) - (t : ℂ)) * u j = 0 := by
    intro j hj1
    have h1 : U j 1 = u (j - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simpa [T_C, siteTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u] using
        congrFun (hU_succ r) 1
    have h0 : u (j + 1) = ((t - lam * gtmPotentialSeq m (j : ℤ) : ℝ) : ℂ) * u j +
        ((-1 : ℝ) : ℂ) * u (j - 1) := by
      simpa [T_C, siteTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, h1] using
        congrFun (hU_succ j) 0
    push_cast at h0; linear_combination h0
  let χ : ℤ → ℝ := fun n ↦ if 0 ≤ n ∧ n < (L : ℤ) then (n : ℝ) / (L : ℝ)
    else if (L : ℤ) ≤ n ∧ n < 2 * (L : ℤ) then ((2 * (L : ℤ) - n : ℤ) : ℝ) / (L : ℝ) else 0
  have hχ_nonpos : ∀ {n : ℤ}, n ≤ 0 → χ n = 0 := fun {n} hn ↦ by
    dsimp [χ]; split_ifs with h1 h2
    · obtain rfl : n = 0 := by omega
      simp
    · omega
    · rfl
  have hχ_ge_twoL : ∀ {n : ℤ}, 2 * (L : ℤ) ≤ n → χ n = 0 := fun {n} hn ↦ by
    dsimp [χ]; split_ifs <;> linarith
  have hχ_first : ∀ j ≤ L, χ (j : ℤ) = (j : ℝ) / (L : ℝ) := fun j hj ↦ by
    dsimp [χ]; split_ifs with h1 h2
    · rfl
    · obtain rfl : j = L := by omega
      push_cast; ring
    · omega
  have hχ_second : ∀ j ≤ L, χ ((L + j : ℕ) : ℤ) = ((L : ℝ) - (j : ℝ)) / (L : ℝ) := fun j hj ↦ by
    dsimp [χ]; split_ifs with h1 h2
    · omega
    · push_cast; ring
    · obtain rfl : j = L := by omega
      simp
  have hχ_lip : ∀ n : ℤ, |χ (n + 1) - χ n| ≤ 1 / (L : ℝ) := fun n ↦ by
    dsimp only [χ]; split_ifs with h1 h2 h3 h4 h5 h6
    · push_cast; rw [show ((n : ℝ) + 1) / (L : ℝ) - (n : ℝ) / (L : ℝ) = 1 / (L : ℝ) by ring,
        abs_of_pos (by positivity)]
    · omega
    · obtain rfl : n = -1 := by omega
      simp
    · obtain rfl : n = (L : ℤ) - 1 := by omega
      push_cast; rw [show (2 * (L : ℝ) - ((L : ℝ) - 1 + 1)) / (L : ℝ) - ((L : ℝ) - 1) / (L : ℝ) =
        1 / (L : ℝ) by ring, abs_of_pos (by positivity)]
    · push_cast
      rw [show (2 * (L : ℝ) - ((n : ℝ) + 1)) / (L : ℝ) - (2 * (L : ℝ) - (n : ℝ)) / (L : ℝ) =
        -(1 / (L : ℝ)) by ring, abs_neg, abs_of_pos (by positivity)]
    · omega
    · omega
    · obtain rfl : n = 2 * (L : ℤ) - 1 := by omega
      push_cast
      rw [show (0 : ℝ) - (2 * (L : ℝ) - (2 * (L : ℝ) - 1)) / (L : ℝ) = -(1 / (L : ℝ)) by ring,
        abs_neg, abs_of_pos (by positivity)]
    · simp only [sub_self, abs_zero]; positivity
  let ψ : ℓ²ℤ := ⟨fun n : ℤ ↦ if 0 ≤ n then (χ n : ℂ) * u n.toNat else 0,
    memℓp_of_finset_support (S := Finset.Ico 1 (2 * (L : ℤ))) fun n hn ↦ by
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn with hlt1 | hge2L
      · by_cases hn0 : 0 ≤ n <;> simp [hn0, hχ_nonpos (by omega : n ≤ 0)]
      · simp [show 0 ≤ n by omega, hχ_ge_twoL hge2L]⟩
  have hψ_eq : ∀ n : ℤ, ψ n = (χ n : ℂ) * u n.toNat := fun n ↦ by
    change (if 0 ≤ n then (χ n : ℂ) * u n.toNat else 0) = _; split_ifs with hn
    · rfl
    · rw [hχ_nonpos (by omega : n ≤ 0), Complex.ofReal_zero, zero_mul]
  have hψ_supp : ∀ n : ℤ, n ∉ Finset.Ico 1 (2 * (L : ℤ)) → ψ n = 0 := fun n hn ↦ by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn; rw [hψ_eq]
    rcases hn with hlt1 | hge2L
    · rw [hχ_nonpos (by omega : n ≤ 0), Complex.ofReal_zero, zero_mul]
    · rw [hχ_ge_twoL hge2L, Complex.ofReal_zero, zero_mul]
  have hψ_norm_sq : (1 / 2 : ℝ) * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [tsum_norm_sq_eq_finset_sum hψ_supp]
    have hico : Finset.Ico 0 (2 * (L : ℤ)) = insert 0 (Finset.Ico 1 (2 * (L : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 := finset_sum_Ico_zero_eq_range (2 * L) (fun n ↦ ‖ψ n‖ ^ 2)
    rw [Nat.cast_mul, Nat.cast_ofNat, hico, Finset.sum_insert (by simp),
      show ψ 0 = 0 from hψ_supp 0 (by simp), norm_zero, sq, zero_mul, zero_add] at h1
    rw [h1, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have ha0 : 0 ≤ (j : ℝ) / (L : ℝ) := by positivity
    have hb0 : 0 ≤ ((L : ℝ) - (j : ℝ)) / (L : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)) hL_pos.le
    rw [hψ_eq (j : ℤ), hψ_eq ((L + j : ℕ) : ℤ), Int.toNat_natCast, Int.toNat_natCast,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      hχ_first j hj.le, hχ_second j hj.le, abs_of_nonneg ha0, abs_of_nonneg hb0,
      hu_norm_shift j hj.le]
    have hid : ((j : ℝ) / (L : ℝ)) ^ 2 + (((L : ℝ) - (j : ℝ)) / (L : ℝ)) ^ 2 - 1 / 2 =
        2 * ((j : ℝ) / (L : ℝ) - 1 / 2) ^ 2 := by field_simp [hL_pos.ne']; ring
    have hquad : (1 / 2 : ℝ) ≤ ((j : ℝ) / (L : ℝ)) ^ 2 + (((L : ℝ) - (j : ℝ)) / (L : ℝ)) ^ 2 := by
      linarith [sq_nonneg ((j : ℝ) / (L : ℝ) - 1 / 2)]
    nlinarith [sq_nonneg ‖u j‖]
  have hsum_u_pos : 0 < ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 := by
    have h01 : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      by_contra hle
      have hu0 : u 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u 0), norm_nonneg (u 1)])
      have hu1 : u 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u 0), norm_nonneg (u 1)])
      have hv1 : v 1 = 0 := by
        have h : u 1 = ((t - lam * gtmPotentialSeq m (0 : ℤ) : ℝ) : ℂ) * u 0 +
            ((-1 : ℝ) : ℂ) * v 1 := by
          simp [T_C, siteTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, U]
        push_cast at h; rw [hu1, hu0] at h; linear_combination h
      exact hv_ne (funext fun i ↦ by fin_cases i <;> [exact hu0; exact hv1])
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ ‖u j‖ ^ 2)
      (show ({0, 1} : Finset ℕ) ⊆ Finset.range L from fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega)
      fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair (by omega)] at hle; linarith
  have hψ_pos : 0 < ‖ψ‖ := by
    by_contra hle; have h0 : ‖ψ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg ψ); nlinarith
  set S_op : ℓ²ℤ →L[ℂ] ℓ²ℤ := gtmHamiltonian m lam - (t : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)
  have hS_apply : ∀ n : ℤ, S_op ψ n =
      ψ (n + 1) + ψ (n - 1) + ((lam : ℂ) * (gtmPotentialSeq m n : ℂ) - (t : ℂ)) * ψ n := fun n ↦ by
    change (gtmHamiltonian m lam ψ - ((t : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ) n = _
    simp only [lp.coeFn_sub, Pi.sub_apply, gtmHamiltonian_apply, smul_apply,
      lp.coeFn_smul, Pi.smul_apply, one_apply_eq_self, smul_eq_mul]; ring
  have hS_supp : ∀ n : ℤ, n ∉ Finset.Icc 0 (2 * (L : ℤ)) → S_op ψ n = 0 := fun n hn ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn; rw [hS_apply]
    rcases hn with hneg | hgt <;> rw [hψ_supp (n + 1) (by simp only [Finset.mem_Ico]; omega),
        hψ_supp (n - 1) (by simp only [Finset.mem_Ico]; omega),
        hψ_supp n (by simp only [Finset.mem_Ico]; omega)] <;> ring
  have hS_id : ∀ j : ℕ, S_op ψ (j : ℤ) = ((χ ((j : ℤ) + 1) - χ (j : ℤ) : ℝ) : ℂ) * u (j + 1) +
      ((χ ((j : ℤ) - 1) - χ (j : ℤ) : ℝ) : ℂ) * u (j - 1) := fun j ↦ by
    have hvan : (χ (j : ℤ) : ℂ) *
        (u (j + 1) + u (j - 1) + ((lam : ℂ) * (gtmPotentialSeq m (j : ℤ) : ℂ) - (t : ℂ)) * u j) =
        0 := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
      · rw [show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, hχ_nonpos le_rfl, Complex.ofReal_zero, zero_mul]
      · rw [hu_eq j hj1, mul_zero]
    rw [hS_apply, hψ_eq ((j : ℤ) + 1), hψ_eq ((j : ℤ) - 1), hψ_eq (j : ℤ),
      show ((j : ℤ) + 1).toNat = j + 1 by omega, show ((j : ℤ) - 1).toNat = j - 1 by omega,
      Int.toNat_natCast]
    push_cast; linear_combination hvan
  have hd1 : ∀ j : ℕ, ‖((χ ((j : ℤ) + 1) - χ (j : ℤ) : ℝ) : ℂ)‖ ≤ 1 / (L : ℝ) := fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hχ_lip (j : ℤ)
  have hd2 : ∀ j : ℕ, ‖((χ ((j : ℤ) - 1) - χ (j : ℤ) : ℝ) : ℂ)‖ ≤ 1 / (L : ℝ) := fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simpa [sub_add_cancel] using hχ_lip ((j : ℤ) - 1)
  have hS_nat_bd : ∀ j : ℕ,
      ‖S_op ψ (j : ℤ)‖ ^ 2 ≤ (2 / (L : ℝ) ^ 2) * (‖u (j + 1)‖ ^ 2 + ‖u (j - 1)‖ ^ 2) := fun j ↦ by
    have hnorm_le : ‖S_op ψ (j : ℤ)‖ ≤ (1 / (L : ℝ)) * (‖u (j + 1)‖ + ‖u (j - 1)‖) := by
      rw [hS_id]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      linarith [mul_le_mul_of_nonneg_right (hd1 j) (norm_nonneg (u (j + 1))),
        mul_le_mul_of_nonneg_right (hd2 j) (norm_nonneg (u (j - 1)))]
    have hsq1 : ‖S_op ψ (j : ℤ)‖ ^ 2 ≤ (1 / (L : ℝ) ^ 2) * (‖u (j + 1)‖ + ‖u (j - 1)‖) ^ 2 := by
      convert pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2 using 1; ring
    have hsq2 : (‖u (j + 1)‖ + ‖u (j - 1)‖) ^ 2 ≤ 2 * (‖u (j + 1)‖ ^ 2 + ‖u (j - 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u (j + 1)‖ - ‖u (j - 1)‖)]
    exact hsq1.trans ((mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by ring))
  have hS_norm_sq : ‖S_op ψ‖ ^ 2 ≤ (8 / (L : ℝ)) ^ 2 * ‖ψ‖ ^ 2 := by
    rw [tsum_norm_sq_eq_finset_sum hS_supp]
    have hicc : Finset.Icc 0 (2 * (L : ℤ)) = Finset.Ico 0 ((2 * L + 1 : ℕ) : ℤ) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
    rw [hicc, finset_sum_Ico_zero_eq_range (2 * L + 1) (fun n ↦ ‖S_op ψ n‖ ^ 2),
      Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range (2 * L), ‖S_op ψ (j : ℤ)‖ ^ 2 ≤
        (2 / (L : ℝ) ^ 2) * ∑ j ∈ Finset.range (2 * L), (‖u (j + 1)‖ ^ 2 + ‖u (j - 1)‖ ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hS_nat_bd j
    have hlast : ‖S_op ψ ((2 * L : ℕ) : ℤ)‖ ^ 2 ≤ (2 / (L : ℝ) ^ 2) * ‖u (2 * L - 1)‖ ^ 2 := by
      have h0 : ((χ (((2 * L : ℕ) : ℤ) + 1) - χ ((2 * L : ℕ) : ℤ) : ℝ) : ℂ) = 0 := by
        rw [hχ_ge_twoL (by push_cast; omega), hχ_ge_twoL (by push_cast; omega)]; simp
      rw [hS_id (2 * L), h0, zero_mul, zero_add, norm_mul]
      have hle := mul_le_mul_of_nonneg_right (hd2 (2 * L)) (norm_nonneg (u (2 * L - 1)))
      have hsq : (‖((χ (((2 * L : ℕ) : ℤ) - 1) - χ ((2 * L : ℕ) : ℤ) : ℝ) : ℂ)‖ *
          ‖u (2 * L - 1)‖) ^ 2 ≤ (1 / (L : ℝ) ^ 2) * ‖u (2 * L - 1)‖ ^ 2 := by
        convert pow_le_pow_left₀ (by positivity) hle 2 using 1; ring
      exact hsq.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    have h2 : ∑ j ∈ Finset.range (2 * L), (‖u (j + 1)‖ ^ 2 + ‖u (j - 1)‖ ^ 2) +
        ‖u (2 * L - 1)‖ ^ 2 ≤ 4 * ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 := by
      have hback : ∑ k ∈ Finset.range (2 * L - 1), ‖u (k + 1 - 1)‖ ^ 2 =
          ∑ k ∈ Finset.range (2 * L - 1), ‖u k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by simp
      have hsub1 : ∑ x ∈ Finset.range (2 * L), ‖u (x + 1)‖ ^ 2 ≤
          ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 := by
        rw [Finset.sum_range_succ' (fun j ↦ ‖u j‖ ^ 2)]; linarith [sq_nonneg ‖u 0‖]
      have hpart : ∑ k ∈ Finset.range (2 * L - 1), ‖u k‖ ^ 2 ≤
          ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ ‖u j‖ ^ 2)
          (Finset.range_mono (by omega : 2 * L - 1 ≤ 2 * L + 1)) fun _ _ _ ↦ sq_nonneg _
      have hu0_le : ‖u 0‖ ^ 2 ≤ ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 :=
        Finset.single_le_sum (s := Finset.range (2 * L + 1)) (a := 0) (f := fun j ↦ ‖u j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
      have hlast_u : ‖u (2 * L - 1)‖ ^ 2 ≤ ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 :=
        Finset.single_le_sum (s := Finset.range (2 * L + 1)) (a := 2 * L - 1)
          (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
      rw [Finset.sum_add_distrib, show 2 * L = (2 * L - 1) + 1 by omega,
        Finset.sum_range_succ' (fun j ↦ ‖u (j - 1)‖ ^ 2), show (0 : ℕ) - 1 = 0 by rfl,
        show (2 * L - 1) + 1 = 2 * L by omega, hback]
      linarith
    have h3 : ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2 ≤ 3 * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 := by
      rw [Finset.sum_range_succ, two_mul, Finset.sum_range_add]
      have hmid : ∑ j ∈ Finset.range L, ‖u (L + j)‖ ^ 2 = ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; rw [hu_norm_shift j hj.le]
      have hu0_L : ‖u (L + L)‖ ^ 2 ≤ ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 := by
        rw [hu_norm_shift L le_rfl, show L = L + 0 by omega, hu_norm_shift 0 (Nat.zero_le L)]
        exact Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr hL_pos_nat)
      linarith
    have hcomb : ∑ j ∈ Finset.range (2 * L), ‖S_op ψ (j : ℤ)‖ ^ 2 + ‖S_op ψ ((2 * L : ℕ) : ℤ)‖ ^ 2 ≤
        (2 / (L : ℝ) ^ 2) * (4 * ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2) := by
      have ha : (2 / (L : ℝ) ^ 2) * ∑ j ∈ Finset.range (2 * L), (‖u (j + 1)‖ ^ 2 + ‖u (j - 1)‖ ^ 2)
        + (2 / (L : ℝ) ^ 2) * ‖u (2 * L - 1)‖ ^ 2 ≤
          (2 / (L : ℝ) ^ 2) * (4 * ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range L, ‖u j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hL2_nn : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
    calc ∑ j ∈ Finset.range (2 * L), ‖S_op ψ (j : ℤ)‖ ^ 2 + ‖S_op ψ ((2 * L : ℕ) : ℤ)‖ ^ 2
        ≤ (2 / (L : ℝ) ^ 2) * (4 * ∑ j ∈ Finset.range (2 * L + 1), ‖u j‖ ^ 2) := hcomb
      _ ≤ (2 / (L : ℝ) ^ 2) * (4 * (3 * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2)) := by
          nlinarith [show (0 : ℝ) ≤ 2 / (L : ℝ) ^ 2 by positivity]
      _ = (24 * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2) * (1 / (L : ℝ) ^ 2) := by ring
      _ ≤ (32 * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2) * (1 / (L : ℝ) ^ 2) := by nlinarith
      _ = (8 / (L : ℝ)) ^ 2 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range L, ‖u j‖ ^ 2) := by ring
      _ ≤ (8 / (L : ℝ)) ^ 2 * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_left hψ_norm_sq (by positivity)
  let ϕ : ℓ²ℤ := ((‖ψ‖ : ℂ)⁻¹) • ψ
  have hϕ_norm : ‖ϕ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hψ_pos.le,
      inv_mul_cancel₀ hψ_pos.ne']
  have hSϕ_norm : ‖S_op ϕ‖ ≤ 8 / (L : ℝ) := by
    dsimp [ϕ]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hψ_pos.le]
    have h2 : ‖S_op ψ‖ ≤ (8 / (L : ℝ)) * ‖ψ‖ := by
      nlinarith [norm_nonneg (S_op ψ), show (0 : ℝ) ≤ (8 / (L : ℝ)) * ‖ψ‖ by positivity,
        show ((8 / (L : ℝ)) * ‖ψ‖) ^ 2 = (8 / (L : ℝ)) ^ 2 * ‖ψ‖ ^ 2 by ring]
    calc ‖ψ‖⁻¹ * ‖S_op ψ‖ ≤ ‖ψ‖⁻¹ * ((8 / (L : ℝ)) * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hψ_pos.le)
      _ = 8 / (L : ℝ) := by
          rw [← mul_assoc, mul_comm ‖ψ‖⁻¹, mul_assoc, inv_mul_cancel₀ hψ_pos.ne', mul_one]
  exact exists_mem_spectrum_near_of_approx_eigenvector (isSelfAdjoint_gtmHamiltonian m lam)
    (by positivity) hϕ_norm hSϕ_norm

/-- **Lower spectral inclusion**: for $m \ge 2$ and $\lambda \in \mathbb{R}$, every point lying in
infinitely many trace-band sets $\sigma_k$ belongs to $\sigma(H_{m,\lambda})$. -/
theorem iInter_iUnion_sigmaSet_subset_spectrum {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    (⋂ n : {n : ℕ // 1 ≤ n}, ⋃ k ≥ n.1, sigmaSet m lam k) ⊆ spectrum ℝ (gtmHamiltonian m lam) := by
  intro t ht
  rw [← (isCompact_spectrum_gtmHamiltonian m lam).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
  have htN := Set.mem_iInter.mp ht ⟨N + 1, by omega⟩
  simp only [Set.mem_iUnion, exists_prop] at htN
  obtain ⟨k, hkN, htk⟩ := htN
  obtain ⟨t', ht'_spec, ht'_dist⟩ := dist_spectrum_le_of_mem_sigmaSet hm (by omega : 1 ≤ k) htk
  refine ⟨t', ht'_spec, ?_⟩; rw [Real.dist_eq, abs_sub_comm]
  have hpow : (N + 1 : ℝ) ≤ ((2 * m) ^ k : ℕ) := by
    have h1 : N + 1 ≤ 2 ^ (N + 1) := (Nat.lt_two_pow_self (n := N + 1)).le
    exact_mod_cast h1.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hkN))
  have hL_pos : (0 : ℝ) < (((2 * m) ^ k : ℕ) : ℝ) := by
    linarith [show (0 : ℝ) < N + 1 by positivity]
  have h8L : 8 / (((2 * m) ^ k : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hL_pos]
    have h8 : 8 < ε * (N : ℝ) := by
      linarith [(div_lt_iff₀ hε).mp hN, show (N : ℝ) * ε = ε * (N : ℝ) by ring]
    nlinarith
  exact ht'_dist.trans_lt h8L

/-- **SNS limit-set spectral inclusion**: for $m \ge 2$ and $\lambda \in \mathbb{R}$, if every
level-$n$ interval ($n \ge 1$) of $(\mathcal{I}_n)_{n \ge 1}$ lies in $\sigma_k$ for some
$k \ge n$, then its limit set is contained in $\sigma(H_{m,\lambda})$. -/
theorem snsLimitSet_subset_spectrum_of_subset_sigmaSet {m : ℕ} (hm : 2 ≤ m) (lam : ℝ)
    {ℐ : ℕ → Set (Set ℝ)}
    (hsub : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ k : ℕ, n ≤ k ∧ I ⊆ sigmaSet m lam k) :
    snsLimitSet ℐ ⊆ spectrum ℝ (gtmHamiltonian m lam) := by
  refine Set.Subset.trans (fun t ht ↦ ?_) (iInter_iUnion_sigmaSet_subset_spectrum hm lam)
  rw [Set.mem_iInter]; rintro ⟨n, hn⟩
  obtain ⟨I, hI, htI⟩ := mem_snsLimitSet_iff.mp ht n hn
  obtain ⟨k, hnk, hIk⟩ := hsub n hn I hI
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hnk, hIk htI⟩⟩

end Papers.arxiv_2202_08592
