module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.NoncommutativeChern
public import Papers.arxiv_2211_04510.ExpDecayOperators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Patch-Grid Partition, Matrix Decay Algebra, and Patch Trace Approximation (Appendix B)

Formalizes the spatial patch-grid partition (`patchGrid`, `patchFinset`), quantitative slow-varying
Taylor remainder bounds, the `MatrixExpBound` off-diagonal exponential decay algebra, and the
patch trace approximation $2\pi i \sum_{j \in \mathrm{patch}} \langle j | [P (x/\Delta) P,
P (y/\Delta) P] | j \rangle = \nu(P) + O(1/\Delta)$ (Appendix B, Eqs. B.4–B.5). The patch-wise
gradient linearization, bulk Jacobian integral limits, and smooth-to-sharp edge reduction are
formalized in `SmoothChernSharp`.

## Main declarations

- `patchFinset`, `patchGrid`, `patchCorner`, `patchBox`: square lattice patches of side $\Delta$.
- `SlowVaryingFn.mul`, `SlowVaryingFn.pow`, `SlowVaryingFn.taylor_remainder_le`: slow-varying
  function algebra and second-order Taylor remainder bounds.
- `MatrixExpBound`: explicit exponential off-diagonal decay bounds with closure under operator
  algebra and commutators with Lipschitz diagonal operators.
- `patchRampComm`, `isTraceClassOp_patchRampComm`, `patchSmoothRamp_trace_approx`: patch ramp
  commutator, its trace-class property, and explicit $O(1/\Delta)$ trace approximation
  (Eqs. B.4–B.5).

## Source correspondence

`main.tex`, Appendix B (,
Eqs. B.4–B.5).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Patch-grid geometry and diagonal operator bounds -/

section PatchGrid

/-- Finite lattice patch of side length `Δ : ℕ` at patch coordinate `k : ℤ × ℤ`. -/
def patchFinset (Δ : ℕ) (k : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico (k.1 * Δ) ((k.1 + 1) * Δ) ×ˢ Finset.Ico (k.2 * Δ) ((k.2 + 1) * Δ)

/-- Lattice patch as a subset of `ℤ × ℤ`. -/
def patchGrid (Δ : ℕ) (k : ℤ × ℤ) : Set (ℤ × ℤ) :=
  ↑(patchFinset Δ k)

/-- Lower-left corner of patch `k` of side length `Δ` in `ℝ × ℝ`. -/
def patchCorner (Δ : ℕ) (k : ℤ × ℤ) : ℝ × ℝ :=
  ((k.1 * Δ : ℤ), (k.2 * Δ : ℤ))

/-- Continuous closed square `[k.1 * Δ, (k.1 + 1) * Δ] × [k.2 * Δ, (k.2 + 1) * Δ]` in `ℝ × ℝ`. -/
def patchBox (Δ : ℕ) (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((k.1 * Δ : ℤ) : ℝ) (((k.1 + 1) * Δ : ℤ) : ℝ) ×ˢ
    Set.Icc ((k.2 * Δ : ℤ) : ℝ) (((k.2 + 1) * Δ : ℤ) : ℝ)

theorem patchFinset_def (Δ : ℕ) (k : ℤ × ℤ) :
    patchFinset Δ k =
      Finset.Ico (k.1 * Δ) ((k.1 + 1) * Δ) ×ˢ Finset.Ico (k.2 * Δ) ((k.2 + 1) * Δ) := by
  rw [patchFinset]

theorem patchCorner_def (Δ : ℕ) (k : ℤ × ℤ) :
    patchCorner Δ k = (((k.1 * Δ : ℤ) : ℝ), ((k.2 * Δ : ℤ) : ℝ)) := by
  rw [patchCorner]

theorem patchBox_def (Δ : ℕ) (k : ℤ × ℤ) :
    patchBox Δ k =
      Set.Icc ((k.1 * Δ : ℤ) : ℝ) (((k.1 + 1) * Δ : ℤ) : ℝ) ×ˢ
        Set.Icc ((k.2 * Δ : ℤ) : ℝ) (((k.2 + 1) * Δ : ℤ) : ℝ) := by
  rw [patchBox]

theorem mem_patchFinset_iff (Δ : ℕ) (k p : ℤ × ℤ) :
    p ∈ patchFinset Δ k ↔
      k.1 * Δ ≤ p.1 ∧ p.1 < (k.1 + 1) * Δ ∧ k.2 * Δ ≤ p.2 ∧ p.2 < (k.2 + 1) * Δ := by
  simp only [patchFinset, Finset.mem_product, Finset.mem_Ico]
  tauto

theorem mem_patchGrid_iff (Δ : ℕ) (k p : ℤ × ℤ) :
    p ∈ patchGrid Δ k ↔
      k.1 * Δ ≤ p.1 ∧ p.1 < (k.1 + 1) * Δ ∧ k.2 * Δ ≤ p.2 ∧ p.2 < (k.2 + 1) * Δ := by
  rw [patchGrid, Finset.mem_coe, mem_patchFinset_iff]

theorem patchFinset_card (Δ : ℕ) (k : ℤ × ℤ) :
    (patchFinset Δ k).card = Δ ^ 2 := by
  rw [patchFinset, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h1 : (k.1 + 1) * (Δ : ℤ) - k.1 * Δ = Δ := by ring
  have h2 : (k.2 + 1) * (Δ : ℤ) - k.2 * Δ = Δ := by ring
  rw [h1, h2, Int.toNat_natCast, sq]

theorem patchGrid_disjoint {Δ : ℕ} {k₁ k₂ : ℤ × ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (patchGrid Δ k₁) (patchGrid Δ k₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_patchGrid_iff] at hp₁ hp₂
  have hΔ : (0 : ℤ) < Δ := by
    by_contra h0
    have : (Δ : ℤ) ≤ 0 := not_lt.mp h0
    have : (Δ : ℤ) = 0 := le_antisymm this (Int.natCast_nonneg Δ)
    rw [this] at hp₁
    omega
  have hx : k₁.1 = k₂.1 := by nlinarith
  have hy : k₁.2 = k₂.2 := by nlinarith
  exact hne (Prod.ext hx hy)

theorem exists_unique_patch_of_pos {Δ : ℕ} (hΔ : 0 < Δ) (p : ℤ × ℤ) :
    ∃! k : ℤ × ℤ, p ∈ patchGrid Δ k := by
  have hΔz : (0 : ℤ) < Δ := Int.natCast_pos.mpr hΔ
  refine ⟨(p.1 / Δ, p.2 / Δ), ?_, ?_⟩
  · dsimp only
    rw [mem_patchGrid_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Int.mul_ediv_self_le hΔz.ne'
    · rw [add_mul, one_mul, mul_comm (p.1 / Δ) Δ]
      exact Int.lt_mul_ediv_self_add hΔz
    · rw [mul_comm]; exact Int.mul_ediv_self_le hΔz.ne'
    · rw [add_mul, one_mul, mul_comm (p.2 / Δ) Δ]
      exact Int.lt_mul_ediv_self_add hΔz
  · intro k hk
    by_contra hne
    exact Set.disjoint_left.mp (patchGrid_disjoint hne) hk (by
      rw [mem_patchGrid_iff]
      refine ⟨by rw [mul_comm]; exact Int.mul_ediv_self_le hΔz.ne',
        by rw [add_mul, one_mul, mul_comm (p.1 / Δ) Δ]; exact Int.lt_mul_ediv_self_add hΔz,
        by rw [mul_comm]; exact Int.mul_ediv_self_le hΔz.ne',
        by rw [add_mul, one_mul, mul_comm (p.2 / Δ) Δ]; exact Int.lt_mul_ediv_self_add hΔz⟩)

theorem patchGrid_iUnion {Δ : ℕ} (hΔ : 0 < Δ) :
    (⋃ k : ℤ × ℤ, patchGrid Δ k) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk, _⟩ := exists_unique_patch_of_pos hΔ p
  exact ⟨k, hk⟩

end PatchGrid

section DiagAlgebra

theorem diagMulOp_const {σ : Type*} (c : ℝ) :
    (diagMulOp (fun _ : ℝ × ℝ ↦ c) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = (c : ℂ) • 1 := by
  ext ψ j
  rw [diagMulOp_apply (f := fun _ : ℝ × ℝ ↦ c) ⟨|c|, fun _ ↦ le_rfl⟩]
  simp only [smul_eq_mul, smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply]

theorem diagMulOp_add {σ : Type*} {f g : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ M) :
    (diagMulOp (fun p ↦ f p + g p) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      diagMulOp f + diagMulOp g := by
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  have hfg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p + g p| ≤ M :=
    ⟨M₁ + M₂, fun p ↦ (abs_add_le _ _).trans (add_le_add (hM₁ p) (hM₂ p))⟩
  ext ψ j
  simp only [add_apply, lp.coeFn_add, Pi.add_apply,
    diagMulOp_apply hfg, diagMulOp_apply ⟨M₁, hM₁⟩, diagMulOp_apply ⟨M₂, hM₂⟩,
    smul_eq_mul, Complex.ofReal_add]
  ring

theorem diagMulOp_sub {σ : Type*} {f g : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ M) :
    (diagMulOp (fun p ↦ f p - g p) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      diagMulOp f - diagMulOp g := by
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  have hfg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p - g p| ≤ M :=
    ⟨M₁ + M₂, fun p ↦ (abs_sub _ _).trans (add_le_add (hM₁ p) (hM₂ p))⟩
  ext ψ j
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
    diagMulOp_apply hfg, diagMulOp_apply ⟨M₁, hM₁⟩, diagMulOp_apply ⟨M₂, hM₂⟩,
    smul_eq_mul, Complex.ofReal_sub]
  ring

theorem diagMulOp_mul {σ : Type*} {f g : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ M) :
    (diagMulOp (fun p ↦ f p * g p) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      diagMulOp f * diagMulOp g := by
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ (0, 0))
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (0, 0))
  have hfg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p * g p| ≤ M :=
    ⟨M₁ * M₂, fun p ↦ by rw [abs_mul]; exact mul_le_mul (hM₁ p) (hM₂ p) (abs_nonneg _) hM₁0⟩
  ext ψ j
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    diagMulOp_apply hfg, diagMulOp_apply ⟨M₁, hM₁⟩, diagMulOp_apply ⟨M₂, hM₂⟩,
    smul_eq_mul, Complex.ofReal_mul]
  ring

end DiagAlgebra

section SlowVaryingMVT

private lemma partialX_add_fun {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p := by
  rw [partialX_def, partialX_def, partialX_def]
  have hf1 : HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 :=
    (hf.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  have hg1 : HasDerivAt (fun x ↦ g (x, p.2)) (deriv (fun x ↦ g (x, p.2)) p.1) p.1 :=
    (hg.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  exact (hf1.add hg1).deriv

private lemma partialY_add_fun {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialY (fun q ↦ f q + g q) p = partialY f p + partialY g p := by
  rw [partialY_def, partialY_def, partialY_def]
  have hf1 : HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 :=
    (hf.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  have hg1 : HasDerivAt (fun y ↦ g (p.1, y)) (deriv (fun y ↦ g (p.1, y)) p.2) p.2 :=
    (hg.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  exact (hf1.add hg1).deriv

private lemma partialX_mul_fun {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  rw [partialX_def, partialX_def, partialX_def]
  have hf1 : HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 :=
    (hf.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  have hg1 : HasDerivAt (fun x ↦ g (x, p.2)) (deriv (fun x ↦ g (x, p.2)) p.1) p.1 :=
    (hg.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  exact (hf1.mul hg1).deriv

private lemma partialY_mul_fun {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p := by
  rw [partialY_def, partialY_def, partialY_def]
  have hf1 : HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 :=
    (hf.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  have hg1 : HasDerivAt (fun y ↦ g (p.1, y)) (deriv (fun y ↦ g (p.1, y)) p.2) p.2 :=
    (hg.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  exact (hf1.mul hg1).deriv

/-- Product of two unit-scale slow-varying functions. -/
def SlowVaryingFn.mul (f g : SlowVaryingFn 1) : SlowVaryingFn 1 where
  toFun p := f.toFun p * g.toFun p
  scale_pos := one_pos
  contDiff := f.contDiff.mul g.contDiff
  bound₀ := f.bound₀ * g.bound₀
  bound₁ := f.bound₁ * g.bound₀ + f.bound₀ * g.bound₁
  bound₂ := f.bound₂ * g.bound₀ + 2 * (f.bound₁ * g.bound₁) + f.bound₀ * g.bound₂
  bound₀_nonneg := mul_nonneg f.bound₀_nonneg g.bound₀_nonneg
  bound₁_nonneg := add_nonneg (mul_nonneg f.bound₁_nonneg g.bound₀_nonneg)
    (mul_nonneg f.bound₀_nonneg g.bound₁_nonneg)
  bound₂_nonneg := by
    have := f.bound₀_nonneg; have := f.bound₁_nonneg; have := f.bound₂_nonneg
    have := g.bound₀_nonneg; have := g.bound₁_nonneg; have := g.bound₂_nonneg
    positivity
  norm_le p := by
    rw [abs_mul]
    exact mul_le_mul (f.norm_le p) (g.norm_le p) (abs_nonneg _) f.bound₀_nonneg
  partialX_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hg1 := g.contDiff.differentiable (by decide)
    rw [div_one, partialX_mul_fun hf1 hg1]
    have hfx : |partialX f.toFun p| ≤ f.bound₁ := by simpa using f.partialX_le p
    have hgx : |partialX g.toFun p| ≤ g.bound₁ := by simpa using g.partialX_le p
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hfx (g.norm_le p) (abs_nonneg _) f.bound₁_nonneg)
      (mul_le_mul (f.norm_le p) hgx (abs_nonneg _) f.bound₀_nonneg)
  partialY_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hg1 := g.contDiff.differentiable (by decide)
    rw [div_one, partialY_mul_fun hf1 hg1]
    have hfy : |partialY f.toFun p| ≤ f.bound₁ := by simpa using f.partialY_le p
    have hgy : |partialY g.toFun p| ≤ g.bound₁ := by simpa using g.partialY_le p
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hfy (g.norm_le p) (abs_nonneg _) f.bound₁_nonneg)
      (mul_le_mul (f.norm_le p) hgy (abs_nonneg _) f.bound₀_nonneg)
  partialXX_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hg1 := g.contDiff.differentiable (by decide)
    have hpxf := (contDiff_partialX f.contDiff).differentiable one_ne_zero
    have hpxg := (contDiff_partialX g.contDiff).differentiable one_ne_zero
    rw [show partialX (fun q ↦ f.toFun q * g.toFun q) = fun q ↦
        partialX f.toFun q * g.toFun q + f.toFun q * partialX g.toFun q from
        funext (partialX_mul_fun hf1 hg1),
      partialX_add_fun (hpxf.fun_mul hg1) (hf1.fun_mul hpxg),
      partialX_mul_fun hpxf hg1, partialX_mul_fun hf1 hpxg, one_pow, div_one]
    have h1 := f.partialXX_le p; have h2 := f.partialX_le p; have h3 := f.norm_le p
    have h4 := g.partialXX_le p; have h5 := g.partialX_le p; have h6 := g.norm_le p
    simp only [one_pow, div_one] at h1 h2 h4 h5
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    have hA := mul_le_mul h1 h6 (abs_nonneg _) f.bound₂_nonneg
    have hB := mul_le_mul h2 h5 (abs_nonneg _) f.bound₁_nonneg
    have hC := mul_le_mul h3 h4 (abs_nonneg _) f.bound₀_nonneg
    linarith
  partialXY_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hg1 := g.contDiff.differentiable (by decide)
    have hpyf := (contDiff_partialY f.contDiff).differentiable one_ne_zero
    have hpyg := (contDiff_partialY g.contDiff).differentiable one_ne_zero
    rw [show partialY (fun q ↦ f.toFun q * g.toFun q) = fun q ↦
        partialY f.toFun q * g.toFun q + f.toFun q * partialY g.toFun q from
        funext (partialY_mul_fun hf1 hg1),
      partialX_add_fun (hpyf.fun_mul hg1) (hf1.fun_mul hpyg),
      partialX_mul_fun hpyf hg1, partialX_mul_fun hf1 hpyg, one_pow, div_one]
    have h1 := f.partialXY_le p; have h2 := f.partialX_le p; have h3 := f.partialY_le p
    have h4 := f.norm_le p; have h5 := g.partialXY_le p; have h6 := g.partialX_le p
    have h7 := g.partialY_le p; have h8 := g.norm_le p
    simp only [one_pow, div_one] at h1 h2 h3 h5 h6 h7
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    have hA := mul_le_mul h1 h8 (abs_nonneg _) f.bound₂_nonneg
    have hB := mul_le_mul h3 h6 (abs_nonneg _) f.bound₁_nonneg
    have hC := mul_le_mul h2 h7 (abs_nonneg _) f.bound₁_nonneg
    have hD := mul_le_mul h4 h5 (abs_nonneg _) f.bound₀_nonneg
    linarith
  partialYY_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hg1 := g.contDiff.differentiable (by decide)
    have hpyf := (contDiff_partialY f.contDiff).differentiable one_ne_zero
    have hpyg := (contDiff_partialY g.contDiff).differentiable one_ne_zero
    rw [show partialY (fun q ↦ f.toFun q * g.toFun q) = fun q ↦
        partialY f.toFun q * g.toFun q + f.toFun q * partialY g.toFun q from
        funext (partialY_mul_fun hf1 hg1),
      partialY_add_fun (hpyf.fun_mul hg1) (hf1.fun_mul hpyg),
      partialY_mul_fun hpyf hg1, partialY_mul_fun hf1 hpyg, one_pow, div_one]
    have h1 := f.partialYY_le p; have h2 := f.partialY_le p; have h3 := f.norm_le p
    have h4 := g.partialYY_le p; have h5 := g.partialY_le p; have h6 := g.norm_le p
    simp only [one_pow, div_one] at h1 h2 h4 h5
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    have hA := mul_le_mul h1 h6 (abs_nonneg _) f.bound₂_nonneg
    have hB := mul_le_mul h2 h5 (abs_nonneg _) f.bound₁_nonneg
    have hC := mul_le_mul h3 h4 (abs_nonneg _) f.bound₀_nonneg
    linarith

@[simp]
theorem SlowVaryingFn.mul_apply (f g : SlowVaryingFn 1) (p : ℝ × ℝ) :
    (f.mul g).toFun p = f.toFun p * g.toFun p := by
  rw [SlowVaryingFn.mul]

/-- Constant unit-scale slow-varying function. -/
def SlowVaryingFn.const (c : ℝ) : SlowVaryingFn 1 where
  toFun _ := c
  scale_pos := one_pos
  contDiff := contDiff_const
  bound₀ := |c|
  bound₁ := 0
  bound₂ := 0
  bound₀_nonneg := abs_nonneg _
  bound₁_nonneg := le_rfl
  bound₂_nonneg := le_rfl
  norm_le _ := le_rfl
  partialX_le p := by simp [partialX_def]
  partialY_le p := by simp [partialY_def]
  partialXX_le p := by simp [partialX_def]
  partialXY_le p := by simp [partialX_def, partialY_def]
  partialYY_le p := by simp [partialY_def]

@[simp]
theorem SlowVaryingFn.const_apply (c : ℝ) (p : ℝ × ℝ) :
    (SlowVaryingFn.const c).toFun p = c := by
  rw [SlowVaryingFn.const]

/-- Power of a unit-scale slow-varying function. -/
def SlowVaryingFn.pow (f : SlowVaryingFn 1) : ℕ → SlowVaryingFn 1
  | 0 => SlowVaryingFn.const 1
  | n + 1 => (f.pow n).mul f

@[simp]
theorem SlowVaryingFn.pow_apply (f : SlowVaryingFn 1) (n : ℕ) (p : ℝ × ℝ) :
    (f.pow n).toFun p = (f.toFun p) ^ n := by
  induction n with
  | zero => simp [SlowVaryingFn.pow]
  | succ n ih => simp [SlowVaryingFn.pow, ih, pow_succ]

theorem abs_sub_le_of_partial_bound {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    {Bx By : ℝ} (hBx : ∀ p, |partialX g p| ≤ Bx) (hBy : ∀ p, |partialY g p| ≤ By)
    (p q : ℝ × ℝ) :
    |g p - g q| ≤ Bx * |p.1 - q.1| + By * |p.2 - q.2| := by
  have hx : |g (p.1, p.2) - g (q.1, p.2)| ≤ Bx * |p.1 - q.1| := by
    have hd : ∀ x : ℝ, DifferentiableAt ℝ (fun t ↦ g (t, p.2)) x := fun x ↦
      (hg.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt
    have hbd : ∀ x ∈ Set.univ, ‖deriv (fun t ↦ g (t, p.2)) x‖ ≤ Bx := fun x _ ↦ by
      rw [Real.norm_eq_abs, ← partialX_def g (x, p.2)]
      exact hBx (x, p.2)
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ hd x) hbd convex_univ (Set.mem_univ q.1) (Set.mem_univ p.1)
    simpa only [Real.norm_eq_abs] using hle
  have hy : |g (q.1, p.2) - g (q.1, q.2)| ≤ By * |p.2 - q.2| := by
    have hd : ∀ y : ℝ, DifferentiableAt ℝ (fun t ↦ g (q.1, t)) y := fun y ↦
      (hg.comp ((differentiable_const q.1).prodMk differentiable_id)).differentiableAt
    have hbd : ∀ y ∈ Set.univ, ‖deriv (fun t ↦ g (q.1, t)) y‖ ≤ By := fun y _ ↦ by
      rw [Real.norm_eq_abs, ← partialY_def g (q.1, y)]
      exact hBy (q.1, y)
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun y _ ↦ hd y) hbd convex_univ (Set.mem_univ q.2) (Set.mem_univ p.2)
    simpa only [Real.norm_eq_abs] using hle
  calc |g p - g q|
      = |(g (p.1, p.2) - g (q.1, p.2)) + (g (q.1, p.2) - g (q.1, q.2))| := by
        congr 1; ring
    _ ≤ |g (p.1, p.2) - g (q.1, p.2)| + |g (q.1, p.2) - g (q.1, q.2)| := abs_add_le _ _
    _ ≤ Bx * |p.1 - q.1| + By * |p.2 - q.2| := add_le_add hx hy

theorem SlowVaryingFn.abs_sub_le {L : ℝ} (f : SlowVaryingFn L) (p q : ℝ × ℝ) :
    |f.toFun p - f.toFun q| ≤ (f.bound₁ / L) * (|p.1 - q.1| + |p.2 - q.2|) := by
  have h := abs_sub_le_of_partial_bound (f.contDiff.differentiable (by decide))
    f.partialX_le f.partialY_le p q
  exact h.trans_eq (by ring)

theorem SlowVaryingFn.taylor_remainder_le {L : ℝ} (f : SlowVaryingFn L) (v a j : ℝ × ℝ) :
    |f.toFun a - f.toFun j -
      (partialX f.toFun v * (a.1 - j.1) + partialY f.toFun v * (a.2 - j.2))| ≤
      (f.bound₂ / L ^ 2) *
        (|j.1 - v.1| + |j.2 - v.2| + |a.1 - j.1| + |a.2 - j.2|) *
        (|a.1 - j.1| + |a.2 - j.2|) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ f.toFun p - partialX f.toFun v * p.1 - partialY f.toFun v * p.2
  have hf1 := f.contDiff.differentiable (by decide)
  have hpx := (contDiff_partialX f.contDiff).differentiable one_ne_zero
  have hpy := (contDiff_partialY f.contDiff).differentiable one_ne_zero
  have hg : Differentiable ℝ g :=
    (hf1.sub ((differentiable_const _).mul differentiable_fst)).sub
      ((differentiable_const _).mul differentiable_snd)
  have hgx : ∀ p : ℝ × ℝ, partialX g p = partialX f.toFun p - partialX f.toFun v := fun p ↦ by
    rw [partialX_def, partialX_def]
    have h1 : HasDerivAt (fun x ↦ f.toFun (x, p.2)) (deriv (fun x ↦ f.toFun (x, p.2)) p.1) p.1 :=
      (hf1.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun x ↦ partialX f.toFun v * x) (partialX f.toFun v) p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (partialX f.toFun v)
    have h3 : HasDerivAt (fun _ : ℝ ↦ partialY f.toFun v * p.2) 0 p.1 :=
      hasDerivAt_const p.1 _
    have hcomb := ((h1.sub h2).sub h3).deriv
    rw [sub_zero] at hcomb
    exact hcomb
  have hgy : ∀ p : ℝ × ℝ, partialY g p = partialY f.toFun p - partialY f.toFun v := fun p ↦ by
    rw [partialY_def, partialY_def]
    have h1 : HasDerivAt (fun y ↦ f.toFun (p.1, y)) (deriv (fun y ↦ f.toFun (p.1, y)) p.2) p.2 :=
      (hf1.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ partialX f.toFun v * p.1) 0 p.2 :=
      hasDerivAt_const p.2 _
    have h3 : HasDerivAt (fun y ↦ partialY f.toFun v * y) (partialY f.toFun v) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (partialY f.toFun v)
    have hcomb := ((h1.sub h2).sub h3).deriv
    rw [sub_zero] at hcomb
    exact hcomb
  have hpx_bd : ∀ p : ℝ × ℝ, |partialX g p| ≤
      (f.bound₂ / L ^ 2) * (|p.1 - v.1| + |p.2 - v.2|) := fun p ↦ by
    rw [hgx]
    have h := abs_sub_le_of_partial_bound hpx f.partialXX_le
      (fun q ↦ by rw [← partialXY_eq_partialYX f.contDiff q]; exact f.partialXY_le q) p v
    exact h.trans_eq (by ring)
  have hpy_bd : ∀ p : ℝ × ℝ, |partialY g p| ≤
      (f.bound₂ / L ^ 2) * (|p.1 - v.1| + |p.2 - v.2|) := fun p ↦ by
    rw [hgy]
    have h := abs_sub_le_of_partial_bound hpy f.partialXY_le f.partialYY_le p v
    exact h.trans_eq (by ring)
  set D : ℝ := |j.1 - v.1| + |j.2 - v.2| + |a.1 - j.1| + |a.2 - j.2|
  have hstep1 : |g (a.1, a.2) - g (j.1, a.2)| ≤ (f.bound₂ / L ^ 2 * D) * |a.1 - j.1| := by
    have hd : ∀ t : ℝ, DifferentiableAt ℝ (fun x ↦ g (x, a.2)) t := fun t ↦
      (hg.comp (differentiable_id.prodMk (differentiable_const a.2))).differentiableAt
    have hbd : ∀ x ∈ segment ℝ j.1 a.1,
        ‖deriv (fun t ↦ g (t, a.2)) x‖ ≤ f.bound₂ / L ^ 2 * D := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← partialX_def g (x, a.2)]
      have hx_dist : |x - v.1| ≤ |j.1 - v.1| + |a.1 - j.1| := by
        have hseg := segment_subset_uIcc j.1 a.1 hx
        rw [Set.mem_uIcc] at hseg
        have h1 : |x - j.1| ≤ |a.1 - j.1| := by
          rcases hseg with ⟨hja, hax⟩ | ⟨hax, hja⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self (a.1 - j.1), neg_le_abs (a.1 - j.1)]
        calc |x - v.1| = |(x - j.1) + (j.1 - v.1)| := by congr 1; ring
          _ ≤ |x - j.1| + |j.1 - v.1| := abs_add_le _ _
          _ ≤ |j.1 - v.1| + |a.1 - j.1| := by linarith
      have hy_dist : |a.2 - v.2| ≤ |j.2 - v.2| + |a.2 - j.2| := by
        calc |a.2 - v.2| = |(a.2 - j.2) + (j.2 - v.2)| := by congr 1; ring
          _ ≤ |a.2 - j.2| + |j.2 - v.2| := abs_add_le _ _
          _ = |j.2 - v.2| + |a.2 - j.2| := add_comm _ _
      refine (hpx_bd (x, a.2)).trans ?_
      refine mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) ?_
      have := f.bound₂_nonneg; positivity
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ hd x) hbd (convex_segment j.1 a.1)
      (left_mem_segment ℝ j.1 a.1) (right_mem_segment ℝ j.1 a.1)
    simpa only [Real.norm_eq_abs] using hle
  have hstep2 : |g (j.1, a.2) - g (j.1, j.2)| ≤ (f.bound₂ / L ^ 2 * D) * |a.2 - j.2| := by
    have hd : ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ g (j.1, y)) t := fun t ↦
      (hg.comp ((differentiable_const j.1).prodMk differentiable_id)).differentiableAt
    have hbd : ∀ y ∈ segment ℝ j.2 a.2,
        ‖deriv (fun t ↦ g (j.1, t)) y‖ ≤ f.bound₂ / L ^ 2 * D := fun y hy ↦ by
      rw [Real.norm_eq_abs, ← partialY_def g (j.1, y)]
      have hy_dist : |y - v.2| ≤ |j.2 - v.2| + |a.2 - j.2| := by
        have hseg := segment_subset_uIcc j.2 a.2 hy
        rw [Set.mem_uIcc] at hseg
        have h1 : |y - j.2| ≤ |a.2 - j.2| := by
          rcases hseg with ⟨hja, hay⟩ | ⟨hay, hja⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self (a.2 - j.2), neg_le_abs (a.2 - j.2)]
        calc |y - v.2| = |(y - j.2) + (j.2 - v.2)| := by congr 1; ring
          _ ≤ |y - j.2| + |j.2 - v.2| := abs_add_le _ _
          _ ≤ |j.2 - v.2| + |a.2 - j.2| := by linarith
      refine (hpy_bd (j.1, y)).trans ?_
      refine mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [abs_nonneg (a.1 - j.1)]) ?_
      have := f.bound₂_nonneg; positivity
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun y _ ↦ hd y) hbd (convex_segment j.2 a.2)
      (left_mem_segment ℝ j.2 a.2) (right_mem_segment ℝ j.2 a.2)
    simpa only [Real.norm_eq_abs] using hle
  have hdiff : f.toFun a - f.toFun j -
      (partialX f.toFun v * (a.1 - j.1) + partialY f.toFun v * (a.2 - j.2)) = g a - g j := by
    dsimp only [g]; ring
  rw [hdiff]
  calc |g a - g j|
      = |(g (a.1, a.2) - g (j.1, a.2)) + (g (j.1, a.2) - g (j.1, j.2))| := by
        congr 1; ring
    _ ≤ |g (a.1, a.2) - g (j.1, a.2)| + |g (j.1, a.2) - g (j.1, j.2)| := abs_add_le _ _
    _ ≤ (f.bound₂ / L ^ 2 * D) * |a.1 - j.1| + (f.bound₂ / L ^ 2 * D) * |a.2 - j.2| :=
        add_le_add hstep1 hstep2
    _ = (f.bound₂ / L ^ 2) * D * (|a.1 - j.1| + |a.2 - j.2|) := by ring

end SlowVaryingMVT

section MatrixExpBound

/-- Quantitative exponential off-diagonal decay bound `‖⟪j | T | k⟫‖ ≤ M e^{-r ‖j - k‖₁}` on
`SingleParticleHilbert σ`. -/
def MatrixExpBound {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (M r : ℝ) : Prop :=
  0 ≤ M ∧ 0 < r ∧ ∀ j k : LatticeSite σ,
    ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1)

theorem matrixExpBound_iff {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (M r : ℝ) :
    MatrixExpBound T M r ↔ 0 ≤ M ∧ 0 < r ∧ ∀ j k : LatticeSite σ,
      ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1) := by
  rw [MatrixExpBound]

theorem MatrixExpBound.hasExpDecay {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r : ℝ}
    (h : MatrixExpBound T M r) : HasExpDecay T := by
  rw [hasExpDecay_def]
  exact ⟨M, r, h.1, h.2.1, h.2.2⟩

theorem MatrixExpBound.of_gappedProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    MatrixExpBound P.op P.decayConst (1 / P.corrLength) :=
  ⟨P.decayConst_pos.le, div_pos zero_lt_one P.corrLength_pos, fun j k ↦
    (P.decay j k).trans_eq (by ring_nf)⟩

theorem MatrixExpBound.of_diagMulOp {σ : Type*} {f : ℝ × ℝ → ℝ} {B r : ℝ}
    (hB : 0 ≤ B) (hBd : ∀ p : ℝ × ℝ, |f p| ≤ B) (hr : 0 < r) :
    MatrixExpBound (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) B r := by
  classical
  refine ⟨hB, hr, fun j k ↦ ?_⟩
  rw [diagMulOp_siteBasis ⟨B, hBd⟩ k, inner_smul_right, inner_siteBasis]
  split_ifs with hjk
  · subst hjk
    rw [latDist_self, mul_zero, Real.exp_zero, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hBd _
  · simp only [mul_zero, norm_zero]
    positivity

theorem MatrixExpBound.zero {σ : Type*} {r : ℝ} (hr : 0 < r) :
    MatrixExpBound (0 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) 0 r :=
  ⟨le_rfl, hr, fun _ _ ↦ by simp⟩

theorem MatrixExpBound.neg {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r : ℝ}
    (h : MatrixExpBound T M r) : MatrixExpBound (-T) M r :=
  ⟨h.1, h.2.1, fun j k ↦ by simpa [neg_apply, inner_neg_right, norm_neg] using h.2.2 j k⟩

theorem MatrixExpBound.smul {σ : Type*} (c : ℂ)
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r : ℝ}
    (h : MatrixExpBound T M r) : MatrixExpBound (c • T) (‖c‖ * M) r :=
  ⟨mul_nonneg (norm_nonneg c) h.1, h.2.1, fun j k ↦ by
    rw [smul_apply, inner_smul_right, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2 j k) (norm_nonneg c)⟩

theorem MatrixExpBound.add {σ : Type*}
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M₁ M₂ r : ℝ}
    (hA : MatrixExpBound A M₁ r) (hB : MatrixExpBound B M₂ r) :
    MatrixExpBound (A + B) (M₁ + M₂) r := by
  refine ⟨add_nonneg hA.1 hB.1, hA.2.1, fun j k ↦ ?_⟩
  rw [add_apply, inner_add_right]
  refine (norm_add_le _ _).trans ?_
  calc ‖⟪siteBasis j, A (siteBasis k)⟫_ℂ‖ + ‖⟪siteBasis j, B (siteBasis k)⟫_ℂ‖
      ≤ M₁ * Real.exp (-r * latDist j.1 k.1) + M₂ * Real.exp (-r * latDist j.1 k.1) :=
        add_le_add (hA.2.2 j k) (hB.2.2 j k)
    _ = (M₁ + M₂) * Real.exp (-r * latDist j.1 k.1) := by ring

theorem MatrixExpBound.sub {σ : Type*}
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M₁ M₂ r : ℝ}
    (hA : MatrixExpBound A M₁ r) (hB : MatrixExpBound B M₂ r) :
    MatrixExpBound (A - B) (M₁ + M₂) r := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem MatrixExpBound.mono_rate {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r₁ r₂ : ℝ}
    (h : MatrixExpBound T M r₁) (hr₂ : 0 < r₂) (hle : r₂ ≤ r₁) :
    MatrixExpBound T M r₂ := by
  refine ⟨h.1, hr₂, fun j k ↦ (h.2.2 j k).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.1
  nlinarith [latDist_nonneg j.1 k.1]

theorem MatrixExpBound.mono_const {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M₁ M₂ r : ℝ}
    (h : MatrixExpBound T M₁ r) (hle : M₁ ≤ M₂) : MatrixExpBound T M₂ r :=
  ⟨h.1.trans hle, h.2.1, fun j k ↦ (h.2.2 j k).trans
    (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))⟩

theorem inner_mul_siteBasis_eq {σ : Type*}
    (A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (j k : LatticeSite σ) :
    ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ =
      ∑' a : LatticeSite σ,
        ⟪siteBasis j, A (siteBasis a)⟫_ℂ * ⟪siteBasis a, B (siteBasis k)⟫_ℂ := by
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp A
  have hsum := (siteHilbertBasis σ).hasSum_repr (B (siteBasis k))
  have hmap := hsum.map f f.continuous
  have hval : f (B (siteBasis k)) = ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ := by
    simp [f, ContinuousLinearMap.mul_def]
  rw [← hval, ← hmap.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, mul_comm]

theorem tsum_exp_neg_latDist_eq {σ : Type*} (r : ℝ) (j : LatticeSite σ) :
    (∑' l : LatticeSite σ, Real.exp (-r * latDist l.1 j.1)) =
      ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1) := by
  let e : LatticeSite σ ≃ LatticeSite σ :=
    ⟨fun l ↦ ((l.1.1 + j.1.1, l.1.2 + j.1.2), l.2),
     fun l ↦ ((l.1.1 - j.1.1, l.1.2 - j.1.2), l.2),
     fun l ↦ by ext <;> simp,
     fun l ↦ by ext <;> simp⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  simp [e, latDist_def, latNorm_def]

theorem summable_exp_neg_latDist_site {σ : Type*} [Finite σ] {r : ℝ} (hr : 0 < r)
    (j : LatticeSite σ) :
    Summable fun l : LatticeSite σ ↦ Real.exp (-r * latDist l.1 j.1) := by
  let e : LatticeSite σ ≃ LatticeSite σ :=
    ⟨fun l ↦ ((l.1.1 + j.1.1, l.1.2 + j.1.2), l.2),
     fun l ↦ ((l.1.1 - j.1.1, l.1.2 - j.1.2), l.2),
     fun l ↦ by ext <;> simp,
     fun l ↦ by ext <;> simp⟩
  rw [← e.summable_iff]
  refine (summable_exp_neg_latNorm_site hr).congr fun l ↦ ?_
  simp [e, latDist_def, latNorm_def]

theorem MatrixExpBound.mul {σ : Type*} [Finite σ]
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M₁ M₂ r₁ r₂ : ℝ}
    (hA : MatrixExpBound A M₁ r₁) (hB : MatrixExpBound B M₂ r₂) :
    MatrixExpBound (A * B)
      (M₁ * M₂ * ∑' l : LatticeSite σ, Real.exp (-(min r₁ r₂ / 2) * latNorm l.1))
      (min r₁ r₂ / 2) := by
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hA.2.1 hB.2.1)
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨mul_nonneg (mul_nonneg hA.1 hB.1) hZ_nonneg, hr, fun j k ↦ ?_⟩
  rw [inner_mul_siteBasis_eq]
  have hshift_sum := summable_exp_neg_latDist_site (σ := σ) hr j
  have hterm : ∀ l : LatticeSite σ,
      ‖⟪siteBasis j, A (siteBasis l)⟫_ℂ * ⟪siteBasis l, B (siteBasis k)⟫_ℂ‖ ≤
        (M₁ * M₂ * Real.exp (-r * latDist j.1 k.1)) * Real.exp (-r * latDist l.1 j.1) := by
    intro l
    rw [norm_mul]
    refine (mul_le_mul (hA.2.2 j l) (hB.2.2 l k) (norm_nonneg _)
      (mul_nonneg hA.1 (Real.exp_nonneg _))).trans ?_
    have htri := latDist_triangle j.1 l.1 k.1
    have hdlj : latDist j.1 l.1 = latDist l.1 j.1 := latDist_comm j.1 l.1
    have hdlk : 0 ≤ latDist l.1 k.1 := latDist_nonneg l.1 k.1
    have hr1 : 2 * r ≤ r₁ := by dsimp only [r]; linarith [min_le_left r₁ r₂]
    have hr2 : 2 * r ≤ r₂ := by dsimp only [r]; linarith [min_le_right r₁ r₂]
    calc M₁ * Real.exp (-r₁ * latDist j.1 l.1) * (M₂ * Real.exp (-r₂ * latDist l.1 k.1))
        = M₁ * M₂ * Real.exp (-(r₁ * latDist j.1 l.1 + r₂ * latDist l.1 k.1)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
      _ ≤ M₁ * M₂ * Real.exp (-(r * latDist j.1 k.1 + r * latDist l.1 j.1)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA.1 hB.1)
          nlinarith [latDist_nonneg j.1 l.1]
      _ = (M₁ * M₂ * Real.exp (-r * latDist j.1 k.1)) * Real.exp (-r * latDist l.1 j.1) := by
          have hrearr : -(r * latDist j.1 k.1 + r * latDist l.1 j.1) =
              -r * latDist j.1 k.1 + -r * latDist l.1 j.1 := by ring
          rw [hrearr, Real.exp_add]
          ring
  have hsum_norm : Summable fun l : LatticeSite σ ↦
      ‖⟪siteBasis j, A (siteBasis l)⟫_ℂ * ⟪siteBasis l, B (siteBasis k)⟫_ℂ‖ :=
    (hshift_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (hsum_norm.tsum_le_tsum hterm (hshift_sum.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_exp_neg_latDist_eq r j]
  ring

theorem real_mul_exp_neg_le {t r : ℝ} (hr : 0 < r) :
    t * Real.exp (-r * t) ≤ (2 / r) * Real.exp (-(r / 2) * t) := by
  have hu : (r / 2) * t * Real.exp (-(r / 2) * t) ≤ 1 := by
    have h1 : (r / 2) * t + 1 ≤ Real.exp ((r / 2) * t) := Real.add_one_le_exp _
    have h2 : (r / 2) * t ≤ Real.exp ((r / 2) * t) := by linarith
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h2
  have hexp : Real.exp (-(r / 2) * t) * Real.exp (-(r / 2) * t) = Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t * Real.exp (-r * t)
      = (2 / r) * ((r / 2) * t * Real.exp (-(r / 2) * t)) * Real.exp (-(r / 2) * t) := by
        rw [mul_assoc, mul_assoc, hexp]
        have hne : r ≠ 0 := hr.ne'
        field_simp [hne]
    _ ≤ (2 / r) * 1 * Real.exp (-(r / 2) * t) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (by positivity)) (Real.exp_nonneg _)
    _ = (2 / r) * Real.exp (-(r / 2) * t) := by ring

theorem inner_comm_diagMulOp_gen {σ : Type*}
    (A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    {f : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) (j k : LatticeSite σ) :
    ⟪siteBasis j, ((A * diagMulOp f - diagMulOp f * A :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ((f (k.1.1, k.1.2) - f (j.1.1, j.1.2) : ℝ) : ℂ) * ⟪siteBasis j, A (siteBasis k)⟫_ℂ := by
  rw [sub_apply, inner_sub_right, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    diagMulOp_siteBasis hf k, map_smul, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left (diagMulOp f),
    (diagMulOp_isSelfAdjoint f).adjoint_eq, diagMulOp_siteBasis hf j, inner_smul_left,
    Complex.conj_ofReal]
  push_cast
  ring

theorem MatrixExpBound.comm_diagMulOp_of_lipschitz {σ : Type*}
    {A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r K : ℝ}
    (hA : MatrixExpBound A M r) (hK : 0 ≤ K) {f : ℝ × ℝ → ℝ}
    (hf : ∃ B : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ B)
    (hlip : ∀ j k : ℤ × ℤ, |f (j.1, j.2) - f (k.1, k.2)| ≤ K * latDist j k) :
    MatrixExpBound (A * diagMulOp f - diagMulOp f * A) (K * M * (2 / r)) (r / 2) := by
  refine ⟨mul_nonneg (mul_nonneg hK hA.1) (by positivity [hA.2.1]), half_pos hA.2.1,
    fun j k ↦ ?_⟩
  rw [inner_comm_diagMulOp_gen A hf j k, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |f (k.1.1, k.1.2) - f (j.1.1, j.1.2)| * ‖⟪siteBasis j, A (siteBasis k)⟫_ℂ‖
      ≤ (K * latDist k.1 j.1) * (M * Real.exp (-r * latDist j.1 k.1)) :=
        mul_le_mul (hlip k.1 j.1) (hA.2.2 j k) (norm_nonneg _)
          (mul_nonneg hK (latDist_nonneg _ _))
    _ = K * M * (latDist j.1 k.1 * Real.exp (-r * latDist j.1 k.1)) := by
        rw [latDist_comm k.1 j.1]; ring
    _ ≤ K * M * ((2 / r) * Real.exp (-(r / 2) * latDist j.1 k.1)) :=
        mul_le_mul_of_nonneg_left (real_mul_exp_neg_le hA.2.1)
          (mul_nonneg hK hA.1)
    _ = K * M * (2 / r) * Real.exp (-(r / 2) * latDist j.1 k.1) := by ring

end MatrixExpBound

/-! ### Section 2: Patch trace approximation (Appendix B, Eqs. B.4–B.5) -/

section PatchTraceApprox

private def dist0 (Δ x : ℝ) : ℝ := max 0 (max (-x) (x - Δ))

private lemma dist0_nonneg (Δ x : ℝ) : 0 ≤ dist0 Δ x := le_max_left _ _

private lemma dist0_sub_le (Δ x y : ℝ) : |dist0 Δ x - dist0 Δ y| ≤ |x - y| := by
  dsimp only [dist0]
  have h1 : |max (-x) (x - Δ) - max (-y) (y - Δ)| ≤ |x - y| := by
    rcases le_total (-x) (x - Δ) with hx | hx <;> rcases le_total (-y) (y - Δ) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_sub_sub_cancel_right]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      exact ⟨by linarith [le_abs_self (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      exact ⟨by linarith [neg_le_abs (x - y)], by linarith [neg_le_abs (x - y)]⟩
    · rw [max_eq_left hx, max_eq_left hy, neg_sub_neg, abs_sub_comm]
  rw [max_comm 0 (max (-x) (x - Δ)), max_comm 0 (max (-y) (y - Δ))]
  exact (abs_max_sub_max_le_abs _ _ 0).trans h1

private lemma dist0_le_of_smoothRampX_ne {Δ a b : ℝ} (hΔ : 0 < Δ)
    (hne : smoothRampX Δ b ≠ smoothRampX Δ a) :
    dist0 Δ a ≤ |b - a| := by
  rw [dist0, max_le_iff]
  refine ⟨abs_nonneg _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · by_cases ha : a < 0
    · by_cases hb : b < 0
      · exact absurd (by rw [smoothRampX_of_lt_zero hb, smoothRampX_of_lt_zero ha]) hne
      · have hb0 : 0 ≤ b := not_lt.mp hb
        exact le_trans (by linarith) (le_abs_self (b - a))
    · linarith [abs_nonneg (b - a)]
  · by_cases ha : Δ < a
    · by_cases hb : Δ < b
      · exact absurd (by rw [smoothRampX_of_gt hΔ hb, smoothRampX_of_gt hΔ ha]) hne
      · have hbΔ : b ≤ Δ := not_lt.mp hb
        exact le_trans (by linarith) (neg_le_abs (b - a))
    · linarith [abs_nonneg (b - a)]

private lemma smoothRampX_sub_le_div {Δ a b : ℝ} (hΔ : 0 < Δ) :
    |smoothRampX Δ a - smoothRampX Δ b| ≤ |a - b| / Δ := by
  have hclamp : ∀ x : ℝ, smoothRampX Δ x = max 0 (min x Δ) / Δ := fun x ↦ by
    rw [smoothRampX_def]
    split_ifs with h1 h2
    · rw [min_eq_left (le_trans h1.le hΔ.le), max_eq_left h1.le, zero_div]
    · rw [min_eq_left h2, max_eq_right (not_lt.mp h1)]
    · have hlt : Δ < x := not_le.mp h2
      rw [min_eq_right hlt.le, max_eq_right hΔ.le, div_self hΔ.ne']
  rw [hclamp a, hclamp b, ← sub_div, abs_div, abs_of_pos hΔ]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  have hmin : |min a Δ - min b Δ| ≤ |a - b| := by
    rcases le_total a Δ with ha | ha <;> rcases le_total b Δ with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  rw [max_comm 0 (min a Δ), max_comm 0 (min b Δ)]
  exact (abs_max_sub_max_le_abs (min a Δ) (min b Δ) 0).trans hmin

theorem summable_exp_neg_abs_int {r : ℝ} (hr : 0 < r) :
    Summable fun x : ℤ ↦ Real.exp (-r * |(x : ℝ)|) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-r)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; ring_nf
  · refine (hgeom.mul_left (Real.exp (-r))).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    ring_nf

private lemma tsum_exp_neg_dist0_bounds {r : ℝ} (hr : 0 < r) (v : ℤ) (Δ : ℕ) :
    Summable (fun x : ℤ ↦ Real.exp (-r * dist0 Δ ((x : ℝ) - v))) ∧
      (∑' x : ℤ, Real.exp (-r * dist0 Δ ((x : ℝ) - v))) ≤
        (Δ : ℝ) + 2 * (∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)) ∧
      (∑' x : ℤ, (if x ∈ Finset.Ico v (v + Δ) then (0 : ℝ) else
          Real.exp (-r * dist0 Δ ((x : ℝ) - v)))) ≤
        2 * (∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)) := by
  have hZ : Summable fun n : ℤ ↦ Real.exp (-r * |(n : ℝ)|) := summable_exp_neg_abs_int hr
  let shift1 : ℤ ≃ ℤ := Equiv.addRight v
  let shift2 : ℤ ≃ ℤ := Equiv.addRight (v + Δ)
  have hZ1 : Summable fun x : ℤ ↦ Real.exp (-r * |(x - v : ℝ)|) := by
    rw [← shift1.summable_iff]
    refine hZ.congr fun n ↦ ?_
    simp [shift1]
  have hZ2 : Summable fun x : ℤ ↦ Real.exp (-r * |(x - (v + Δ) : ℝ)|) := by
    rw [← shift2.summable_iff]
    refine hZ.congr fun n ↦ ?_
    simp [shift2]
  have hts1 : (∑' x : ℤ, Real.exp (-r * |(x - v : ℝ)|)) = ∑' n : ℤ, Real.exp (-r * |(n : ℝ)|) := by
    rw [← shift1.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [shift1]
  have hts2 : (∑' x : ℤ, Real.exp (-r * |(x - (v + Δ) : ℝ)|)) =
      ∑' n : ℤ, Real.exp (-r * |(n : ℝ)|) := by
    rw [← shift2.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [shift2]
  have hIco : Summable fun x : ℤ ↦ if x ∈ Finset.Ico v (v + Δ) then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ico v (v + Δ)) fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hIco_tsum : (∑' x : ℤ, if x ∈ Finset.Ico v (v + Δ) then (1 : ℝ) else 0) = (Δ : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico v (v + Δ)) fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    have hsub : v + (Δ : ℤ) - v = Δ := by ring
    rw [hsub, Int.toNat_natCast]
  have hdom_out : ∀ x : ℤ, (if x ∈ Finset.Ico v (v + Δ) then (0 : ℝ) else
      Real.exp (-r * dist0 Δ ((x : ℝ) - v))) ≤
      Real.exp (-r * |(x - v : ℝ)|) + Real.exp (-r * |(x - (v + Δ) : ℝ)|) := by
    intro x
    split_ifs with hx
    · positivity
    · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hlt | hge
      · have hdist : dist0 Δ ((x : ℝ) - v) = |(x - v : ℝ)| := by
          have hxv : (x : ℝ) < v := by exact_mod_cast hlt
          have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
          rw [abs_of_neg (by linarith), dist0]
          have hmax1 : (x : ℝ) - v - Δ ≤ -((x : ℝ) - v) := by linarith
          rw [max_eq_left hmax1, max_eq_right (by linarith)]
        rw [hdist]
        linarith [Real.exp_pos (-r * |(x - (v + Δ) : ℝ)|)]
      · have hdist : dist0 Δ ((x : ℝ) - v) = |(x - (v + Δ) : ℝ)| := by
          have hxv : (v + Δ : ℝ) ≤ x := by exact_mod_cast hge
          have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
          rw [abs_of_nonneg (by linarith), dist0]
          have hmax1 : -((x : ℝ) - v) ≤ (x : ℝ) - v - Δ := by linarith
          rw [max_eq_right hmax1, max_eq_right (by linarith)]
          ring
        rw [hdist]
        linarith [Real.exp_pos (-r * |(x - v : ℝ)|)]
  have hdom_all : ∀ x : ℤ, Real.exp (-r * dist0 Δ ((x : ℝ) - v)) ≤
      (if x ∈ Finset.Ico v (v + Δ) then (1 : ℝ) else 0) +
      (Real.exp (-r * |(x - v : ℝ)|) + Real.exp (-r * |(x - (v + Δ) : ℝ)|)) := by
    intro x
    by_cases hx : x ∈ Finset.Ico v (v + Δ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      have h1 : Real.exp (-r * dist0 Δ ((x : ℝ) - v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (dist0_nonneg _ _))
      linarith [Real.exp_pos (-r * |(x - v : ℝ)|), Real.exp_pos (-r * |(x - (v + Δ) : ℝ)|)]
    · have h0 := hdom_out x
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at h0 ⊢
      linarith
  have hsum_all : Summable fun x : ℤ ↦ Real.exp (-r * dist0 Δ ((x : ℝ) - v)) :=
    (hIco.add (hZ1.add hZ2)).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hdom_all
  have hsum_out : Summable fun x : ℤ ↦
      if x ∈ Finset.Ico v (v + Δ) then (0 : ℝ) else Real.exp (-r * dist0 Δ ((x : ℝ) - v)) :=
    (hZ1.add hZ2).of_nonneg_of_le (fun x ↦ by split_ifs <;> positivity) hdom_out
  refine ⟨hsum_all, ?_, ?_⟩
  · refine (hsum_all.tsum_le_tsum hdom_all (hIco.add (hZ1.add hZ2))).trans_eq ?_
    rw [hIco.tsum_add (hZ1.add hZ2), hZ1.tsum_add hZ2, hIco_tsum, hts1, hts2]
    ring
  · refine (hsum_out.tsum_le_tsum hdom_out (hZ1.add hZ2)).trans_eq ?_
    rw [hZ1.tsum_add hZ2, hts1, hts2]
    ring

theorem tsum_exp_site_bound {σ : Type*} [Finite σ] {r : ℝ} (hr : 0 < r)
    (x₀ : LatticeSite σ) {C : ℝ} (_hC : 0 ≤ C) {g : LatticeSite σ → ℂ}
    (hg : ∀ y : LatticeSite σ, ‖g y‖ ≤ C * Real.exp (-r * latDist y.1 x₀.1)) :
    Summable g ∧ ‖∑' y : LatticeSite σ, g y‖ ≤
      C * ∑' a : LatticeSite σ, Real.exp (-r * latNorm a.1) := by
  have hs : Summable fun y : LatticeSite σ ↦ C * Real.exp (-r * latDist y.1 x₀.1) :=
    (summable_exp_neg_latDist_site hr x₀).mul_left C
  have hsn : Summable fun y : LatticeSite σ ↦ ‖g y‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg
  refine ⟨hsn.of_norm, (norm_tsum_le_tsum_norm hsn).trans ?_⟩
  refine (hsn.tsum_le_tsum hg hs).trans_eq ?_
  rw [tsum_mul_left, tsum_exp_neg_latDist_eq r x₀]

theorem tsum_three_exp_bound {σ : Type*} [Finite σ] {r : ℝ} (hr : 0 < r)
    (j : LatticeSite σ) {C : ℝ} (hC : 0 ≤ C)
    {f : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℂ}
    (hf : ∀ a c b : LatticeSite σ, ‖f a c b‖ ≤
      C * Real.exp (-r * latDist j.1 a.1) * Real.exp (-r * latDist a.1 c.1) *
        Real.exp (-r * latDist c.1 b.1)) :
    (∀ a c : LatticeSite σ, Summable fun b ↦ f a c b) ∧
      (∀ a : LatticeSite σ, Summable fun c ↦ ∑' b : LatticeSite σ, f a c b) ∧
      (Summable fun a ↦ ∑' c : LatticeSite σ, ∑' b : LatticeSite σ, f a c b) ∧
      ‖∑' a : LatticeSite σ, ∑' c : LatticeSite σ, ∑' b : LatticeSite σ, f a c b‖ ≤
        C * (∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)) ^ 3 := by
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hb : ∀ a c : LatticeSite σ, (Summable fun b ↦ f a c b) ∧
      ‖∑' b : LatticeSite σ, f a c b‖ ≤
        C * Real.exp (-r * latDist j.1 a.1) * Real.exp (-r * latDist a.1 c.1) * Z := fun a c ↦
    tsum_exp_site_bound hr c
      (C := C * Real.exp (-r * latDist j.1 a.1) * Real.exp (-r * latDist a.1 c.1))
      (by positivity) fun b ↦ by rw [latDist_comm b.1 c.1]; exact hf a c b
  have hc : ∀ a : LatticeSite σ, (Summable fun c ↦ ∑' b : LatticeSite σ, f a c b) ∧
      ‖∑' c : LatticeSite σ, ∑' b : LatticeSite σ, f a c b‖ ≤
        C * Z * Real.exp (-r * latDist j.1 a.1) * Z := fun a ↦
    tsum_exp_site_bound hr a (C := C * Z * Real.exp (-r * latDist j.1 a.1))
      (by positivity) fun c ↦ by rw [latDist_comm c.1 a.1]; exact (hb a c).2.trans_eq (by ring)
  have ha := tsum_exp_site_bound hr j (C := C * Z ^ 2) (by positivity) fun a ↦ by
    rw [latDist_comm a.1 j.1]
    exact (hc a).2.trans_eq (by ring)
  exact ⟨fun a c ↦ (hb a c).1, fun a ↦ (hc a).1, ha.1, ha.2.trans_eq (by dsimp only [Z]; ring)⟩

/-- Smooth ramp commutator centered at patch `k` of side length `Δ`. -/
def patchRampComm {σ : Type*} [Fintype σ] (P : GappedProjector σ) (Δ : ℕ) (k : ℤ × ℤ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  let rx := fun p : ℝ × ℝ ↦ smoothRampX Δ (p.1 - (k.1 * Δ : ℤ))
  let ry := fun p : ℝ × ℝ ↦ smoothRampY Δ (p.2 - (k.2 * Δ : ℤ))
  P.op * diagMulOp rx * P.op * diagMulOp ry * P.op -
    P.op * diagMulOp ry * P.op * diagMulOp rx * P.op

theorem patchRampComm_def {σ : Type*} [Fintype σ] (P : GappedProjector σ) (Δ : ℕ) (k : ℤ × ℤ) :
    patchRampComm P Δ k =
      P.op * diagMulOp (fun p : ℝ × ℝ ↦ smoothRampX Δ (p.1 - (k.1 * Δ : ℤ))) * P.op *
          diagMulOp (fun p : ℝ × ℝ ↦ smoothRampY Δ (p.2 - (k.2 * Δ : ℤ))) * P.op -
        P.op * diagMulOp (fun p : ℝ × ℝ ↦ smoothRampY Δ (p.2 - (k.2 * Δ : ℤ))) * P.op *
          diagMulOp (fun p : ℝ × ℝ ↦ smoothRampX Δ (p.1 - (k.1 * Δ : ℤ))) * P.op := by
  rw [patchRampComm]

theorem comm_P_diagMul_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : ℝ × ℝ → ℝ) (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ M) :
    P.op * diagMulOp f * P.op * diagMulOp g * P.op -
        P.op * diagMulOp g * P.op * diagMulOp f * P.op =
      P.op * ((P.op * diagMulOp f - diagMulOp f * P.op) *
          (P.op * diagMulOp g - diagMulOp g * P.op) -
        (P.op * diagMulOp g - diagMulOp g * P.op) *
          (P.op * diagMulOp f - diagMulOp f * P.op)) * P.op := by
  have hfg : (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      diagMulOp g = diagMulOp g * diagMulOp f := by
    ext ψ j
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, diagMulOp_apply hf,
      diagMulOp_apply hg, smul_eq_mul]
    ring
  have hp : ∀ X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      P.op * (P.op * X) = P.op * X := fun X ↦ by rw [← mul_assoc, P.isIdempotent]
  have hid : ∀ A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      P.op * ((P.op * A - A * P.op) * (P.op * B - B * P.op)) * P.op =
        P.op * A * P.op * B * P.op - P.op * A * B * P.op := fun A B ↦ by
    simp only [mul_sub, sub_mul, mul_assoc, hp, P.isIdempotent]
    abel
  rw [mul_sub, sub_mul, hid, hid]
  simp only [mul_assoc, hfg]
  abel

private lemma patchRamp_term_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∃ K ≥ 0, ∀ (Δ : ℕ), 1 ≤ Δ → ∀ (k : ℤ × ℤ) (j l : LatticeSite σ),
      let r : ℝ := 1 / (12 * P.corrLength)
      ‖⟪siteBasis j, patchRampComm P Δ k (siteBasis l)⟫_ℂ‖ ≤
        (K / (Δ : ℝ) ^ 2) * Real.exp (-r * (dist0 Δ (j.1.1 - (k.1 * Δ : ℤ)) +
          dist0 Δ (j.1.2 - (k.2 * Δ : ℤ)) + latDist j.1 l.1)) := by
  set r : ℝ := 1 / (12 * P.corrLength)
  have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  set Z : ℝ := ∑' a : LatticeSite σ, Real.exp (-r * latNorm a.1)
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set K : ℝ := 2 * P.decayConst ^ 4 * (2 / (2 * r)) ^ 2 * Z ^ 3
  refine ⟨K, by positivity, fun Δ hΔ k j l ↦ ?_⟩
  have hΔp : (0 : ℝ) < Δ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  let rx := fun p : ℝ × ℝ ↦ smoothRampX Δ (p.1 - (k.1 * Δ : ℤ))
  let ry := fun p : ℝ × ℝ ↦ smoothRampY Δ (p.2 - (k.2 * Δ : ℤ))
  have hrx_bdd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |rx p| ≤ M := ⟨1, fun p ↦
    abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.1 - (k.1 * Δ : ℤ)) hΔp],
      smoothRampX_le_one hΔp⟩⟩
  have hry_bdd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |ry p| ≤ M := ⟨1, fun p ↦ by
    dsimp only [ry]; rw [smoothRampY_def]
    exact abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.2 - (k.2 * Δ : ℤ)) hΔp],
      smoothRampX_le_one hΔp⟩⟩
  let Cx := P.op * diagMulOp (σ := σ) rx - diagMulOp rx * P.op
  let Cy := P.op * diagMulOp (σ := σ) ry - diagMulOp ry * P.op
  have hCx_bd : ∀ a c : LatticeSite σ, ‖⟪siteBasis a, Cx (siteBasis c)⟫_ℂ‖ ≤
      P.decayConst * (latDist a.1 c.1 / Δ) * Real.exp (-latDist a.1 c.1 / P.corrLength) := by
    intro a c
    rw [show Cx = P.op * diagMulOp rx - diagMulOp rx * P.op from rfl,
      inner_comm_diagMulOp_gen P.op hrx_bdd a c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub : |rx (c.1.1, c.1.2) - rx (a.1.1, a.1.2)| ≤ latDist a.1 c.1 / Δ := by
      refine (smoothRampX_sub_le_div hΔp).trans (div_le_div_of_nonneg_right ?_ hΔp.le)
      rw [show (c.1.1 : ℝ) - (k.1 * Δ : ℤ) - ((a.1.1 : ℝ) - (k.1 * Δ : ℤ)) = c.1.1 - a.1.1 by ring,
        abs_sub_comm, latDist_def]
      linarith [abs_nonneg ((a.1.2 : ℝ) - c.1.2)]
    exact (mul_le_mul hsub (P.decay a c) (norm_nonneg _)
      (div_nonneg (latDist_nonneg _ _) hΔp.le)).trans_eq (by ring)
  have hCy_bd : ∀ a c : LatticeSite σ, ‖⟪siteBasis a, Cy (siteBasis c)⟫_ℂ‖ ≤
      P.decayConst * (latDist a.1 c.1 / Δ) * Real.exp (-latDist a.1 c.1 / P.corrLength) := by
    intro a c
    rw [show Cy = P.op * diagMulOp ry - diagMulOp ry * P.op from rfl,
      inner_comm_diagMulOp_gen P.op hry_bdd a c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub : |ry (c.1.1, c.1.2) - ry (a.1.1, a.1.2)| ≤ latDist a.1 c.1 / Δ := by
      dsimp only [ry]; rw [smoothRampY_def, smoothRampY_def]
      refine (smoothRampX_sub_le_div hΔp).trans (div_le_div_of_nonneg_right ?_ hΔp.le)
      rw [show (c.1.2 : ℝ) - (k.2 * Δ : ℤ) - ((a.1.2 : ℝ) - (k.2 * Δ : ℤ)) = c.1.2 - a.1.2 by ring,
        abs_sub_comm, latDist_def]
      linarith [abs_nonneg ((a.1.1 : ℝ) - c.1.1)]
    exact (mul_le_mul hsub (P.decay a c) (norm_nonneg _)
      (div_nonneg (latDist_nonneg _ _) hΔp.le)).trans_eq (by ring)
  have hCx_supp : ∀ a c : LatticeSite σ, ⟪siteBasis a, Cx (siteBasis c)⟫_ℂ ≠ 0 →
      dist0 Δ (a.1.1 - (k.1 * Δ : ℤ)) ≤ latDist a.1 c.1 := by
    intro a c hne
    rw [show Cx = P.op * diagMulOp rx - diagMulOp rx * P.op from rfl,
      inner_comm_diagMulOp_gen P.op hrx_bdd a c] at hne
    have hrx_ne : smoothRampX Δ ((c.1.1 : ℝ) - (k.1 * Δ : ℤ)) ≠
        smoothRampX Δ ((a.1.1 : ℝ) - (k.1 * Δ : ℤ)) := by
      intro h; apply hne; dsimp only [rx]; rw [h, sub_self]; simp
    refine (dist0_le_of_smoothRampX_ne hΔp hrx_ne).trans ?_
    rw [show (c.1.1 : ℝ) - (k.1 * Δ : ℤ) - ((a.1.1 : ℝ) - (k.1 * Δ : ℤ)) = c.1.1 - a.1.1 by ring,
      abs_sub_comm, latDist_def]
    linarith [abs_nonneg ((a.1.2 : ℝ) - c.1.2)]
  have hCy_supp : ∀ a c : LatticeSite σ, ⟪siteBasis a, Cy (siteBasis c)⟫_ℂ ≠ 0 →
      dist0 Δ (a.1.2 - (k.2 * Δ : ℤ)) ≤ latDist a.1 c.1 := by
    intro a c hne
    rw [show Cy = P.op * diagMulOp ry - diagMulOp ry * P.op from rfl,
      inner_comm_diagMulOp_gen P.op hry_bdd a c] at hne
    have hry_ne : smoothRampX Δ ((c.1.2 : ℝ) - (k.2 * Δ : ℤ)) ≠
        smoothRampX Δ ((a.1.2 : ℝ) - (k.2 * Δ : ℤ)) := by
      intro h; apply hne
      dsimp only [ry]; rw [smoothRampY_def, smoothRampY_def, h, sub_self]; simp
    refine (dist0_le_of_smoothRampX_ne hΔp hry_ne).trans ?_
    rw [show (c.1.2 : ℝ) - (k.2 * Δ : ℤ) - ((a.1.2 : ℝ) - (k.2 * Δ : ℤ)) = c.1.2 - a.1.2 by ring,
      abs_sub_comm, latDist_def]
    linarith [abs_nonneg ((a.1.1 : ℝ) - c.1.1)]
  have hquad_bd : ∀ (A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
      (hA_bd : ∀ a c : LatticeSite σ, ‖⟪siteBasis a, A (siteBasis c)⟫_ℂ‖ ≤
        P.decayConst * (latDist a.1 c.1 / Δ) * Real.exp (-latDist a.1 c.1 / P.corrLength))
      (hB_bd : ∀ a c : LatticeSite σ, ‖⟪siteBasis a, B (siteBasis c)⟫_ℂ‖ ≤
        P.decayConst * (latDist a.1 c.1 / Δ) * Real.exp (-latDist a.1 c.1 / P.corrLength))
      (hsupp : ∀ a c b : LatticeSite σ,
        ⟪siteBasis a, A (siteBasis c)⟫_ℂ ≠ 0 → ⟪siteBasis c, B (siteBasis b)⟫_ℂ ≠ 0 →
        dist0 Δ (j.1.1 - (k.1 * Δ : ℤ)) + dist0 Δ (j.1.2 - (k.2 * Δ : ℤ)) ≤
          2 * (latDist j.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1)),
      ‖⟪siteBasis j, (P.op * A * B * P.op) (siteBasis l)⟫_ℂ‖ ≤
        ((K / 2) / (Δ : ℝ) ^ 2) * Real.exp (-r * (dist0 Δ (j.1.1 - (k.1 * Δ : ℤ)) +
          dist0 Δ (j.1.2 - (k.2 * Δ : ℤ)) + latDist j.1 l.1)) := by
    intro A B hA_bd hB_bd hsupp
    have hmul3 : ⟪siteBasis j, (P.op * A * B * P.op) (siteBasis l)⟫_ℂ =
        ∑' a : LatticeSite σ, ∑' c : LatticeSite σ, ∑' b : LatticeSite σ,
          ⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, A (siteBasis c)⟫_ℂ *
            ⟪siteBasis c, B (siteBasis b)⟫_ℂ * ⟪siteBasis b, P.op (siteBasis l)⟫_ℂ := by
      have heq1 : P.op * A * B * P.op = P.op * (A * (B * P.op)) := by simp only [mul_assoc]
      rw [heq1, inner_mul_siteBasis_eq]
      refine tsum_congr fun a ↦ ?_
      rw [inner_mul_siteBasis_eq, ← tsum_mul_left]
      refine tsum_congr fun c ↦ ?_
      rw [inner_mul_siteBasis_eq, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun b ↦ ?_
      ring
    rw [hmul3]
    set dx : ℝ := dist0 Δ (j.1.1 - (k.1 * Δ : ℤ))
    set dy : ℝ := dist0 Δ (j.1.2 - (k.2 * Δ : ℤ))
    set C₀ : ℝ := (P.decayConst ^ 4 * (2 / (2 * r)) ^ 2 / (Δ : ℝ) ^ 2) *
      Real.exp (-r * (dx + dy + latDist j.1 l.1))
    have hC₀_nonneg : 0 ≤ C₀ := by positivity
    have hterm_b : ∀ a c b : LatticeSite σ,
        ‖⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, A (siteBasis c)⟫_ℂ *
            ⟪siteBasis c, B (siteBasis b)⟫_ℂ * ⟪siteBasis b, P.op (siteBasis l)⟫_ℂ‖ ≤
          C₀ * Real.exp (-r * latDist j.1 a.1) * Real.exp (-r * latDist a.1 c.1) *
            Real.exp (-r * latDist c.1 b.1) := by
      intro a c b
      by_cases h0 : ⟪siteBasis a, A (siteBasis c)⟫_ℂ = 0 ∨
          ⟪siteBasis c, B (siteBasis b)⟫_ℂ = 0
      · rcases h0 with h0 | h0 <;> (rw [h0]; simp only [zero_mul, mul_zero, norm_zero]; positivity)
      · push Not at h0
        have hsup := hsupp a c b h0.1 h0.2
        have htri : latDist j.1 l.1 ≤
            latDist j.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1 + latDist b.1 l.1 := by
          have t1 := latDist_triangle j.1 a.1 l.1
          have t2 := latDist_triangle a.1 c.1 l.1
          have t3 := latDist_triangle c.1 b.1 l.1
          linarith
        have hd_sum : dx + dy + latDist j.1 l.1 ≤
            3 * (latDist j.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1 + latDist b.1 l.1) := by
          linarith [latDist_nonneg b.1 l.1, latDist_nonneg j.1 a.1, latDist_nonneg a.1 c.1,
            latDist_nonneg c.1 b.1]
        have hre : 1 / P.corrLength = 12 * r := by dsimp only [r]; ring
        have hexp_eq : ∀ d : ℝ, -d / P.corrLength = -(12 * r) * d := fun d ↦ by
          rw [neg_div, div_eq_mul_inv, show P.corrLength⁻¹ = 12 * r by simpa [one_div] using hre]
          ring
        have hrac : latDist a.1 c.1 * Real.exp (-(2 * r) * latDist a.1 c.1) ≤
            (2 / (2 * r)) * Real.exp (-r * latDist a.1 c.1) := by
          simpa using real_mul_exp_neg_le (t := latDist a.1 c.1) (r := 2 * r) (by positivity)
        have hrcb : latDist c.1 b.1 * Real.exp (-(2 * r) * latDist c.1 b.1) ≤
            (2 / (2 * r)) * Real.exp (-r * latDist c.1 b.1) := by
          simpa using real_mul_exp_neg_le (t := latDist c.1 b.1) (r := 2 * r) (by positivity)
        have hexp_dom :
            Real.exp (-(12 * r) * latDist j.1 a.1) * Real.exp (-(10 * r) * latDist a.1 c.1) *
              Real.exp (-(10 * r) * latDist c.1 b.1) * Real.exp (-(12 * r) * latDist b.1 l.1) ≤
            Real.exp (-r * (dx + dy + latDist j.1 l.1)) * Real.exp (-r * latDist j.1 a.1) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := latDist_nonneg j.1 a.1; have := latDist_nonneg a.1 c.1
          have := latDist_nonneg c.1 b.1; have := latDist_nonneg b.1 l.1
          nlinarith
        have hC_nn : 0 ≤ P.decayConst := P.decayConst_pos.le
        have hA_nn : 0 ≤ P.decayConst * (latDist a.1 c.1 / Δ) *
            Real.exp (-latDist a.1 c.1 / P.corrLength) :=
          mul_nonneg (mul_nonneg hC_nn (div_nonneg (latDist_nonneg _ _) hΔp.le)) (Real.exp_nonneg _)
        have hB_nn : 0 ≤ P.decayConst * (latDist c.1 b.1 / Δ) *
            Real.exp (-latDist c.1 b.1 / P.corrLength) :=
          mul_nonneg (mul_nonneg hC_nn (div_nonneg (latDist_nonneg _ _) hΔp.le)) (Real.exp_nonneg _)
        rw [norm_mul, norm_mul, norm_mul]
        refine (mul_le_mul (mul_le_mul (mul_le_mul (P.decay j a) (hA_bd a c) (norm_nonneg _)
          (mul_nonneg hC_nn (Real.exp_nonneg _))) (hB_bd c b) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC_nn (Real.exp_nonneg _)) hA_nn)) (P.decay b l)
          (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hC_nn (Real.exp_nonneg _)) hA_nn)
            hB_nn)).trans ?_
        have hexp4 : Real.exp (-latDist j.1 a.1 / P.corrLength) *
              Real.exp (-latDist a.1 c.1 / P.corrLength) *
              Real.exp (-latDist c.1 b.1 / P.corrLength) *
              Real.exp (-latDist b.1 l.1 / P.corrLength) =
            (Real.exp (-(12 * r) * latDist j.1 a.1) * Real.exp (-(10 * r) * latDist a.1 c.1) *
              Real.exp (-(10 * r) * latDist c.1 b.1) * Real.exp (-(12 * r) * latDist b.1 l.1)) *
            Real.exp (-(2 * r) * latDist a.1 c.1) * Real.exp (-(2 * r) * latDist c.1 b.1) := by
          rw [hexp_eq, hexp_eq, hexp_eq, hexp_eq]
          simp only [← Real.exp_add]
          congr 1; ring
        have hsplit : P.decayConst * Real.exp (-latDist j.1 a.1 / P.corrLength) *
              (P.decayConst * (latDist a.1 c.1 / Δ) * Real.exp (-latDist a.1 c.1 / P.corrLength)) *
              (P.decayConst * (latDist c.1 b.1 / Δ) * Real.exp (-latDist c.1 b.1 / P.corrLength)) *
              (P.decayConst * Real.exp (-latDist b.1 l.1 / P.corrLength)) =
            (P.decayConst ^ 4 / (Δ : ℝ) ^ 2) *
              (Real.exp (-(12 * r) * latDist j.1 a.1) * Real.exp (-(10 * r) * latDist a.1 c.1) *
                Real.exp (-(10 * r) * latDist c.1 b.1) * Real.exp (-(12 * r) * latDist b.1 l.1)) *
              (latDist a.1 c.1 * Real.exp (-(2 * r) * latDist a.1 c.1)) *
              (latDist c.1 b.1 * Real.exp (-(2 * r) * latDist c.1 b.1)) := by
          calc _ = (P.decayConst ^ 4 / (Δ : ℝ) ^ 2) *
                (Real.exp (-latDist j.1 a.1 / P.corrLength) *
                  Real.exp (-latDist a.1 c.1 / P.corrLength) *
                  Real.exp (-latDist c.1 b.1 / P.corrLength) *
                  Real.exp (-latDist b.1 l.1 / P.corrLength)) *
                latDist a.1 c.1 * latDist c.1 b.1 := by ring
            _ = _ := by rw [hexp4]; ring
        rw [hsplit]
        have hrac_nn : 0 ≤ latDist a.1 c.1 * Real.exp (-(2 * r) * latDist a.1 c.1) :=
          mul_nonneg (latDist_nonneg _ _) (Real.exp_nonneg _)
        have hrcb_nn : 0 ≤ latDist c.1 b.1 * Real.exp (-(2 * r) * latDist c.1 b.1) :=
          mul_nonneg (latDist_nonneg _ _) (Real.exp_nonneg _)
        have h4_nn : 0 ≤ P.decayConst ^ 4 / (Δ : ℝ) ^ 2 := by positivity
        refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp_dom h4_nn) hrac hrac_nn
          (mul_nonneg h4_nn (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))) hrcb hrcb_nn
          (mul_nonneg (mul_nonneg h4_nn (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
            (mul_nonneg (by positivity) (Real.exp_nonneg _)))).trans_eq ?_
        dsimp only [C₀]; ring
    exact (tsum_three_exp_bound hr j hC₀_nonneg hterm_b).2.2.2.trans_eq (by
      dsimp only [C₀, K, Z]; ring)
  have hdx_tri : ∀ a b : ℤ × ℤ,
      dist0 Δ (a.1 - (k.1 * Δ : ℤ)) ≤ latDist a b + dist0 Δ (b.1 - (k.1 * Δ : ℤ)) := fun a b ↦ by
    have hs := dist0_sub_le Δ (a.1 - (k.1 * Δ : ℤ)) (b.1 - (k.1 * Δ : ℤ))
    rw [show (a.1 : ℝ) - (k.1 * Δ : ℤ) - ((b.1 : ℝ) - (k.1 * Δ : ℤ)) = a.1 - b.1 by ring] at hs
    have hl : |(a.1 : ℝ) - b.1| ≤ latDist a b := by
      rw [latDist_def]; linarith [abs_nonneg ((a.2 : ℝ) - b.2)]
    linarith [le_abs_self (dist0 Δ (a.1 - (k.1 * Δ : ℤ)) - dist0 Δ (b.1 - (k.1 * Δ : ℤ)))]
  have hdy_tri : ∀ a b : ℤ × ℤ,
      dist0 Δ (a.2 - (k.2 * Δ : ℤ)) ≤ latDist a b + dist0 Δ (b.2 - (k.2 * Δ : ℤ)) := fun a b ↦ by
    have hs := dist0_sub_le Δ (a.2 - (k.2 * Δ : ℤ)) (b.2 - (k.2 * Δ : ℤ))
    rw [show (a.2 : ℝ) - (k.2 * Δ : ℤ) - ((b.2 : ℝ) - (k.2 * Δ : ℤ)) = a.2 - b.2 by ring] at hs
    have hl : |(a.2 : ℝ) - b.2| ≤ latDist a b := by
      rw [latDist_def]; linarith [abs_nonneg ((a.1 : ℝ) - b.1)]
    linarith [le_abs_self (dist0 Δ (a.2 - (k.2 * Δ : ℤ)) - dist0 Δ (b.2 - (k.2 * Δ : ℤ)))]
  have h1 := hquad_bd Cx Cy hCx_bd hCy_bd fun a c b hA hB ↦ by
    have := hCx_supp a c hA; have := hCy_supp c b hB
    have := hdx_tri j.1 a.1; have := hdy_tri j.1 c.1; have := latDist_triangle j.1 a.1 c.1
    linarith [latDist_nonneg c.1 b.1]
  have h2 := hquad_bd Cy Cx hCy_bd hCx_bd fun a c b hA hB ↦ by
    have := hCy_supp a c hA; have := hCx_supp c b hB
    have := hdy_tri j.1 a.1; have := hdx_tri j.1 c.1; have := latDist_triangle j.1 a.1 c.1
    linarith [latDist_nonneg c.1 b.1]
  rw [show patchRampComm P Δ k = P.op * (Cx * Cy - Cy * Cx) * P.op from
      comm_P_diagMul_eq P rx ry hrx_bdd hry_bdd,
    mul_sub, sub_mul, sub_apply, inner_sub_right]
  refine (norm_sub_le _ _).trans ?_
  simp only [← mul_assoc]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem tsum_latticeSite_sep {σ : Type*} [Fintype σ] {fx fy : ℤ → ℝ}
    (hx : Summable fx) (hy : Summable fy)
    (hx0 : ∀ x, 0 ≤ fx x) (hy0 : ∀ y, 0 ≤ fy y) :
    Summable (fun j : LatticeSite σ ↦ fx j.1.1 * fy j.1.2) ∧
      (∑' j : LatticeSite σ, fx j.1.1 * fy j.1.2) =
        (Fintype.card σ : ℝ) * (∑' x : ℤ, fx x) * (∑' y : ℤ, fy y) := by
  have hxy : Summable (fun p : ℤ × ℤ ↦ fx p.1 * fy p.2) :=
    hx.mul_of_nonneg hy hx0 hy0
  have hsite : Summable (fun j : LatticeSite σ ↦ fx j.1.1 * fy j.1.2) := by
    rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (hx0 _) (hy0 _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      hxy.mul_right (Fintype.card σ : ℝ)
  refine ⟨hsite, ?_⟩
  rw [hsite.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
  have hcard : ∀ p : ℤ × ℤ, (∑' _ : σ, fx p.1 * fy p.2) =
      (Fintype.card σ : ℝ) * (fx p.1 * fy p.2) := fun p ↦ by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hcard, tsum_mul_left]
  rw [← hx.tsum_mul_tsum hy hxy]
  ring

theorem isTraceClassOp_patchRampComm {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (k : ℤ × ℤ) :
    IsTraceClassOp (patchRampComm P Δ k) := by
  obtain ⟨K, hK, hbd⟩ := patchRamp_term_bound P
  set r : ℝ := 1 / (12 * P.corrLength)
  have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  set C₀ : ℝ := |((k.1 * Δ : ℤ) : ℝ)| + |((k.2 * Δ : ℤ) : ℝ)| + 2 * (Δ : ℝ)
  refine isTraceClassOp_of_matrix_exp_decay
    (M := (K / (Δ : ℝ) ^ 2) * Real.exp (r * C₀)) (r := r / 2)
    (half_pos hr) fun j l ↦ ?_
  have hdist0_abs : ∀ x v : ℝ, |x| - |v| - (Δ : ℝ) ≤ dist0 Δ (x - v) := fun x v ↦ by
    have htri := abs_sub_abs_le_abs_sub x v
    have hΔnn : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    have h0 : (0 : ℝ) ≤ dist0 Δ (x - v) := dist0_nonneg Δ (x - v)
    have h1 : -(x - v) ≤ dist0 Δ (x - v) :=
      (le_max_left (-(x - v)) (x - v - Δ)).trans (le_max_right 0 _)
    have h2 : (x - v) - Δ ≤ dist0 Δ (x - v) :=
      (le_max_right (-(x - v)) (x - v - Δ)).trans (le_max_right 0 _)
    have hm : |x - v| ≤ dist0 Δ (x - v) + (Δ : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hdx := hdist0_abs (j.1.1 : ℝ) (k.1 * Δ : ℤ)
  have hdy := hdist0_abs (j.1.2 : ℝ) (k.2 * Δ : ℤ)
  have hlnl : latNorm l.1 ≤ latNorm j.1 + latDist j.1 l.1 := by
    simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) j.1 l.1
  have hexp : -r * (dist0 Δ ((j.1.1 : ℝ) - (k.1 * Δ : ℤ)) +
      dist0 Δ ((j.1.2 : ℝ) - (k.2 * Δ : ℤ)) + latDist j.1 l.1) ≤
      r * C₀ + -(r / 2) * (latNorm j.1 + latNorm l.1) := by
    rw [latNorm_def j.1] at hlnl ⊢
    have hdl : 0 ≤ latDist j.1 l.1 := latDist_nonneg _ _
    have hd0x : 0 ≤ dist0 Δ ((j.1.1 : ℝ) - (k.1 * Δ : ℤ)) := dist0_nonneg _ _
    have hd0y : 0 ≤ dist0 Δ ((j.1.2 : ℝ) - (k.2 * Δ : ℤ)) := dist0_nonneg _ _
    dsimp only [C₀]
    nlinarith
  refine (hbd Δ hΔ k j l).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (div_nonneg hK (sq_nonneg _))

/-- Patch trace approximation (Appendix B, Eqs. B.4–B.5): the restricted trace over
`patchFinset Δ k` of the smooth ramp commutator approximates $\nu(P)$ with explicit
$O(1 / \Delta)$ boundary error. -/
theorem patchSmoothRamp_trace_approx {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∃ C ≥ 0, ∀ (Δ : ℕ), 1 ≤ Δ → ∀ k : ℤ × ℤ,
      ‖(2 * Real.pi * Complex.I) *
          (∑ j ∈ patchFinset Δ k, ∑ a : σ,
            ⟪siteBasis (j, a), patchRampComm P Δ k (siteBasis (j, a))⟫_ℂ) -
        realSpaceChern P standardKitaevPartition‖ ≤ C / (Δ : ℝ) := by
  obtain ⟨K, hK, hbd⟩ := patchRamp_term_bound P
  set r : ℝ := 1 / (12 * P.corrLength)
  have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  set S_Z : ℝ := ∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)
  have hSZ_nn : 0 ≤ S_Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set C : ℝ := 2 * Real.pi * (K * (Fintype.card σ : ℝ) * (4 * S_Z * (1 + 2 * S_Z)))
  refine ⟨C, by positivity [Real.pi_pos], fun Δ hΔ k ↦ ?_⟩
  have hΔp : (0 : ℝ) < Δ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hchern := shiftedSmoothRamp_commutator_eq_chern P (k.1 * Δ, k.2 * Δ) hΔp hΔp
  have htc := isTraceClassOp_patchRampComm P hΔ k
  have htr : (patchRampComm P Δ k).operatorTrace =
      ∑' l : LatticeSite σ, ⟪siteBasis l, patchRampComm P Δ k (siteBasis l)⟫_ℂ :=
    operatorTrace_eq_tsum_siteBasis htc
  change (2 * Real.pi * Complex.I) * (patchRampComm P Δ k).operatorTrace =
      realSpaceChern P standardKitaevPartition at hchern
  rw [← hchern, htr, ← mul_sub]
  have hnorm_pref : ‖(2 * Real.pi * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_mul, hnorm_pref]
  let g : LatticeSite σ → ℂ := fun l ↦ ⟪siteBasis l, patchRampComm P Δ k (siteBasis l)⟫_ℂ
  let g_in : LatticeSite σ → ℂ := fun l ↦ if l.1 ∈ patchFinset Δ k then g l else 0
  let g_out : LatticeSite σ → ℂ := fun l ↦ if l.1 ∈ patchFinset Δ k then 0 else g l
  let allX : ℤ → ℝ := fun x ↦ Real.exp (-r * dist0 Δ ((x : ℝ) - (k.1 * Δ : ℤ)))
  let allY : ℤ → ℝ := fun y ↦ Real.exp (-r * dist0 Δ ((y : ℝ) - (k.2 * Δ : ℤ)))
  let outX : ℤ → ℝ := fun x ↦ if x ∈ Finset.Ico (k.1 * Δ) (k.1 * Δ + Δ) then 0 else allX x
  let outY : ℤ → ℝ := fun y ↦ if y ∈ Finset.Ico (k.2 * Δ) (k.2 * Δ + Δ) then 0 else allY y
  have hbx := tsum_exp_neg_dist0_bounds hr (k.1 * Δ) Δ
  have hby := tsum_exp_neg_dist0_bounds hr (k.2 * Δ) Δ
  have hprod_all := tsum_latticeSite_sep (σ := σ) hbx.1 hby.1 (fun _ ↦ Real.exp_nonneg _)
    (fun _ ↦ Real.exp_nonneg _)
  have houtX_sum : Summable outX :=
    hbx.1.of_nonneg_of_le (fun _ ↦ by dsimp only [outX]; split_ifs <;> positivity)
      (fun x ↦ by dsimp only [outX]; split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
  have houtY_sum : Summable outY :=
    hby.1.of_nonneg_of_le (fun _ ↦ by dsimp only [outY]; split_ifs <;> positivity)
      (fun y ↦ by dsimp only [outY]; split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
  have hsep1 := tsum_latticeSite_sep (σ := σ) houtX_sum hby.1
    (fun _ ↦ by dsimp only [outX]; split_ifs <;> positivity) (fun _ ↦ Real.exp_nonneg _)
  have hsep2 := tsum_latticeSite_sep (σ := σ) hbx.1 houtY_sum
    (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ by dsimp only [outY]; split_ifs <;> positivity)
  have hg_sum : Summable g := by
    refine (hprod_all.1.mul_left (K / (Δ : ℝ) ^ 2)).of_norm_bounded fun l ↦ ?_
    have h0 := hbd Δ hΔ k l l
    rw [latDist_self, add_zero] at h0
    refine h0.trans_eq ?_
    rw [mul_add, Real.exp_add]
  have hgin_sum : Summable g_in :=
    summable_of_ne_finset_zero (s := patchFinset Δ k ×ˢ (Finset.univ : Finset σ)) fun l hl ↦
      ite_eq_right_iff.mpr fun hm ↦ absurd (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩) hl
  have hgin_eq : (∑ j ∈ patchFinset Δ k, ∑ a : σ, g (j, a)) = ∑' l : LatticeSite σ, g_in l := by
    rw [← Finset.sum_product']
    symm
    refine (tsum_eq_sum (s := patchFinset Δ k ×ˢ (Finset.univ : Finset σ)) fun l hl ↦
      ite_eq_right_iff.mpr fun hm ↦
        absurd (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩) hl).trans ?_
    exact Finset.sum_congr rfl fun l hl ↦
      ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_product.mp hl).1 hm
  have hsub_eq : (∑ j ∈ patchFinset Δ k, ∑ a : σ, g (j, a)) - (∑' l : LatticeSite σ, g l) =
      -(∑' l : LatticeSite σ, g_out l) := by
    rw [hgin_eq, ← hgin_sum.tsum_sub hg_sum]
    have hfun : (fun l ↦ g_in l - g l) = fun l ↦ -g_out l := by
      ext l; dsimp only [g_in, g_out]; split_ifs <;> ring
    rw [hfun, tsum_neg]
  have hout_bd : ∀ l : LatticeSite σ,
      ‖g_out l‖ ≤ (K / (Δ : ℝ) ^ 2) * (outX l.1.1 * allY l.1.2 + allX l.1.1 * outY l.1.2) := by
    intro l
    dsimp only [g_out]
    split_ifs with hl
    · rw [norm_zero]; positivity
    · have h0 := hbd Δ hΔ k l l
      rw [latDist_self, add_zero] at h0
      have h0' : ‖g l‖ ≤ (K / (Δ : ℝ) ^ 2) * (allX l.1.1 * allY l.1.2) := by
        refine h0.trans_eq ?_
        dsimp only [allX, allY]
        rw [mul_add, Real.exp_add]
      rw [mem_patchFinset_iff] at hl
      have heq1 : (k.1 + 1) * (Δ : ℤ) = k.1 * Δ + Δ := by ring
      have heq2 : (k.2 + 1) * (Δ : ℤ) = k.2 * Δ + Δ := by ring
      rw [heq1, heq2] at hl
      have hl_or : l.1.1 ∉ Finset.Ico (k.1 * Δ) (k.1 * Δ + Δ) ∨
          l.1.2 ∉ Finset.Ico (k.2 * Δ) (k.2 * Δ + Δ) := by
        simp only [Finset.mem_Ico]; omega
      rcases hl_or with hx | hy
      · have hx' : outX l.1.1 = allX l.1.1 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
        refine h0'.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hK (sq_nonneg _)))
        rw [hx']
        linarith [mul_nonneg (Real.exp_nonneg (-r * dist0 Δ ((l.1.1 : ℝ) - (k.1 * Δ : ℤ))))
          (show 0 ≤ outY l.1.2 by dsimp only [outY]; split_ifs <;> positivity)]
      · have hy' : outY l.1.2 = allY l.1.2 := ite_eq_right_iff.mpr fun h ↦ absurd h hy
        refine h0'.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hK (sq_nonneg _)))
        rw [hy']
        linarith [mul_nonneg (show 0 ≤ outX l.1.1 by dsimp only [outX]; split_ifs <;> positivity)
          (Real.exp_nonneg (-r * dist0 Δ ((l.1.2 : ℝ) - (k.2 * Δ : ℤ))))]
  have hgout_sum : Summable fun l : LatticeSite σ ↦ ‖g_out l‖ :=
    ((hsep1.1.add hsep2.1).mul_left (K / (Δ : ℝ) ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hout_bd
  rw [hsub_eq, norm_neg]
  have hsum_le : ‖∑' l : LatticeSite σ, g_out l‖ ≤
      (K / (Δ : ℝ) ^ 2) *
        ((Fintype.card σ : ℝ) * (4 * S_Z * (1 + 2 * S_Z) * (Δ : ℝ))) := by
    refine (norm_tsum_le_tsum_norm hgout_sum).trans ?_
    refine (hgout_sum.tsum_le_tsum hout_bd ((hsep1.1.add hsep2.1).mul_left _)).trans ?_
    rw [tsum_mul_left, hsep1.1.tsum_add hsep2.1, hsep1.2, hsep2.2]
    have h1x := hbx.2.1; have h2x := hbx.2.2
    have h1y := hby.2.1; have h2y := hby.2.2
    have hadd_le : (Δ : ℝ) + 2 * S_Z ≤ (1 + 2 * S_Z) * (Δ : ℝ) := by nlinarith
    have hallx_nn : 0 ≤ ∑' x : ℤ, allX x := tsum_nonneg fun _ ↦ Real.exp_nonneg _
    have hally_nn : 0 ≤ ∑' y : ℤ, allY y := tsum_nonneg fun _ ↦ Real.exp_nonneg _
    have houtx_nn : 0 ≤ ∑' x : ℤ, outX x :=
      tsum_nonneg fun _ ↦ by dsimp only [outX]; split_ifs <;> positivity
    have houty_nn : 0 ≤ ∑' y : ℤ, outY y :=
      tsum_nonneg fun _ ↦ by dsimp only [outY]; split_ifs <;> positivity
    have hp1 : (∑' x : ℤ, outX x) * (∑' y : ℤ, allY y) ≤
        (2 * S_Z) * ((1 + 2 * S_Z) * (Δ : ℝ)) :=
      mul_le_mul h2x (h1y.trans hadd_le) hally_nn (by positivity)
    have hp2 : (∑' x : ℤ, allX x) * (∑' y : ℤ, outY y) ≤
        ((1 + 2 * S_Z) * (Δ : ℝ)) * (2 * S_Z) :=
      mul_le_mul (h1x.trans hadd_le) h2y houty_nn (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hK (sq_nonneg _))
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity [Real.pi_pos])).trans_eq ?_
  dsimp only [C]
  field_simp [hΔp.ne']

theorem exp_neg_absorb {t r : ℝ} (hr : 0 < r) :
    t * Real.exp (-r * t) ≤ 1 / r := by
  have h1 : r * t ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc t ≤ (r * t) / r := by field_simp [hr.ne']; rfl
    _ = (1 / r) * (r * t) := by ring
    _ ≤ (1 / r) * Real.exp (r * t) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem tsum_three_sub_eq {α : Type*} {f g : α → α → α → ℂ}
    (hf1 : ∀ a c, Summable fun b ↦ f a c b) (hf2 : ∀ a, Summable fun c ↦ ∑' b, f a c b)
    (hf3 : Summable fun a ↦ ∑' c, ∑' b, f a c b)
    (hg1 : ∀ a c, Summable fun b ↦ g a c b) (hg2 : ∀ a, Summable fun c ↦ ∑' b, g a c b)
    (hg3 : Summable fun a ↦ ∑' c, ∑' b, g a c b) :
    (∑' a, ∑' c, ∑' b, f a c b) - (∑' a, ∑' c, ∑' b, g a c b) =
      ∑' a, ∑' c, ∑' b, (f a c b - g a c b) := by
  rw [← hf3.tsum_sub hg3]
  refine tsum_congr fun a ↦ ?_
  rw [← (hf2 a).tsum_sub (hg2 a)]
  refine tsum_congr fun c ↦ ((hf1 a c).tsum_sub (hg1 a c)).symm

end PatchTraceApprox

end Papers.arxiv_2211_04510
