module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.SubSetExtraction
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Subroutines for Sub-set Oracle HSP (Section 3.2)

This module builds the Phase 2 quantum search subroutines used by Algorithm 4
(`al:hidden-with-independence`) in Section 3.2 of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`):

## Main definitions

* `Papers.arxiv_2211_10667.groverTwoSteps`, `groverOneSteps`: iteration counts for two-marked
  and one-marked Grover search (`Cslib.Quantum.grover`).
* `Papers.arxiv_2211_10667.liftedGrover`: lifting `Cslib.Quantum.grover M` along an injective
  embedding `f : Fin M ↪ Fin N` into `State N Unit`.
* `Papers.arxiv_2211_10667.deltaElem`, `deltaEmb`, `deltaEraseEmb`: injective enumerations of
  `Δ_τ` (size `|τ|`) and `Δ_τ \ {u}` (size `|τ| - 1`) inside `Fin (2^n)`.
* `Papers.arxiv_2211_10667.exactScanU`: exact classical query scan of `Δ_τ` for small `|τ|`.
* `Papers.arxiv_2211_10667.twoStageGroverU`: two-stage Grover search on `Δ_τ` and `Δ_τ \ {q₁}`
  for `|τ| ≥ 3`.

## Main results

* `Papers.arxiv_2211_10667.grover_two_marked_success`: Grover's algorithm on `M ≥ 3` items with
  `2` marked items succeeds with probability at least `1 - 2 / M` in `≤ π √M / 4` queries.
* `Papers.arxiv_2211_10667.run_liftedGrover`: exact simulation of `Cslib.Quantum.grover M` along
  any embedding `f : Fin M ↪ Fin N`.
* `Papers.arxiv_2211_10667.run_exactScanU`: exact final state of `exactScanU τ`.
* `Papers.arxiv_2211_10667.run_twoStageGroverU`: exact final amplitudes of `twoStageGroverU τ`.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString Cslib.Quantum

/-! ### Two-marked-item Grover bound via `Cslib.Quantum.run_grover_of_weight` -/

/-- Query count `⌊π / (4 · searchAngle M 2)⌋₊` for two-marked-item Grover search. -/
noncomputable def groverTwoSteps (M : ℕ) : ℕ :=
  ⌊Real.pi / (4 * searchAngle M 2)⌋₊

/-- Query count `⌊π / (4 · groverAngle M)⌋₊` for single-marked-item Grover search. -/
noncomputable def groverOneSteps (M : ℕ) : ℕ :=
  ⌊Real.pi / (4 * groverAngle M)⌋₊

/-- Upper bound `groverTwoSteps M ≤ π √M / 4` for all `M ≥ 3`. -/
theorem groverTwoSteps_le {M : ℕ} (hM : 3 ≤ M) :
    (groverTwoSteps M : ℝ) ≤ Real.pi * Real.sqrt M / 4 := by
  have hM0 : (0 : ℝ) < M := by positivity
  have h2M_pos : (0 : ℝ) < 2 / M := by positivity
  set θ := searchAngle M 2
  have hs : Real.sin θ = Real.sqrt (2 / M) := by
    simpa [θ] using sin_searchAngle (N := M) (t := 2) (by omega)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h2M_pos)
  have hsinθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hs_pos : 0 < Real.sin θ := by rw [hs]; exact Real.sqrt_pos.mpr h2M_pos
  have hsqrt_ge : (Real.sqrt M)⁻¹ ≤ Real.sqrt (2 / M) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg M)
    exact Real.one_le_sqrt.mpr (by norm_num)
  calc (groverTwoSteps M : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
    _ ≤ Real.pi / (4 * Real.sin θ) := by gcongr
    _ = Real.pi / (4 * Real.sqrt (2 / M)) := by rw [hs]
    _ ≤ Real.pi / (4 * (Real.sqrt M)⁻¹) := by gcongr
    _ = Real.pi * Real.sqrt M / 4 := by
        have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
        field_simp [hsM]

/-- Upper bound `groverOneSteps M ≤ π √M / 4` for all `M ≥ 2`. -/
theorem groverOneSteps_le {M : ℕ} (hM : 2 ≤ M) :
    (groverOneSteps M : ℝ) ≤ Real.pi * Real.sqrt M / 4 :=
  (grover_success hM ⟨0, by omega⟩).2

/-- Success-probability lower bound `1 - 1 / M` for `groverOneSteps M` queries (`M ≥ 2`). -/
theorem grover_one_marked_success {M : ℕ} (hM : 2 ≤ M) (z : Fin M) :
    1 - (M : ℝ)⁻¹ ≤ regProb (run (grover M) (uniform M) (marked z) (groverOneSteps M)) z :=
  (grover_success hM z).1

/-- For `M ≥ 3` and any Boolean oracle `x : Fin M → Bool` with exactly `2` marked items,
Grover's algorithm with `k₁ = groverTwoSteps M` queries satisfies `k₁ ≤ π √M / 4` and outputs a
marked item with probability at least `1 - 2 / M`. -/
theorem grover_two_marked_success {M : ℕ} (hM : 3 ≤ M) {x : Fin M → Bool} (hx : weight x = 2) :
    1 - 2 / (M : ℝ) ≤
      ∑ i ∈ univ.filter (fun i : Fin M => x i = true),
        regProb (run (grover M) (uniform M) x (groverTwoSteps M)) i ∧
      (groverTwoSteps M : ℝ) ≤ Real.pi * Real.sqrt M / 4 := by
  have hM0 : (0 : ℝ) < M := by positivity
  have h2M_pos : (0 : ℝ) < 2 / M := by positivity
  set θ := searchAngle M 2
  have hs : Real.sin θ = Real.sqrt (2 / M) := by
    simpa [θ] using sin_searchAngle (N := M) (t := 2) (by omega)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h2M_pos)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set T := groverTwoSteps M
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ) < T + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, groverTwoSteps_le hM⟩
  have hsum :
      (∑ i ∈ univ.filter (fun i : Fin M => x i = true),
        regProb (run (grover M) (uniform M) x T) i) =
      Real.sin ((2 * (T : ℝ) + 1) * θ) ^ 2 := by
    have hterm : ∀ i ∈ univ.filter (fun i : Fin M => x i = true),
        regProb (run (grover M) (uniform M) x T) i =
          Real.sin ((2 * (T : ℝ) + 1) * θ) ^ 2 / 2 := by
      intro i hi
      have hxi : x i = true := (Finset.mem_filter.mp hi).2
      rw [regProb_eq_sum]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton,
        run_grover_of_weight (by omega : 0 < M) x T, groverControl_mk, hxi, hx, ↓reduceIte,
        Bool.false_eq_true, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      push_cast
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun i : Fin M => x i = true)).card = 2 := hx
    rw [hcard]
    push_cast
    ring
  rw [hsum]
  set y := (2 * (T : ℝ) + 1) * θ
  have hy1 : y ≤ Real.pi / 2 + θ := by
    nlinarith [(le_div_iff₀ (by positivity)).mp hT1, show y = (2 * (T : ℝ) + 1) * θ from rfl]
  have hy2 : Real.pi / 2 - θ < y := by
    nlinarith [(div_lt_iff₀ (by positivity)).mp hT2, show y = (2 * (T : ℝ) + 1) * θ from rfl]
  have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
    rw [← Real.sin_pi_div_two_sub]
    have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
    have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    nlinarith
  rw [hs, Real.sq_sqrt h2M_pos.le] at hcos
  nlinarith [Real.sin_sq_add_cos_sq y]

/-! ### Lifting `Cslib.Quantum.grover M` along an embedding `f : Fin M ↪ Fin N` -/

/-- Basis embedding `(i, b, u) ↦ (f i, b, u)` from `Fin M × Bool × Unit` to
`Fin N × Bool × Unit`. -/
@[expose] def groverEmb {M N : ℕ} (f : Fin M ↪ Fin N) :
    (Fin M × Bool × Unit) ↪ (Fin N × Bool × Unit) where
  toFun p := (f p.1, p.2.1, p.2.2)
  inj' p₁ p₂ h := by
    obtain ⟨i₁, b₁, ⟨⟩⟩ := p₁
    obtain ⟨i₂, b₂, ⟨⟩⟩ := p₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (Prod.ext h.2.1 rfl)

/-- Isometry embedding `State M Unit` into `State N Unit` by extending with `0` outside `f`. -/
noncomputable def embedGroverState {M N : ℕ} (f : Fin M ↪ Fin N) :
    State M Unit →ₗᵢ[ℂ] State N Unit :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (groverEmb f)

theorem embedGroverState_apply_image {M N : ℕ} (f : Fin M ↪ Fin N) (ψ : State M Unit)
    (i : Fin M) (b : Bool) :
    (embedGroverState f ψ).ofLp (f i, b, ()) = ψ.ofLp (i, b, ()) := by
  change Function.extend (groverEmb f) ψ.ofLp 0 (groverEmb f (i, b, ())) = ψ.ofLp (i, b, ())
  exact (groverEmb f).injective.extend_apply ψ.ofLp 0 (i, b, ())

theorem embedGroverState_apply_not_mem {M N : ℕ} (f : Fin M ↪ Fin N) (ψ : State M Unit)
    (q : Fin N) (b : Bool) (hq : ∀ i : Fin M, f i ≠ q) :
    (embedGroverState f ψ).ofLp (q, b, ()) = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ ψ
  rintro ⟨⟨i, b', u⟩, heq⟩
  exact hq i (Prod.mk.inj heq).1

private theorem phaseOracle_embedGroverState {M N : ℕ} (f : Fin M ↪ Fin N)
    (x : Fin N → Bool) (ψ : State M Unit) :
    phaseOracle x (embedGroverState f ψ) = embedGroverState f (phaseOracle (x ∘ f) ψ) := by
  ext ⟨q, b, ⟨⟩⟩
  rw [phaseOracle_apply]
  by_cases hq : ∃ i : Fin M, f i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [embedGroverState_apply_image, embedGroverState_apply_image, phaseOracle_apply]
    rfl
  · push Not at hq
    rw [embedGroverState_apply_not_mem f _ q b hq, embedGroverState_apply_not_mem f _ q b hq,
      mul_zero]

/-- Householder unitary preparing `embedGroverState f (uniform M)` from `|q₀, false, ()⟩`. -/
noncomputable def prepUniform {M N : ℕ} (q₀ : Fin N) (f : Fin M ↪ Fin N) :
    State N Unit ≃ₗᵢ[ℂ] State N Unit :=
  (ℂ ∙ (ket (q₀, false, ()) + embedGroverState f (uniform M))).reflection

private theorem prepUniform_ket {M N : ℕ} (hM : 0 < M) (q₀ : Fin N) (f : Fin M ↪ Fin N) :
    prepUniform q₀ f (ket (q₀, false, ())) = embedGroverState f (uniform M) := by
  set u : State N Unit := ket (q₀, false, ())
  set v : State N Unit := embedGroverState f (uniform M)
  have hu : ‖u‖ = 1 := norm_ket _
  have hv : ‖v‖ = 1 := by rw [LinearIsometry.norm_map, norm_uniform hM]
  have hvf : ∀ q : Fin N, v.ofLp (q, false, ()) = 0 := fun q => by
    by_cases hq : ∃ i : Fin M, f i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [embedGroverState_apply_image]; rfl
    · push Not at hq
      exact embedGroverState_apply_not_mem f _ q false hq
  have hvu : inner ℂ v u = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, u, ket_apply]
    rw [Finset.sum_eq_single (q₀, false, ())]
    · simp [hvf q₀]
    · intro p _ hp; simp [hp]
    · simp
  have huv : inner ℂ u v = 0 := by rw [← inner_conj_symm, hvu, map_zero]
  have hinner_wu : inner ℂ (u + v) u = 1 := by
    rw [inner_add_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu, hvu]
    simp
  have hinner_self := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + v)
  rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, hu, hv, huv, hvu] at hinner_self
  have hnorm_w_sq : (RCLike.ofReal (‖u + v‖ ^ 2) : ℂ) = 2 := by
    rw [RCLike.ofReal_pow, ← hinner_self]
    norm_num
  change (ℂ ∙ (u + v)).reflection u = v
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, hinner_wu, hnorm_w_sq]
  ext p
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Lifted Grover diffusion operator `2 |s_f⟩⟨s_f| - I` on `State N Unit`. -/
noncomputable def liftDiffusion {M N : ℕ} (f : Fin M ↪ Fin N) :
    State N Unit ≃ₗᵢ[ℂ] State N Unit :=
  (ℂ ∙ embedGroverState f (uniform M)).reflection

private theorem liftDiffusion_embedGroverState {M N : ℕ} (f : Fin M ↪ Fin N) (ψ : State M Unit) :
    liftDiffusion f (embedGroverState f ψ) = embedGroverState f (diffusion M ψ) := by
  rw [liftDiffusion, diffusion, Submodule.reflection_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    LinearIsometry.inner_map_map, LinearIsometry.norm_map, map_sub, map_nsmul, map_smul]

/-- Grover's algorithm lifted along `f : Fin M ↪ Fin N` inside `State N Unit`. -/
noncomputable def liftedGrover {M N : ℕ} (q₀ : Fin N) (f : Fin M ↪ Fin N) :
    ℕ → State N Unit →ₗᵢ[ℂ] State N Unit
  | 0 => (prepUniform q₀ f).toLinearIsometry
  | _ + 1 => (liftDiffusion f).toLinearIsometry

/-- Exact simulation of `Cslib.Quantum.grover M` by `liftedGrover q₀ f`. -/
theorem run_liftedGrover {M N : ℕ} (hM : 0 < M) (q₀ : Fin N) (f : Fin M ↪ Fin N)
    (x : Fin N → Bool) (k : ℕ) :
    run (liftedGrover q₀ f) (ket (q₀, false, ())) x k =
      embedGroverState f (run (grover M) (uniform M) (x ∘ f) k) := by
  induction k with
  | zero =>
    simpa [run, liftedGrover, grover] using prepUniform_ket hM q₀ f
  | succ k ih =>
    rw [run, run, ih, liftedGrover, grover, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_toLinearIsometry, phaseOracle_embedGroverState,
      liftDiffusion_embedGroverState]

/-! ### Enumerating `Δ_τ` and `Δ_τ \ {u}` inside `Fin (2 ^ n)` -/

/-- The `u`-th string of `Δ_τ`, obtained by flipping the `u`-th `1`-bit of `τ`. -/
@[expose] def deltaElem {n : ℕ} (τ : BitString n) (u : Fin (weight τ)) : BitString n :=
  flipBit τ ((onesList τ)[u.val]'(by rw [onesList_length]; exact u.isLt))

theorem deltaElem_mem_deltaStrings {n : ℕ} (τ : BitString n) (u : Fin (weight τ)) :
    deltaElem τ u ∈ deltaStrings τ := by
  have hlt : u.val < (onesList τ).length := by rw [onesList_length]; exact u.isLt
  refine mem_deltaStrings.mpr ⟨(onesList τ)[u.val]'hlt, ?_, rfl⟩
  exact (mem_onesList τ _).mp (List.getElem_mem hlt)

theorem deltaElem_injective {n : ℕ} (τ : BitString n) : Function.Injective (deltaElem τ) := by
  intro u₁ u₂ h
  have hflip := flipBit_injective_on_idx τ h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (onesList_nodup τ)).mp hflip)

/-- Every element of `Δ_τ` is `deltaElem τ u` for a unique `u : Fin (weight τ)`. -/
theorem exists_deltaElem_eq {n : ℕ} {τ x : BitString n} (hx : x ∈ deltaStrings τ) :
    ∃ u : Fin (weight τ), deltaElem τ u = x := by
  obtain ⟨j, hj, rfl⟩ := mem_deltaStrings.mp hx
  have hmem : j ∈ onesList τ := (mem_onesList τ j).mpr hj
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, by rw [← onesList_length]; exact hk⟩, ?_⟩
  simp [deltaElem, hget]

/-- Injective embedding of `Δ_τ` (size `weight τ`) into `Fin (2 ^ n)`. -/
@[expose] def deltaEmb {n : ℕ} (τ : BitString n) : Fin (weight τ) ↪ Fin (2 ^ n) where
  toFun u := BitString.equivFin n (deltaElem τ u)
  inj' _ _ h := deltaElem_injective τ ((BitString.equivFin n).injective h)

/-- Injective embedding of `Δ_τ \ {deltaElem τ u}` (size `weight τ - 1`) into `Fin (2 ^ n)`. -/
@[expose] def deltaEraseEmb {n : ℕ} (τ : BitString n) (hpos : 1 ≤ weight τ)
    (u : Fin (weight τ)) : Fin (weight τ - 1) ↪ Fin (2 ^ n) where
  toFun v :=
    let u' : Fin ((weight τ - 1) + 1) := u.cast (by omega)
    deltaEmb τ ((u'.succAbove v).cast (by omega))
  inj' v₁ v₂ h := by
    have h1 := (deltaEmb τ).injective h
    have h2 : (u.cast (by omega : weight τ = (weight τ - 1) + 1)).succAbove v₁ =
        (u.cast (by omega : weight τ = (weight τ - 1) + 1)).succAbove v₂ :=
      Fin.ext (by simpa using congrArg Fin.val h1)
    exact Fin.succAbove_right_injective h2

theorem deltaEraseEmb_ne_self {n : ℕ} (τ : BitString n) (hpos : 1 ≤ weight τ)
    (u : Fin (weight τ)) (v : Fin (weight τ - 1)) :
    deltaEraseEmb τ hpos u v ≠ deltaEmb τ u := by
  intro heq
  have h1 := (deltaEmb τ).injective heq
  have h2 : (u.cast (by omega : weight τ = (weight τ - 1) + 1)).succAbove v =
      u.cast (by omega : weight τ = (weight τ - 1) + 1) :=
    Fin.ext (by simpa using congrArg Fin.val h1)
  exact Fin.succAbove_ne _ _ h2

/-! ### Phase 2 inner workspace and subroutines (small `|τ| ≤ B` scan and large `|τ| > B` Grover) -/

/-- Phase 2 inner workspace: `(firstQueryReg, foundMask)` where `firstQueryReg` stores the outcome
of Stage 2a and `foundMask` stores classical query outcomes for small `|τ| ≤ B`. -/
abbrev Phase2Work (n : ℕ) := (Fin (2 ^ n) × Bool) × BitString n

/-- Full workspace of Algorithm 4: `Phase2Work n × BitString n` (with `τ` on the right for
`Cslib.Quantum.controlled`). -/
abbrev Alg4Work (n : ℕ) := Phase2Work n × BitString n

/-- Lift an isometry `U : State (2^n) Unit →ₗᵢ[ℂ] State (2^n) Unit` to `State (2^n) (Phase2Work n)`
acting on `(q, b)` and leaving `Phase2Work n` untouched. -/
noncomputable def liftUnitToPhase2 {n : ℕ}
    (U : State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit) :
    State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  let e : (Fin (2 ^ n) × Bool × Phase2Work n) ≃ (Fin (2 ^ n) × Bool × (Unit × Phase2Work n)) :=
    { toFun := fun (q, b, w) => (q, b, (), w)
      invFun := fun (q, b, _, w) => (q, b, w)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun (_, _, (), _) => rfl }
  let iso : State (2 ^ n) (Phase2Work n) ≃ₗᵢ[ℂ] State (2 ^ n) (Unit × Phase2Work n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  iso.symm.toLinearIsometry.comp
    ((controlled fun _ : Phase2Work n => U).comp iso.toLinearIsometry)

private theorem liftUnitToPhase2_apply {n : ℕ}
    (U : State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit)
    (ψ : State (2 ^ n) (Phase2Work n)) (q : Fin (2 ^ n)) (b : Bool) (w : Phase2Work n) :
    (liftUnitToPhase2 U ψ).ofLp (q, b, w) =
      (U (WithLp.toLp 2 fun (q', b', _) => ψ.ofLp (q', b', w))).ofLp (q, b, ()) := rfl

private theorem liftUnitToPhase2_run {n : ℕ}
    (U : ℕ → State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit)
    (ψ₀ : State (2 ^ n) Unit) (w₀ : Phase2Work n) (x : Fin (2 ^ n) → Bool) (k : ℕ) :
    run (fun t => liftUnitToPhase2 (U t))
      (WithLp.toLp 2 fun (q, b, w) => if w = w₀ then ψ₀.ofLp (q, b, ()) else 0) x k =
    WithLp.toLp 2 fun (q, b, w) =>
      if w = w₀ then (run U ψ₀ x k).ofLp (q, b, ()) else 0 := by
  induction k with
  | zero =>
    ext ⟨q, b, w⟩
    rw [run, liftUnitToPhase2_apply, run]
    by_cases hw : w = w₀
    · subst hw
      simp only [↓reduceIte]
    · simp only [hw, ↓reduceIte]
      have h0 : (WithLp.toLp 2 fun (_ : Fin (2 ^ n) × Bool × Unit) => (0 : ℂ) :
          State (2 ^ n) Unit) = 0 := rfl
      rw [h0, map_zero]; rfl
  | succ k ih =>
    ext ⟨q, b, w⟩
    rw [run, ih, liftUnitToPhase2_apply, run]
    by_cases hw : w = w₀
    · subst hw
      simp only [↓reduceIte]
      refine congrArg (fun v => (U (k + 1) v).ofLp (q, b, ())) ?_
      ext ⟨q', b', ⟨⟩⟩
      simp [phaseOracle_apply]
    · simp only [hw, ↓reduceIte]
      have h0 : (WithLp.toLp 2 fun (p : Fin (2 ^ n) × Bool × Unit) =>
          (phaseOracle x (WithLp.toLp 2 fun (q', b', w') =>
            if w' = w₀ then (run U ψ₀ x k).ofLp (q', b', ()) else 0)).ofLp (p.1, p.2.1, w) :
          State (2 ^ n) Unit) = 0 := by
        ext ⟨q', b', ⟨⟩⟩
        simp [phaseOracle_apply, hw]
      rw [h0, map_zero]; rfl

/-! #### Subcase A: exact classical scan of `Δ_τ` when `|τ| < max B 3` -/

/-- Basis permutation XORing the query register with `z : BitString n`. -/
@[expose] def xorQueryPerm {n : ℕ} (z : BitString n) :
    Equiv.Perm (Fin (2 ^ n) × Bool × Phase2Work n) where
  toFun p := (BitString.equivFin n ((BitString.equivFin n).symm p.1 + z), p.2.1, p.2.2)
  invFun p := (BitString.equivFin n ((BitString.equivFin n).symm p.1 + z), p.2.1, p.2.2)
  left_inv p := by
    obtain ⟨q, b, w⟩ := p
    dsimp only
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    rw [Equiv.symm_apply_apply, add_assoc]
    have h0 : z + z = 0 := by funext l; change (z l ^^ z l) = false; simp
    rw [h0, add_zero, Equiv.apply_symm_apply]
  right_inv p := by
    obtain ⟨q, b, w⟩ := p
    dsimp only
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    rw [Equiv.symm_apply_apply, add_assoc]
    have h0 : z + z = 0 := by funext l; change (z l ^^ z l) = false; simp
    rw [h0, add_zero, Equiv.apply_symm_apply]

/-- Basis permutation swapping control bit `b` with bit `j` of `foundMask`. -/
@[expose] def swapCtrlMaskPerm {n : ℕ} (j : Fin n) :
    Equiv.Perm (Fin (2 ^ n) × Bool × Phase2Work n) where
  toFun p := (p.1, p.2.2.2 j, (p.2.2.1, Function.update p.2.2.2 j p.2.1))
  invFun p := (p.1, p.2.2.2 j, (p.2.2.1, Function.update p.2.2.2 j p.2.1))
  left_inv p := by
    obtain ⟨q, b, ⟨slot, mask⟩⟩ := p
    dsimp only
    refine Prod.ext rfl (Prod.ext (by simp) (Prod.ext rfl ?_))
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  right_inv p := by
    obtain ⟨q, b, ⟨slot, mask⟩⟩ := p
    dsimp only
    refine Prod.ext rfl (Prod.ext (by simp) (Prod.ext rfl ?_))
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]

private def scanQueryStr {n : ℕ} (τ : BitString n) (r : ℕ) : BitString n :=
  match (onesList τ)[r]? with
  | some j => flipBit τ j
  | none => 0

private noncomputable def scanPre {n : ℕ} (τ : BitString n) (r : ℕ) :
    State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  hadCtrl.comp (permute (xorQueryPerm (scanQueryStr τ r))).toLinearIsometry

private noncomputable def scanPost {n : ℕ} (τ : BitString n) (r : ℕ) :
    State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  match (onesList τ)[r]? with
  | some j =>
      (permute (xorQueryPerm (flipBit τ j))).toLinearIsometry.comp
        ((permute (swapCtrlMaskPerm j)).toLinearIsometry.comp hadCtrl)
  | none =>
      (permute (xorQueryPerm 0)).toLinearIsometry.comp hadCtrl

/-- Exact scan algorithm querying every string in `Δ_τ` in `weight τ` queries and recording the
bits into `foundMask`, then staying parked (`ctrl = false`) for all later queries. -/
noncomputable def exactScanU {n : ℕ} (τ : BitString n) :
    ℕ → State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  fun t =>
    if weight τ = 0 then LinearIsometry.id
    else if t = 0 then scanPre τ 0
    else if t < weight τ then (scanPre τ t).comp (scanPost τ (t - 1))
    else if t = weight τ then scanPost τ (weight τ - 1)
    else LinearIsometry.id

theorem run_exactScanU {n : ℕ} (τ : BitString n) (S : Finset (BitString n))
    {Q : ℕ} (hQ : weight τ ≤ Q) :
    let q₀ : Fin (2 ^ n) := BitString.equivFin n 0
    let mask : BitString n := fun j => τ j && subSetOracle S (flipBit τ j)
    run (exactScanU τ) (ket (q₀, false, ((q₀, false), 0))) (subSetOracleInput S) Q =
      ket (q₀, false, ((q₀, false), mask)) := by
  intro q₀ mask
  set o := subSetOracleInput S
  let prefixMask (t : ℕ) : BitString n :=
    fun j => decide (∃ r < t, (onesList τ)[r]? = some j) && subSetOracle S (flipBit τ j)
  have hstep : ∀ (r : ℕ) (hr : r < weight τ) (m : BitString n)
      (hm : m ((onesList τ)[r]'(by rw [onesList_length]; exact hr)) = false),
      scanPost τ r (phaseOracle o (scanPre τ r (ket (q₀, false, ((q₀, false), m))))) =
        ket (q₀, false, ((q₀, false),
          Function.update m ((onesList τ)[r]'(by rw [onesList_length]; exact hr))
            (subSetOracle S
              (flipBit τ ((onesList τ)[r]'(by rw [onesList_length]; exact hr)))))) := by
    intro r hr m hm
    have hlt_len : r < (onesList τ).length := by rw [onesList_length]; exact hr
    set j := (onesList τ)[r]'hlt_len
    have hget : (onesList τ)[r]? = some j := List.getElem?_eq_getElem hlt_len
    simp only [scanPre, scanPost, scanQueryStr, hget, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [permute_ket]
    have hxor0 : xorQueryPerm (flipBit τ j) (q₀, false, ((q₀, false), m)) =
        (BitString.equivFin n (flipBit τ j), false, ((q₀, false), m)) := by
      simp [xorQueryPerm, q₀]
    rw [hxor0, hadCtrl_phaseOracle_hadCtrl_eq_permute, permute_ket]
    have hbit : bitFlip o (BitString.equivFin n (flipBit τ j), false, ((q₀, false), m)) =
        (BitString.equivFin n (flipBit τ j), subSetOracle S (flipBit τ j), ((q₀, false), m)) := by
      simp [bitFlip, o, subSetOracleInput_apply]
    rw [hbit, permute_ket, permute_ket]
    congr 1
    simp only [swapCtrlMaskPerm, xorQueryPerm, Equiv.coe_fn_mk, hm, Equiv.symm_apply_apply]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    have h0 : flipBit τ j + flipBit τ j = 0 := by
      funext l; change (flipBit τ j l ^^ flipBit τ j l) = false; simp
    rw [h0]
  by_cases hw0 : weight τ = 0
  · have hmask0 : mask = 0 := by
      funext j
      have hτj : τ j = false := by
        by_contra hne
        have h1 : 1 ≤ weight τ := by
          rw [← card_idxSet]
          exact Finset.one_le_card.mpr ⟨j, by simp [Bool.eq_true_of_not_eq_false hne]⟩
        omega
      simp [mask, hτj, Bool.zero_eq_false]
    rw [hmask0]
    induction Q with
    | zero => simp [run, exactScanU, hw0]
    | succ Q ih =>
      rw [run, ih (by omega), exactScanU]
      simp only [hw0, ↓reduceIte, LinearIsometry.id_apply]
      exact phaseOracle_eq_self fun i w => by simp [ket_apply]
  · have hrec : ∀ t : ℕ, t ≤ weight τ →
        run (exactScanU τ) (ket (q₀, false, ((q₀, false), 0))) o t =
          if t < weight τ then scanPre τ t (ket (q₀, false, ((q₀, false), prefixMask t)))
          else ket (q₀, false, ((q₀, false), prefixMask (weight τ))) := by
      intro t ht
      induction t with
      | zero =>
        have h0lt : 0 < weight τ := by omega
        have hm0 : prefixMask 0 = 0 := by
          funext j; simp [prefixMask, Bool.zero_eq_false]
        simp only [run, exactScanU, hw0, h0lt, ↓reduceIte, hm0]
      | succ t ih =>
        have htlt : t < weight τ := by omega
        have hprev := ih (by omega)
        simp only [htlt, ↓reduceIte] at hprev
        have hlt_len : t < (onesList τ).length := by rw [onesList_length]; exact htlt
        set j := (onesList τ)[t]'hlt_len
        have hm_false : prefixMask t j = false := by
          simp only [prefixMask, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          rintro ⟨r, hr, hget⟩
          have hr_len : r < (onesList τ).length := by omega
          rw [List.getElem?_eq_getElem hr_len, Option.some.injEq] at hget
          have heq := (List.Nodup.getElem_inj_iff (onesList_nodup τ)).mp hget
          omega
        have hupd_eq :
            Function.update (prefixMask t) j (subSetOracle S (flipBit τ j)) =
              prefixMask (t + 1) := by
          funext l
          by_cases hlj : l = j
          · subst hlj
            simp only [Function.update_self, prefixMask]
            have hex : ∃ r < t + 1, (onesList τ)[r]? = some j :=
              ⟨t, by omega, List.getElem?_eq_getElem hlt_len⟩
            simp only [decide_eq_true hex, Bool.true_and]
          · simp only [Function.update_of_ne hlj, prefixMask]
            congr 1
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨r, hr, hget⟩; exact ⟨r, by omega, hget⟩
            · rintro ⟨r, hr, hget⟩
              refine ⟨r, ?_, hget⟩
              by_cases hrt : r = t
              · subst hrt
                rw [List.getElem?_eq_getElem hlt_len, Option.some.injEq] at hget
                exact absurd hget.symm hlj
              · omega
        have hstep_t := hstep t htlt (prefixMask t) hm_false
        rw [hupd_eq] at hstep_t
        rw [run, hprev]
        by_cases hlt1 : t + 1 < weight τ
        · have hne_t : t + 1 ≠ 0 := Nat.succ_ne_zero t
          simp only [exactScanU, hw0, hne_t, hlt1, ↓reduceIte,
            LinearIsometry.coe_comp, Function.comp_apply, Nat.add_sub_cancel]
          rw [hstep_t]
        · have heq : t + 1 = weight τ := by omega
          rw [heq]
          simp only [exactScanU, hw0, lt_self_iff_false, ↓reduceIte]
          have : weight τ - 1 = t := by omega
          rw [this, hstep_t, heq]
    have hmask_eq : prefixMask (weight τ) = mask := by
      funext j
      simp only [prefixMask, mask]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨r, _, hget⟩
        exact (mem_onesList τ j).mp (List.mem_of_getElem? hget)
      · intro hτj
        have hmem : j ∈ onesList τ := (mem_onesList τ j).mpr hτj
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨r, by rw [← onesList_length]; exact hr,
          List.getElem?_eq_getElem hr ▸ congrArg some hget⟩
    have hbase := hrec (weight τ) le_rfl
    simp only [lt_self_iff_false, ↓reduceIte, hmask_eq] at hbase
    induction Q, hQ using Nat.le_induction with
    | base => exact hbase
    | succ Q hle ih =>
      have hne0 : Q + 1 ≠ 0 := Nat.succ_ne_zero Q
      have hnlt : ¬(Q + 1 < weight τ) := by omega
      have hneq : Q + 1 ≠ weight τ := by omega
      rw [run, ih, exactScanU]
      simp only [hw0, hne0, hnlt, hneq, ↓reduceIte, LinearIsometry.id_apply]
      exact phaseOracle_eq_self fun i w => by simp [ket_apply]

/-! #### Subcase B: Two-stage Grover search on `Δ_τ` for `|τ| ≥ 3` -/

/-- Basis permutation swapping `(q, b)` with the saved first-stage slot `(q₁, b₁)` in
`Phase2Work n`. -/
@[expose] def swapStage1Perm {n : ℕ} :
    Equiv.Perm (Fin (2 ^ n) × Bool × Phase2Work n) where
  toFun p := (p.2.2.1.1, p.2.2.1.2, ((p.1, p.2.1), p.2.2.2))
  invFun p := (p.2.2.1.1, p.2.2.1.2, ((p.1, p.2.1), p.2.2.2))
  left_inv | (_, _, ((_, _), _)) => rfl
  right_inv | (_, _, ((_, _), _)) => rfl

/-- Decode whether `q₁` lies in the image of `deltaEmb τ : Fin (weight τ) ↪ Fin (2 ^ n)`. -/
@[expose] def decodeDeltaIdx {n : ℕ} (τ : BitString n) (q₁ : Fin (2 ^ n)) :
    Option (Fin (weight τ)) :=
  (List.finRange (weight τ)).find? fun u => decide (deltaEmb τ u = q₁)

theorem decodeDeltaIdx_deltaEmb {n : ℕ} (τ : BitString n) (u : Fin (weight τ)) :
    decodeDeltaIdx τ (deltaEmb τ u) = some u := by
  rw [decodeDeltaIdx]
  cases h : (List.finRange (weight τ)).find? (fun v => decide (deltaEmb τ v = deltaEmb τ u)) with
  | none =>
    have := List.find?_eq_none.mp h u (List.mem_finRange u)
    simp at this
  | some v =>
    have hv := List.find?_some h
    simp only [decide_eq_true_eq] at hv
    exact congrArg some ((deltaEmb τ).injective hv)

/-- Lift a family of `State (2^n) Unit` isometries controlled on `Phase2Work n` to
`State (2^n) (Phase2Work n)`. -/
noncomputable def controlledPhase2 {n : ℕ}
    (V : Phase2Work n → State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit) :
    State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  let e : (Fin (2 ^ n) × Bool × Phase2Work n) ≃ (Fin (2 ^ n) × Bool × (Unit × Phase2Work n)) :=
    { toFun := fun (q, b, w) => (q, b, (), w)
      invFun := fun (q, b, _, w) => (q, b, w)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun (_, _, (), _) => rfl }
  let iso : State (2 ^ n) (Phase2Work n) ≃ₗᵢ[ℂ] State (2 ^ n) (Unit × Phase2Work n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  iso.symm.toLinearIsometry.comp ((controlled V).comp iso.toLinearIsometry)

private theorem controlledPhase2_apply {n : ℕ}
    (V : Phase2Work n → State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit)
    (ψ : State (2 ^ n) (Phase2Work n)) (q : Fin (2 ^ n)) (b : Bool) (w : Phase2Work n) :
    (controlledPhase2 V ψ).ofLp (q, b, w) =
      (V w (WithLp.toLp 2 fun (q', b', _) => ψ.ofLp (q', b', w))).ofLp (q, b, ()) := rfl

private theorem controlledPhase2_run {n : ℕ}
    (V : Phase2Work n → ℕ → State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit)
    (ψ₀ : State (2 ^ n) (Phase2Work n)) (x : Fin (2 ^ n) → Bool)
    (q : Fin (2 ^ n)) (b : Bool) (w : Phase2Work n) (k : ℕ) :
    (run (fun t => controlledPhase2 fun w' => V w' t) ψ₀ x k).ofLp (q, b, w) =
      (run (V w) (WithLp.toLp 2 fun (q', b', _) => ψ₀.ofLp (q', b', w)) x k).ofLp (q, b, ()) := by
  induction k generalizing q b with
  | zero =>
    rw [run, run, controlledPhase2_apply]
  | succ k ih =>
    rw [run, run, controlledPhase2_apply]
    refine congrArg (fun v => (V w (k + 1) v).ofLp (q, b, ())) ?_
    ext ⟨q', b', ⟨⟩⟩
    simp [phaseOracle_apply, ih]

/-- Two-stage Grover unitary schedule on `Δ_τ` for `weight τ ≥ 3`. -/
noncomputable def twoStageGroverU {n : ℕ} (τ : BitString n) (h3 : 3 ≤ weight τ) :
    ℕ → State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  let q₀ : Fin (2 ^ n) := BitString.equivFin n 0
  let k₁ := groverTwoSteps (weight τ)
  let k₂ := groverOneSteps (weight τ - 1)
  let stage2U (w : Phase2Work n) (r : ℕ) : State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit :=
    match decodeDeltaIdx τ w.1.1 with
    | some u => liftedGrover q₀ (deltaEraseEmb τ (by omega) u) r
    | none => LinearIsometry.id
  fun t =>
    if t < k₁ then
      liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t)
    else if t = k₁ then
      if k₂ = 0 then
        flipCtrl.toLinearIsometry.comp
          ((controlledPhase2 (fun w => stage2U w 0)).comp
            ((permute swapStage1Perm).toLinearIsometry.comp
              (liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) k₁))))
      else
        (controlledPhase2 (fun w => stage2U w 0)).comp
          ((permute swapStage1Perm).toLinearIsometry.comp
            (liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) k₁)))
    else if t < k₁ + k₂ then
      controlledPhase2 (fun w => stage2U w (t - k₁))
    else if t = k₁ + k₂ then
      flipCtrl.toLinearIsometry.comp (controlledPhase2 (fun w => stage2U w k₂))
    else
      LinearIsometry.id

/-- Exact final state of `twoStageGroverU τ` after `Q ≥ k₁ + k₂` queries. -/
theorem run_twoStageGroverU {n : ℕ} (τ : BitString n) (h3 : 3 ≤ weight τ)
    (x : Fin (2 ^ n) → Bool) {Q : ℕ}
    (hQ : groverTwoSteps (weight τ) + groverOneSteps (weight τ - 1) ≤ Q)
    (q₂ : Fin (2 ^ n)) (b₂ : Bool) (w : Phase2Work n) :
    let q₀ : Fin (2 ^ n) := BitString.equivFin n 0
    let k₁ := groverTwoSteps (weight τ)
    let k₂ := groverOneSteps (weight τ - 1)
    (run (twoStageGroverU τ h3) (ket (q₀, false, ((q₀, false), 0))) x Q).ofLp (q₂, b₂, w) =
      if b₂ = false ∧ w.1.2 = true ∧ w.2 = 0 then
        match decodeDeltaIdx τ w.1.1 with
        | some u =>
            (embedGroverState (deltaEmb τ)
              (run (grover (weight τ)) (uniform (weight τ)) (x ∘ deltaEmb τ) k₁)).ofLp
                (w.1.1, true, ()) *
            (embedGroverState (deltaEraseEmb τ (by omega) u)
              (run (grover (weight τ - 1)) (uniform (weight τ - 1))
                (x ∘ deltaEraseEmb τ (by omega) u) k₂)).ofLp (q₂, true, ())
        | none => 0
      else 0 := by
  intro q₀ k₁ k₂
  let stage2U (w' : Phase2Work n) (r : ℕ) : State (2 ^ n) Unit →ₗᵢ[ℂ] State (2 ^ n) Unit :=
    match decodeDeltaIdx τ w'.1.1 with
    | some u => liftedGrover q₀ (deltaEraseEmb τ (by omega) u) r
    | none => LinearIsometry.id
  set w₀ : Phase2Work n := ((q₀, false), 0)
  -- Step 1: state after `k₁` queries of Stage 2a (before swap + Stage 2b prep).
  set ψ₁ := run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
    (ket (q₀, false, w₀)) x k₁
  have hψ₁_eq : ψ₁ = WithLp.toLp 2 fun (q, b, w') =>
      if w' = w₀ then
        (embedGroverState (deltaEmb τ)
          (run (grover (weight τ)) (uniform (weight τ)) (x ∘ deltaEmb τ) k₁)).ofLp (q, b, ())
      else 0 := by
    have hinit : (ket (q₀, false, w₀) : State (2 ^ n) (Phase2Work n)) =
        WithLp.toLp 2 fun (q, b, w') =>
          if w' = w₀ then (ket (q₀, false, ()) : State (2 ^ n) Unit).ofLp (q, b, ()) else 0 := by
      ext ⟨q, b, w'⟩
      by_cases hw : w' = w₀ <;> simp [ket_apply, hw]
    rw [show ψ₁ = run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
      (WithLp.toLp 2 fun (q, b, w') =>
        if w' = w₀ then (ket (q₀, false, ()) : State (2 ^ n) Unit).ofLp (q, b, ()) else 0) x k₁
      from by rw [← hinit]]
    rw [liftUnitToPhase2_run, run_liftedGrover (by omega)]
  -- Step 2: state right after swapping `(q, b)` with `w.1`.
  set ψ_swap := permute swapStage1Perm ψ₁
  have hψ_swap : ∀ (q : Fin (2 ^ n)) (b : Bool) (w' : Phase2Work n),
      ψ_swap.ofLp (q, b, w') =
        if q = q₀ ∧ b = false ∧ w'.2 = 0 ∧ w'.1.2 = true then
          (embedGroverState (deltaEmb τ)
            (run (grover (weight τ)) (uniform (weight τ)) (x ∘ deltaEmb τ) k₁)).ofLp
              (w'.1.1, true, ())
        else 0 := by
    intro q b ⟨⟨q₁, b₁⟩, mask⟩
    simp only [ψ_swap, permute_apply, swapStage1Perm, Equiv.symm_mk, Equiv.coe_fn_mk, hψ₁_eq,
      w₀, Prod.mk.injEq]
    by_cases hc : q = q₀ ∧ b = false ∧ mask = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      simp only [true_and, and_self]
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hq : ∃ u : Fin (weight τ), deltaEmb τ u = q₁
        · obtain ⟨u, rfl⟩ := hq
          rw [embedGroverState_apply_image, run_grover_of_weight (by omega)]
          simp [groverControl]
        · push Not at hq
          exact embedGroverState_apply_not_mem _ _ q₁ false hq
      · simp
    · have hnot1 : ¬((q = q₀ ∧ b = false) ∧ mask = 0) := fun h => hc ⟨h.1.1, h.1.2, h.2⟩
      have hnot2 : ¬(q = q₀ ∧ b = false ∧ mask = 0 ∧ b₁ = true) := fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hnot1, hnot2]
  -- Step 3: unparked state at `k₁ + k₂` queries (before final `flipCtrl`).
  have hmid_run : ∀ (q : Fin (2 ^ n)) (b : Bool) (w' : Phase2Work n),
      (run (fun r => controlledPhase2 fun w'' => stage2U w'' r) ψ_swap x k₂).ofLp (q, b, w') =
        if w'.1.2 = true ∧ w'.2 = 0 then
          match decodeDeltaIdx τ w'.1.1 with
          | some u =>
              (embedGroverState (deltaEmb τ)
                (run (grover (weight τ)) (uniform (weight τ)) (x ∘ deltaEmb τ) k₁)).ofLp
                  (w'.1.1, true, ()) *
              (embedGroverState (deltaEraseEmb τ (by omega) u)
                (run (grover (weight τ - 1)) (uniform (weight τ - 1))
                  (x ∘ deltaEraseEmb τ (by omega) u) k₂)).ofLp (q, b, ())
          | none => 0
        else 0 := by
    intro q b w'
    rw [controlledPhase2_run]
    let amp₁ : ℂ :=
      if w'.1.2 = true ∧ w'.2 = 0 then
        (embedGroverState (deltaEmb τ)
          (run (grover (weight τ)) (uniform (weight τ)) (x ∘ deltaEmb τ) k₁)).ofLp
            (w'.1.1, true, ())
      else 0
    have hslice_eq :
        (WithLp.toLp 2 fun (q', b', _) => ψ_swap.ofLp (q', b', w') : State (2 ^ n) Unit) =
          amp₁ • ket (q₀, false, ()) := by
      ext ⟨q', b', ⟨⟩⟩
      simp only [hψ_swap, PiLp.smul_apply, smul_eq_mul, ket_apply,
        Prod.mk.injEq, and_true, amp₁]
      by_cases h1 : q' = q₀ ∧ b' = false <;> by_cases h2 : w'.1.2 = true ∧ w'.2 = 0 <;>
        simp [h1, h2, and_comm]
    rw [hslice_eq, run_smul, PiLp.smul_apply, smul_eq_mul]
    by_cases hw : w'.1.2 = true ∧ w'.2 = 0
    · simp only [hw.1, hw.2, and_self, ↓reduceIte, amp₁]
      cases hdec : decodeDeltaIdx τ w'.1.1 with
      | none =>
        have hnot : ∀ u : Fin (weight τ), deltaEmb τ u ≠ w'.1.1 := by
          intro u hu
          have := decodeDeltaIdx_deltaEmb τ u
          rw [hu, hdec] at this
          simp at this
        rw [embedGroverState_apply_not_mem _ _ w'.1.1 true hnot, zero_mul]
      | some u =>
        have hst : stage2U w' = liftedGrover q₀ (deltaEraseEmb τ (by omega) u) := by
          funext r; simp [stage2U, hdec]
        rw [hst, run_liftedGrover (by omega)]
    · simp [hw, amp₁]
  -- Step 4: connect `run (twoStageGroverU τ h3)` at `k₁ + k₂` with `flipCtrl` applied to Step 3.
  have hrun_k1 : run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x k₁ =
      (if k₂ = 0 then flipCtrl.toLinearIsometry else LinearIsometry.id)
        (controlledPhase2 (fun w' => stage2U w' 0) ψ_swap) := by
    have hbefore : ∀ s < k₁,
        run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x s =
          run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
            (ket (q₀, false, w₀)) x s := fun s hs =>
      run_congr (fun r hr => by
        have hlt : r < groverTwoSteps (weight τ) := by dsimp [k₁] at hs; omega
        simp only [twoStageGroverU, hlt, ↓reduceIte]
        rfl) _ _
    cases hk1 : groverTwoSteps (weight τ) with
    | zero =>
      change run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (groverTwoSteps (weight τ)) = _
      rw [hk1, run, twoStageGroverU]
      simp only [hk1, lt_self_iff_false, ↓reduceIte]
      have hψ1_0 :
          ψ₁ = liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) 0) (ket (q₀, false, w₀)) := by
        change run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
          (ket (q₀, false, w₀)) x (groverTwoSteps (weight τ)) = _
        rw [hk1, run]
      split_ifs with hk20
      · simp [ψ_swap, hψ1_0]
        rfl
      · simp [ψ_swap, hψ1_0]
        rfl
    | succ m =>
      change run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (groverTwoSteps (weight τ)) = _
      rw [hk1, run, hbefore m (by dsimp [k₁]; omega), twoStageGroverU]
      simp only [hk1, lt_self_iff_false, ↓reduceIte]
      have hψ1_m : ψ₁ = liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) (m + 1))
          (phaseOracle x (run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
            (ket (q₀, false, w₀)) x m)) := by
        change run (fun t => liftUnitToPhase2 (liftedGrover q₀ (deltaEmb τ) t))
          (ket (q₀, false, w₀)) x (groverTwoSteps (weight τ)) = _
        rw [hk1, run]
      split_ifs with hk20
      · simp [ψ_swap, hψ1_m]
        rfl
      · simp [ψ_swap, hψ1_m]
        rfl
  have hrun_k1k2 : run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (k₁ + k₂) =
      flipCtrl (run (fun r => controlledPhase2 fun w'' => stage2U w'' r) ψ_swap x k₂) := by
    cases hk2 : groverOneSteps (weight τ - 1) with
    | zero =>
      change run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x
        (k₁ + groverOneSteps (weight τ - 1)) =
        flipCtrl (run (fun r => controlledPhase2 fun w'' => stage2U w'' r) ψ_swap x
          (groverOneSteps (weight τ - 1)))
      rw [hk2, Nat.add_zero, hrun_k1]
      have hk20 : k₂ = 0 := hk2
      simp only [hk20, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry, run]
    | succ m =>
      have hk2_ne : k₂ ≠ 0 := by dsimp [k₂]; omega
      have hmid : ∀ r ≤ m,
          run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (k₁ + r) =
            run (fun s => controlledPhase2 fun w'' => stage2U w'' s) ψ_swap x r := by
        intro r hr
        induction r with
        | zero =>
          simp only [Nat.add_zero, hrun_k1, hk2_ne, ↓reduceIte, LinearIsometry.id_apply, run]
        | succ r ih =>
          rw [← Nat.add_assoc, run, ih (by omega), run, twoStageGroverU]
          have hn1 : ¬(k₁ + r + 1 < groverTwoSteps (weight τ)) := by dsimp [k₁]; omega
          have hn2 : k₁ + r + 1 ≠ groverTwoSteps (weight τ) := by dsimp [k₁]; omega
          have hlt : k₁ + r + 1 < groverTwoSteps (weight τ) + groverOneSteps (weight τ - 1) := by
            dsimp [k₁]; omega
          simp only [hn1, hn2, hlt, ↓reduceIte]
          have hsub : k₁ + r + 1 - groverTwoSteps (weight τ) = r + 1 := by dsimp [k₁]; omega
          rw [hsub]
      change run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x
        (k₁ + groverOneSteps (weight τ - 1)) =
        flipCtrl (run (fun r => controlledPhase2 fun w'' => stage2U w'' r) ψ_swap x
          (groverOneSteps (weight τ - 1)))
      rw [hk2, ← Nat.add_assoc, run, hmid m le_rfl, run, twoStageGroverU]
      dsimp only [k₁]
      rw [Nat.add_assoc, hk2]
      have hn1 : ¬(groverTwoSteps (weight τ) + (m + 1) < groverTwoSteps (weight τ)) := by omega
      have hn2 : groverTwoSteps (weight τ) + (m + 1) ≠ groverTwoSteps (weight τ) := by omega
      simp only [hn1, hn2, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
        Function.comp_apply]
      rfl
  -- Step 5: park for `Q ≥ k₁ + k₂` since every entry at `k₁ + k₂` has `b₂ = false`.
  have hctrl_false : ∀ (q : Fin (2 ^ n)) (w' : Phase2Work n),
      (run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (k₁ + k₂)).ofLp (q, true, w') = 0 := by
    intro q w'
    rw [hrun_k1k2, flipCtrl_apply, Bool.not_true, hmid_run]
    split_ifs with hw
    · cases decodeDeltaIdx τ w'.1.1 with
      | none => rfl
      | some u =>
        have h0 : (embedGroverState (deltaEraseEmb τ (by omega) u)
            (run (grover (weight τ - 1)) (uniform (weight τ - 1))
              (x ∘ deltaEraseEmb τ (by omega) u) k₂)).ofLp (q, false, ()) = 0 := by
          by_cases hq : ∃ v : Fin (weight τ - 1), deltaEraseEmb τ (by omega) u v = q
          · obtain ⟨v, rfl⟩ := hq
            rw [embedGroverState_apply_image, run_grover_of_weight (by omega)]
            simp [groverControl]
          · push Not at hq
            exact embedGroverState_apply_not_mem _ _ q false hq
        dsimp only
        rw [h0, mul_zero]
    · rfl
  have hparked : run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x Q =
      run (twoStageGroverU τ h3) (ket (q₀, false, w₀)) x (k₁ + k₂) := by
    clear hmid_run hrun_k1 hrun_k1k2
    induction Q, hQ using Nat.le_induction with
    | base => rfl
    | succ Q hle ih =>
      rw [run, ih, twoStageGroverU]
      have hn1 : ¬(Q + 1 < groverTwoSteps (weight τ)) := by omega
      have hn2 : Q + 1 ≠ groverTwoSteps (weight τ) := by omega
      have hn3 : ¬(Q + 1 < groverTwoSteps (weight τ) + groverOneSteps (weight τ - 1)) := by omega
      have hn4 : Q + 1 ≠ groverTwoSteps (weight τ) + groverOneSteps (weight τ - 1) := by omega
      simp only [hn1, hn2, hn3, hn4, ↓reduceIte, LinearIsometry.id_apply]
      exact phaseOracle_eq_self hctrl_false
  rw [hparked, hrun_k1k2, flipCtrl_apply, hmid_run]
  cases b₂
  · simp only [Bool.not_false, true_and]; rfl
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, Bool.not_true]
    split_ifs with hw
    · cases decodeDeltaIdx τ w.1.1 with
      | none => rfl
      | some u =>
        have h0 : (embedGroverState (deltaEraseEmb τ (by omega) u)
            (run (grover (weight τ - 1)) (uniform (weight τ - 1))
              (x ∘ deltaEraseEmb τ (by omega) u) k₂)).ofLp (q₂, false, ()) = 0 := by
          by_cases hq : ∃ v : Fin (weight τ - 1), deltaEraseEmb τ (by omega) u v = q₂
          · obtain ⟨v, rfl⟩ := hq
            rw [embedGroverState_apply_image, run_grover_of_weight (by omega)]
            simp [groverControl]
          · push Not at hq
            exact embedGroverState_apply_not_mem _ _ q₂ false hq
        dsimp only
        rw [h0, mul_zero]
    · rfl

end Papers.arxiv_2211_10667
