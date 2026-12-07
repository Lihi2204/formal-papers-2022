module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.LineSearch

/-!
# Line-Search Counterexamples and Joint Non-Vacuity (Section 6)

Formalizes genuine-carrier counterexamples on `(ℝ, ℝ)` with `φP = halfNormSq` satisfying all
standing assumptions of Section 6 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), together with a joint
non-vacuity witness instantiating the repaired Section 6 convergence theorems:

* `lineSearch_k0_counterexample`: when `A (x 0) ≠ b`, the backtracking condition is accepted on
  trial `i = 0` at `k = 0`, yet the paper's printed one-iteration bound `(e-ls-conv-i)` at `k = 0`,
  ergodic bound `(e-ls-conv)` at `k = 1`, and monotonicity inequality at `k = 0` all fail.
* `lineSearch_fejer_drop_term_counterexample`: even under `A (x 0) = b`, `0 < δ < 1`, and at
  `k = 1 ≥ 1`, the printed monotonicity drop `(1 / (2 * β)) * ‖z (k + 1) - z k‖ ^ 2` fails
  (whereas the repaired `lineSearch_fejer` drop `(1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2` holds),
  and the same `IsLineSearchSeq` jointly satisfies all hypotheses of `lineSearch_param_lbnd`,
  `lineSearch_one_iter`, `lineSearch_ergodic_le_of_feasible`, `lineSearch_ergodic_le`,
  `lineSearch_fejer`, and `lineSearch_tendsto_residuals`.
* `lineSearchTauMin_zero_A_div_zero_and_strict_backtrack`: at `A = 0`, `(e-ls-param-lbnd)` divides
  by zero whereas `lineSearchTauMin` reduces to `min τInit (δ^2 / (2 * L))` and bounds a sequence
  that backtracks strictly below `τInit`.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter Set Topology
open TauCeti (IsDualNormPair)
open VariationalAnalysis (charIndicator halfNormSq)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section ScalarBacktrackingBuilder

private lemma real_inner_mul_ls (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by simp [mul_comm]

private lemma halfNormSq_real_effDom :
    effDom (halfNormSq : ℝ → EReal) = univ ∧
      interior (effDom (halfNormSq : ℝ → EReal)) = univ ∧
      ConvexOn ℝ (effDom (halfNormSq : ℝ → EReal))
        (fun u ↦ ((halfNormSq : ℝ → EReal) u).toReal) ∧
      (∀ u ∈ interior (effDom (halfNormSq : ℝ → EReal)),
        DifferentiableAt ℝ (fun w ↦ ((halfNormSq : ℝ → EReal) w).toReal) u) := by
  have hdom : effDom (halfNormSq : ℝ → EReal) = univ := by
    ext u; simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have htoReal : (fun w : ℝ ↦ ((halfNormSq : ℝ → EReal) w).toReal) =
      fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2 := by
    ext w; simp [VariationalAnalysis.toReal_halfNormSq, one_div, Real.norm_eq_abs, sq_abs]
  have hderiv : ∀ u : ℝ, HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) u u := fun u ↦ by
    simpa using (((hasDerivAt_id u).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  refine ⟨hdom, by rw [hdom, interior_univ], ?_,
    fun u _ ↦ by rw [htoReal]; exact (hderiv u).differentiableAt⟩
  rw [hdom, htoReal]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff_sq : (1 / 2 : ℝ) * (a * x + b * y) ^ 2 ≤
      a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * y ^ 2) ↔
      0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    have ha2 : a = 1 - b := by linarith
    rw [ha2]; constructor <;> intro h <;> nlinarith
  exact hdiff_sq.2 (by positivity)

private lemma isBregmanProx_halfNormSq_zero_iff (x₀ a x₁ : ℝ) :
    IsBregmanProx (halfNormSq : ℝ → EReal) (fun _ ↦ 0) x₀ a x₁ ↔ x₁ = x₀ - a := by
  have hdom := halfNormSq_real_effDom.1
  rw [isBregmanProx_iff, hdom, interior_univ]
  constructor
  · rintro ⟨_, hmin⟩
    have hm := hmin (x₀ - a) ⟨by rw [mem_effDom_iff]; exact EReal.zero_ne_top, mem_univ _⟩
    simp only [EReal.toReal_zero, bregmanDist_halfNormSq, real_inner_mul_ls,
      Real.norm_eq_abs, sq_abs] at hm
    have hsq : (x₁ - (x₀ - a)) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x₁ - (x₀ - a))]
    exact eq_of_sub_eq_zero (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl
    refine ⟨⟨by rw [mem_effDom_iff]; exact EReal.zero_ne_top, mem_univ _⟩, fun u _ ↦ ?_⟩
    simp only [EReal.toReal_zero, bregmanDist_halfNormSq, real_inner_mul_ls,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u - (x₀ - a))]

private lemma scalar_lineSearchStep_iff (A : ℝ →L[ℝ] ℝ) (h : ℝ → ℝ) (b θk τk σk : ℝ)
    (zPrev_k z_k x_k zBar_next x_next z_next : ℝ) :
    IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b θk τk σk
        zPrev_k z_k x_k zBar_next x_next z_next ↔
      zBar_next = z_k + θk * (z_k - zPrev_k) ∧
        x_next = x_k - τk * (A.adjoint zBar_next + gradient h x_k) ∧
        z_next = z_k + σk * (A x_next - b) := by
  have hmul : (fun u : ℝ ↦ (τk : EReal) * (0 : EReal)) = fun _ ↦ 0 := by ext; simp
  rw [isLineSearchStep_iff, hmul, isBregmanProx_halfNormSq_zero_iff]
  simp only [smul_eq_mul]

private structure ScalarLsState (h : ℝ → ℝ) (A : ℝ →L[ℝ] ℝ) (b δ : ℝ)
    (θBar : ℕ → ℝ) (k : ℕ) where
  τPrev : ℝ
  σPrev : ℝ
  zPrev : ℝ
  xCur : ℝ
  zCur : ℝ
  θ : ℝ
  τ : ℝ
  σ : ℝ
  zBarNext : ℝ
  xNext : ℝ
  zNext : ℝ
  hτ_pos : 0 < τ
  hσ_pos : 0 < σ
  hstep : IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b θ τ σ
    zPrev zCur xCur zBarNext xNext zNext
  hexit : LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ τ σ xCur xNext zBarNext zNext
  hbranch : (θ = θBar k ∧ τ = θ * τPrev ∧ σ = θ * σPrev) ∨
    ∃ m : ℕ, θ = (2 : ℝ) ^ (-((m + 1) : ℤ)) * θBar k ∧ τ = θ * τPrev ∧ σ = θ * σPrev ∧
      ∃ zB xT zT, IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b
          (2 * θ) (2 * τ) (2 * σ) zPrev zCur xCur zB xT zT ∧
        ¬ LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ (2 * τ) (2 * σ) xCur xT zB zT
  haccept0 :
    let zB0 := zCur + θBar k * (zCur - zPrev)
    let xT0 := xCur - (θBar k * τPrev) * (A.adjoint zB0 + gradient h xCur)
    let zT0 := zCur + (θBar k * σPrev) * (A xT0 - b)
    LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ (θBar k * τPrev) (θBar k * σPrev)
        xCur xT0 zB0 zT0 →
      θ = θBar k ∧ τ = θBar k * τPrev ∧ σ = θBar k * σPrev ∧
        zBarNext = zB0 ∧ xNext = xT0 ∧ zNext = zT0

private noncomputable def scalarStep (h : ℝ → ℝ) {L : ℝ}
    (hL : IsRelativelySmooth (halfNormSq : ℝ → EReal) univ h L) (A : ℝ →L[ℝ] ℝ) (b : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (θBar : ℕ → ℝ) (hθBar : ∀ j, 1 ≤ θBar j) (k : ℕ)
    (τPrev σPrev zPrev zCur xCur : ℝ) (hτP : 0 < τPrev) (hσP : 0 < σPrev) :
    ScalarLsState h A b δ θBar k := by
  classical
  have hP := isBregmanStrongConvex_halfNormSq (E := ℝ)
  have hp := TauCeti.isDualNormPair_norm (E := ℝ)
  have hex := exists_minimal_backtracking_step hp hP hL
    (dualPairOpNorm_bounded hp hp A) hδ hτP hσP (hθBar k)
    (by rw [halfNormSq_real_effDom.2.1]; trivial) zPrev zCur fun j ↦ by
      let θj := (2 : ℝ) ^ (-(j : ℤ)) * θBar k
      let zB := zCur + θj * (zCur - zPrev)
      let xT := xCur - (θj * τPrev) * (A.adjoint zB + gradient h xCur)
      let zT := zCur + (θj * σPrev) * (A xT - b)
      exact ⟨zB, xT, zT, (scalar_lineSearchStep_iff ..).2 ⟨rfl, rfl, rfl⟩⟩
  let i := Nat.find hex
  let θk := (2 : ℝ) ^ (-(i : ℤ)) * θBar k
  let τk := θk * τPrev
  let σk := θk * σPrev
  let zBarNext := zCur + θk * (zCur - zPrev)
  let xNext := xCur - τk * (A.adjoint zBarNext + gradient h xCur)
  let zNext := zCur + σk * (A xNext - b)
  have hθ_pos : 0 < θk := mul_pos (by positivity) (by linarith [hθBar k])
  have hstep : IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b θk τk σk
      zPrev zCur xCur zBarNext xNext zNext :=
    (scalar_lineSearchStep_iff ..).2 ⟨rfl, rfl, rfl⟩
  have hspec := Nat.find_spec hex
  have hexit : LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ τk σk
      xCur xNext zBarNext zNext := by
    obtain ⟨zB, xT, zT, hs, he⟩ := hspec.1
    obtain ⟨rfl, rfl, rfl⟩ := (scalar_lineSearchStep_iff ..).1 hs
    exact he
  have hbranch : (θk = θBar k ∧ τk = θk * τPrev ∧ σk = θk * σPrev) ∨
      ∃ m : ℕ, θk = (2 : ℝ) ^ (-((m + 1) : ℤ)) * θBar k ∧ τk = θk * τPrev ∧ σk = θk * σPrev ∧
        ∃ zB xT zT, IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b
            (2 * θk) (2 * τk) (2 * σk) zPrev zCur xCur zB xT zT ∧
          ¬ LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ
            (2 * τk) (2 * σk) xCur xT zB zT := by
    cases hi : i with
    | zero =>
      left
      refine ⟨?_, rfl, rfl⟩
      dsimp only [θk]
      simp [hi]
    | succ m =>
      right
      have hθm : 2 * θk = (2 : ℝ) ^ (-(m : ℤ)) * θBar k := by
        dsimp only [θk]
        rw [hi, ← mul_assoc]
        congr 1
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']
        field_simp
      have hτm : 2 * τk = ((2 : ℝ) ^ (-(m : ℤ)) * θBar k) * τPrev := by
        dsimp only [τk]; rw [← hθm]; ring
      have hσm : 2 * σk = ((2 : ℝ) ^ (-(m : ℤ)) * θBar k) * σPrev := by
        dsimp only [σk]; rw [← hθm]; ring
      let θm := (2 : ℝ) ^ (-(m : ℤ)) * θBar k
      let zB := zCur + θm * (zCur - zPrev)
      let xT := xCur - (θm * τPrev) * (A.adjoint zB + gradient h xCur)
      let zT := zCur + (θm * σPrev) * (A xT - b)
      have hst : IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b
          θm (θm * τPrev) (θm * σPrev) zPrev zCur xCur zB xT zT :=
        (scalar_lineSearchStep_iff A h b θm (θm * τPrev) (θm * σPrev)
          zPrev zCur xCur zB xT zT).2 ⟨rfl, rfl, rfl⟩
      have hlt : m < i := by omega
      have hnot := hspec.2 m hlt zB xT zT hst
      refine ⟨m, by dsimp only [θk]; rw [hi]; push_cast; rfl, rfl, rfl, zB, xT, zT, ?_, ?_⟩
      · rwa [hθm, hτm, hσm]
      · rwa [hτm, hσm]
  have haccept0 :
      let zB0 := zCur + θBar k * (zCur - zPrev)
      let xT0 := xCur - (θBar k * τPrev) * (A.adjoint zB0 + gradient h xCur)
      let zT0 := zCur + (θBar k * σPrev) * (A xT0 - b)
      LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ (θBar k * τPrev) (θBar k * σPrev)
          xCur xT0 zB0 zT0 →
        θk = θBar k ∧ τk = θBar k * τPrev ∧ σk = θBar k * σPrev ∧
          zBarNext = zB0 ∧ xNext = xT0 ∧ zNext = zT0 := by
    dsimp only
    intro h0
    set zB0 := zCur + θBar k * (zCur - zPrev)
    set xT0 := xCur - (θBar k * τPrev) * (A.adjoint zB0 + gradient h xCur)
    set zT0 := zCur + (θBar k * σPrev) * (A xT0 - b)
    have hi0 : i = 0 := by
      by_contra hne
      have hpos : 0 < i := Nat.pos_of_ne_zero hne
      have hs0_raw : IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b
          (θBar k) (θBar k * τPrev) (θBar k * σPrev) zPrev zCur xCur zB0 xT0 zT0 :=
        (scalar_lineSearchStep_iff A h b (θBar k) (θBar k * τPrev) (θBar k * σPrev)
          zPrev zCur xCur zB0 xT0 zT0).2 ⟨rfl, rfl, rfl⟩
      have hθ0_eq : (2 : ℝ) ^ (-((0 : ℕ) : ℤ)) * θBar k = θBar k := by simp
      have hs0 : IsLineSearchStep (halfNormSq : ℝ → EReal) (fun _ ↦ 0) h A b
          ((2 : ℝ) ^ (-((0 : ℕ) : ℤ)) * θBar k)
          (((2 : ℝ) ^ (-((0 : ℕ) : ℤ)) * θBar k) * τPrev)
          (((2 : ℝ) ^ (-((0 : ℕ) : ℤ)) * θBar k) * σPrev)
          zPrev zCur xCur zB0 xT0 zT0 := by
        simpa only [hθ0_eq] using hs0_raw
      exact hspec.2 0 hpos zB0 xT0 zT0 hs0 (by simpa only [hθ0_eq] using h0)
    have hθ0 : θk = θBar k := by dsimp only [θk]; simp [hi0]
    refine ⟨hθ0, by dsimp [τk]; rw [hθ0], by dsimp [σk]; rw [hθ0], ?_, ?_, ?_⟩
    · dsimp [zBarNext, zB0]; rw [hθ0]
    · dsimp [xNext, xT0, τk, zBarNext, zB0]; rw [hθ0]
    · dsimp [zNext, zT0, σk, xNext, xT0, τk, zBarNext, zB0]; rw [hθ0]
  exact ⟨τPrev, σPrev, zPrev, xCur, zCur, θk, τk, σk, zBarNext, xNext, zNext,
    mul_pos hθ_pos hτP, mul_pos hθ_pos hσP, hstep, hexit, hbranch, haccept0⟩

private noncomputable def scalarSeq (h : ℝ → ℝ) {L : ℝ}
    (hL : IsRelativelySmooth (halfNormSq : ℝ → EReal) univ h L) (A : ℝ →L[ℝ] ℝ) (b δ : ℝ)
    (hδ : 0 < δ) (τInit σInit : ℝ) (hτInit : 0 < τInit) (hσInit : 0 < σInit)
    (x₀ z₀ : ℝ) (θBar : ℕ → ℝ) (hθBar : ∀ k, 1 ≤ θBar k) :
    (k : ℕ) → ScalarLsState h A b δ θBar k
  | 0 => scalarStep h hL A b hδ θBar hθBar 0 τInit σInit z₀ z₀ x₀ hτInit hσInit
  | k + 1 =>
    let prev := scalarSeq h hL A b δ hδ τInit σInit hτInit hσInit x₀ z₀ θBar hθBar k
    scalarStep h hL A b hδ θBar hθBar (k + 1)
      prev.τ prev.σ prev.zCur prev.zNext prev.xNext prev.hτ_pos prev.hσ_pos

private noncomputable def buildScalarLineSearch (h : ℝ → ℝ) {L : ℝ}
    (hL : IsRelativelySmooth (halfNormSq : ℝ → EReal) univ h L) (A : ℝ →L[ℝ] ℝ)
    (b δ τInit σInit : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1) (hτInit : 0 < τInit) (hσInit : 0 < σInit)
    (x₀ z₀ : ℝ) (θBar : ℕ → ℝ) (hθBar : ∀ k, 1 ≤ θBar k) :
    Σ' (θ τ σ x zBar z : ℕ → ℝ),
      x 0 = x₀ ∧ z 0 = z₀ ∧
      IsLineSearchSeq (halfNormSq : ℝ → EReal) (fun _ ↦ 0) univ h A b δ τInit σInit
        θBar θ τ σ x zBar z ∧
      ∀ k : ℕ,
        let τPrev := histPrev τInit τ k
        let σPrev := histPrev σInit σ k
        let zPrev := histPrev z₀ z k
        let zB0 := z k + θBar k * (z k - zPrev)
        let xT0 := x k - (θBar k * τPrev) * (A.adjoint zB0 + gradient h (x k))
        let zT0 := z k + (θBar k * σPrev) * (A xT0 - b)
        LineSearchExitCond (halfNormSq : ℝ → EReal) h A δ (θBar k * τPrev) (θBar k * σPrev)
          (x k) xT0 zB0 zT0 →
          θ k = θBar k ∧ τ k = θBar k * τPrev ∧ σ k = θBar k * σPrev ∧
            zBar (k + 1) = zB0 ∧ x (k + 1) = xT0 ∧ z (k + 1) = zT0 := by
  let seq := scalarSeq h hL A b δ hδ τInit σInit hτInit hσInit x₀ z₀ θBar hθBar
  let θ : ℕ → ℝ := fun k ↦ (seq k).θ
  let τ : ℕ → ℝ := fun k ↦ (seq k).τ
  let σ : ℕ → ℝ := fun k ↦ (seq k).σ
  let x : ℕ → ℝ := fun k ↦ match k with | 0 => x₀ | m + 1 => (seq m).xNext
  let zBar : ℕ → ℝ := fun k ↦ match k with | 0 => z₀ | m + 1 => (seq m).zBarNext
  let z : ℕ → ℝ := fun k ↦ match k with | 0 => z₀ | m + 1 => (seq m).zNext
  have hcur_eq (k : ℕ) : (seq k).xCur = x k ∧ (seq k).zCur = z k ∧
      (seq k).τPrev = histPrev τInit τ k ∧ (seq k).σPrev = histPrev σInit σ k ∧
      (seq k).zPrev = histPrev z₀ z k := by
    cases k with
    | zero =>
      rw [histPrev_zero, histPrev_zero, histPrev_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ m =>
      have hmz : (seq m).zCur = z m := by
        cases m with
        | zero => rfl
        | succ p => rfl
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · rw [histPrev_succ]; rfl
      · rw [histPrev_succ]; rfl
      · rw [histPrev_succ]; exact hmz
  refine ⟨θ, τ, σ, x, zBar, z, rfl, rfl, ?_, ?_⟩
  · rw [isLineSearchSeq_def]
    refine ⟨hδ, hδ_le, hτInit, hσInit, ⟨by rw [halfNormSq_real_effDom.2.1]; trivial, mem_univ _⟩,
      fun k ↦ ?_⟩
    obtain ⟨hx_eq, hz_eq, hτP_eq, hσP_eq, hzP_eq⟩ := hcur_eq k
    refine ⟨hθBar k, ?_, ?_, ?_⟩
    · have hs := (seq k).hstep
      rwa [hx_eq, hz_eq, hzP_eq] at hs
    · have he := (seq k).hexit
      rwa [hx_eq] at he
    · have hb := (seq k).hbranch
      rwa [hτP_eq, hσP_eq, hzP_eq, hz_eq, hx_eq] at hb
  · intro k; dsimp only; intro h0
    obtain ⟨hx_eq, hz_eq, hτP_eq, hσP_eq, hzP_eq⟩ := hcur_eq k
    have ha := (seq k).haccept0
    dsimp only at ha
    rw [hx_eq, hz_eq, hzP_eq, hτP_eq, hσP_eq] at ha
    exact ha h0

end ScalarBacktrackingBuilder

section ErrataAndWitnesses

private lemma grad_const_zero_ls (u : ℝ) : gradient (fun _ : ℝ ↦ (0 : ℝ)) u = 0 :=
  (hasDerivAt_const u (0 : ℝ)).hasGradientAt.gradient

private lemma relSmooth_zero_ls :
    IsRelativelySmooth (halfNormSq : ℝ → EReal) univ (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  rw [isRelativelySmooth_iff]
  refine ⟨subset_univ _, fun u _ v _ ↦ ?_⟩
  simp [grad_const_zero_ls]

private lemma isOptimalPair_zero_singleton_ls {h : ℝ → ℝ}
    (hh_0 : gradient h 0 = 0) :
    IsOptimalPair (fun _ : ℝ ↦ (0 : EReal)) (charIndicator ({(0 : ℝ)} : Set ℝ)) univ h
      (ContinuousLinearMap.id ℝ ℝ) 0 0 := by
  rw [isOptimalPair_iff, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hh_0]
  refine ⟨mem_univ _, ?_, ?_⟩
  · rw [show -((0 : ℝ) + 0) = 0 by norm_num, TauCeti.mem_subdifferential_iff]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩
  · rw [TauCeti.mem_subdifferential_iff]
    simp only [fenchelConjugate_charIndicator_singleton, innerₗ_apply_apply, real_inner_mul_ls]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ by simp⟩

/-- **Section 6 `k = 0` counterexample**: when `A (x 0) ≠ b` (`x 0 = 1`, `b = 0`, `A = id`),
under `φP = halfNormSq`, `f = 0`, `h = 0` (`L = 0`), `δ = 1/2`, `τInit = 1`, `σInit = 100`,
and `θBar = 1`, trial `i = 0` passes at `k = 0`, yet the paper's printed one-iteration bound
`(e-ls-conv-i)` at `k = 0`, ergodic bound `(e-ls-conv)` at `k = 1`, and monotonicity
inequality at `k = 0` all fail. -/
theorem lineSearch_k0_counterexample :
    ∃ (θ τ σ x zBar z : ℕ → ℝ),
      let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
      let f₀ : ℝ → EReal := fun _ ↦ 0
      let h₀ : ℝ → ℝ := fun _ ↦ 0
      let b : ℝ := 0
      IsLineSearchSeq (halfNormSq : ℝ → EReal) f₀ univ h₀ A b (1 / 2) 1 100
          (fun _ ↦ 1) θ τ σ x zBar z ∧
        IsOptimalPair f₀ (charIndicator ({b} : Set ℝ)) univ h₀ A 0 0 ∧
        (θ 0 = 1 ∧ τ 0 = 1 ∧ σ 0 = 100 ∧ x 0 = 1 ∧ z 0 = 0 ∧
          zBar 1 = 0 ∧ x 1 = 1 ∧ z 1 = 100) ∧
        ¬ (eqLagrangian f₀ h₀ A b (x 1) 0 - eqLagrangian f₀ h₀ A b 0 (zBar 1) ≤
            (τ 0)⁻¹ * (bregmanDist halfNormSq 0 (x 0) - bregmanDist halfNormSq 0 (x 1) -
                (1 - (1 / 2 : ℝ) ^ 2) * bregmanDist halfNormSq (x 1) (x 0)) +
              (1 / (2 * σ 0)) * (‖(0 : ℝ) - z 0‖ ^ 2 - ‖(0 : ℝ) - z 1‖ ^ 2 -
                ‖zBar 1 - z 0‖ ^ 2)) ∧
        ¬ (eqLagrangian f₀ h₀ A b (weightedErgodicAvg τ x 1 1) 1 -
              eqLagrangian f₀ h₀ A b 0 (weightedErgodicAvg τ zBar 1 1) ≤
            (∑ i ∈ Finset.Icc 1 1, τ (i - 1))⁻¹ *
              (bregmanDist halfNormSq 0 (x 0) + (1 / (2 * (100 / 1 : ℝ))) * ‖(1 : ℝ) - z 0‖ ^ 2)) ∧
        ¬ (bregmanDist halfNormSq 0 (x 1) + (1 / (2 * (100 / 1 : ℝ))) * ‖(0 : ℝ) - z 1‖ ^ 2 ≤
            bregmanDist halfNormSq 0 (x 0) + (1 / (2 * (100 / 1 : ℝ))) * ‖(0 : ℝ) - z 0‖ ^ 2 -
              ((1 - (1 / 2 : ℝ) ^ 2) * bregmanDist halfNormSq (x 1) (x 0) +
                (1 / (2 * (100 / 1 : ℝ))) * ‖z 1 - z 0‖ ^ 2)) := by
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let h₀ : ℝ → ℝ := fun _ ↦ 0
  obtain ⟨θ, τ, σ, x, zBar, z, hx0, hz0, hseq, hacc⟩ :=
    buildScalarLineSearch h₀ relSmooth_zero_ls A 0 (1 / 2) 1 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 (fun _ ↦ 1) (fun _ ↦ le_rfl)
  have hex0 : LineSearchExitCond (halfNormSq : ℝ → EReal) h₀ A (1 / 2)
      ((1 : ℝ) * histPrev 1 τ 0) ((1 : ℝ) * histPrev 100 σ 0) (x 0)
      (x 0 - ((1 : ℝ) * histPrev 1 τ 0) *
        (A.adjoint (z 0 + (1 : ℝ) * (z 0 - histPrev 0 z 0)) + gradient h₀ (x 0)))
      (z 0 + (1 : ℝ) * (z 0 - histPrev 0 z 0))
      (z 0 + ((1 : ℝ) * histPrev 100 σ 0) *
        (A (x 0 - ((1 : ℝ) * histPrev 1 τ 0) *
          (A.adjoint (z 0 + (1 : ℝ) * (z 0 - histPrev 0 z 0)) + gradient h₀ (x 0))) - 0)) := by
    rw [lineSearchExitCond_iff, hx0, hz0, histPrev_zero, histPrev_zero, histPrev_zero]
    simp only [h₀, grad_const_zero_ls, A, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, sub_self, mul_zero, add_zero, sub_zero, mul_one, one_mul,
      bregmanDist_halfNormSq, real_inner_mul_ls, Real.norm_eq_abs, sq_abs]
    norm_num
  obtain ⟨hθ0, hτ0, hσ0, hzBar1, hx1, hz1⟩ := hacc 0 hex0
  simp only [hx0, hz0, histPrev_zero, h₀, grad_const_zero_ls, A, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, sub_self, mul_zero, add_zero, sub_zero, mul_one,
    one_mul] at hτ0 hσ0 hzBar1 hx1 hz1
  norm_num at hz1
  have hopt : IsOptimalPair f₀ (charIndicator ({(0 : ℝ)} : Set ℝ)) univ h₀ A 0 0 :=
    isOptimalPair_zero_singleton_ls (grad_const_zero_ls 0)
  refine ⟨θ, τ, σ, x, zBar, z, hseq, hopt,
    ⟨hθ0, hτ0, hσ0, hx0, hz0, hzBar1, hx1, hz1⟩, ?_, ?_, ?_⟩
  · simp only [eqLagrangian_apply, EReal.toReal_zero, ContinuousLinearMap.id_apply,
      sub_zero, real_inner_mul_ls, bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs,
      hx0, hz0, hτ0, hσ0, hzBar1, hx1, hz1]
    norm_num
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, weightedErgodicAvg_apply,
      smul_eq_mul, eqLagrangian_apply, EReal.toReal_zero, ContinuousLinearMap.id_apply,
      sub_zero, real_inner_mul_ls, bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs,
      hx0, hz0, hτ0, hzBar1, hx1]
    norm_num
  · simp only [bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs, hx0, hz0, hx1, hz1]
    norm_num

private lemma grad_neg_id_ls (u : ℝ) : gradient (fun x : ℝ ↦ -x) u = -1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
  exact hd.hasGradientAt.gradient

private lemma relSmooth_neg_id_ls :
    IsRelativelySmooth (halfNormSq : ℝ → EReal) univ (fun x : ℝ ↦ -x) (1 / 4) := by
  rw [isRelativelySmooth_iff]
  refine ⟨subset_univ _, fun u _ v _ ↦ ?_⟩
  rw [grad_neg_id_ls, real_inner_mul_ls, bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (u - v)]

private lemma isOptimalPair_neg_id_ls :
    IsOptimalPair (fun _ : ℝ ↦ (0 : EReal)) (charIndicator ({(0 : ℝ)} : Set ℝ)) univ
      (fun x : ℝ ↦ -x) (ContinuousLinearMap.id ℝ ℝ) 0 1 := by
  rw [isOptimalPair_iff, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    grad_neg_id_ls]
  refine ⟨mem_univ _, ?_, ?_⟩
  · rw [show -((1 : ℝ) + -1) = 0 by norm_num, TauCeti.mem_subdifferential_iff]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩
  · rw [TauCeti.mem_subdifferential_iff]
    simp only [fenchelConjugate_charIndicator_singleton, innerₗ_apply_apply, real_inner_mul_ls]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ by simp⟩

/-- **Joint non-vacuity and Fejér drop-term counterexample** under `A (x 0) = b`, `0 < δ < 1`,
and `k = 1 ≥ 1`: for `φP = halfNormSq`, `f = 0`, `h(x) = -x` (`L = 1/4`), `A = id`, `b = 0`,
`(xStar, zStar) = (0, 1)`, `x 0 = 0`, `z 0 = 0`, `τInit = 1/4`, `σInit = 1/3` (`β = 4/3`),
`δ = 31/32`, and `θBar k = if k = 1 then 3 else 1`, the same `IsLineSearchSeq` jointly satisfies all
hypotheses and conclusions of `lineSearch_param_lbnd`, `lineSearch_one_iter`,
`lineSearch_ergodic_le_of_feasible`, `lineSearch_ergodic_le`, `lineSearch_fejer`, and
`lineSearch_tendsto_residuals`, while refuting the paper's printed drop term
`(1 / (2 * β)) * ‖z (k + 1) - z k‖ ^ 2` at `k = 1`. -/
theorem lineSearch_fejer_drop_term_counterexample :
    ∃ (θ τ σ x zBar z : ℕ → ℝ),
      let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
      let f₀ : ℝ → EReal := fun _ ↦ 0
      let h₁ : ℝ → ℝ := fun x ↦ -x
      let θBar : ℕ → ℝ := fun k ↦ if k = 1 then 3 else 1
      let τMin := lineSearchTauMin (1 / 4) ((1 / 3) / (1 / 4))
        (dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) A) (1 / 4) (31 / 32)
      IsLineSearchSeq (halfNormSq : ℝ → EReal) f₀ univ h₁ A 0 (31 / 32) (1 / 4) (1 / 3)
          θBar θ τ σ x zBar z ∧
        A (x 0) = 0 ∧
        IsOptimalPair f₀ (charIndicator ({(0 : ℝ)} : Set ℝ)) univ h₁ A 0 1 ∧
        (∀ k : ℕ, 0 < τ k ∧ 0 < σ k ∧ σ k = ((1 / 3) / (1 / 4)) * τ k ∧
          τMin ≤ τ k ∧ ((1 / 3) / (1 / 4)) * τMin ≤ σ k) ∧
        (∀ k : ℕ, eqLagrangian f₀ h₁ A 0 (x (k + 1)) 1 -
            eqLagrangian f₀ h₁ A 0 0 (zBar (k + 1)) ≤
          (τ k)⁻¹ * (bregmanDist halfNormSq 0 (x k) - bregmanDist halfNormSq 0 (x (k + 1)) -
              (1 - (31 / 32 : ℝ) ^ 2) * bregmanDist halfNormSq (x (k + 1)) (x k)) +
            (1 / (2 * σ k)) * (‖(1 : ℝ) - z k‖ ^ 2 - ‖(1 : ℝ) - z (k + 1)‖ ^ 2 -
              ‖zBar (k + 1) - z k‖ ^ 2)) ∧
        (∀ k : ℕ, 1 ≤ k →
          eqLagrangian f₀ h₁ A 0 (weightedErgodicAvg τ x 1 k) 1 -
            eqLagrangian f₀ h₁ A 0 0 (weightedErgodicAvg τ zBar 1 k) ≤
          ((k : ℝ) * τMin)⁻¹ *
            (bregmanDist halfNormSq 0 (x 0) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 0‖ ^ 2)) ∧
        (∀ k : ℕ, 2 ≤ k →
          eqLagrangian f₀ h₁ A 0 (weightedErgodicAvg τ x 2 k) 1 -
            eqLagrangian f₀ h₁ A 0 0 (weightedErgodicAvg τ zBar 2 k) ≤
          (((k - 1 : ℕ) : ℝ) * τMin)⁻¹ *
            (bregmanDist halfNormSq 0 (x 1) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 1‖ ^ 2)) ∧
        (∀ k : ℕ,
          bregmanDist halfNormSq 0 (x (k + 1)) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z (k + 1)‖ ^ 2 ≤
            bregmanDist halfNormSq 0 (x k) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z k‖ ^ 2 -
              ((1 - (31 / 32 : ℝ) ^ 2) * bregmanDist halfNormSq (x (k + 1)) (x k) +
                (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖zBar (k + 1) - z k‖ ^ 2)) ∧
        (Tendsto (fun k ↦ zBar (k + 1) - z k) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ bregmanDist halfNormSq (x (k + 1)) (x k)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) ∧
        (x 1 = 1 / 4 ∧ z 1 = 1 / 12 ∧ zBar 2 = 1 / 3 ∧ x 2 = 3 / 4 ∧ z 2 = 5 / 6) ∧
        ¬ (bregmanDist halfNormSq 0 (x 2) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 2‖ ^ 2 ≤
            bregmanDist halfNormSq 0 (x 1) +
              (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 1‖ ^ 2 -
              ((1 - (31 / 32 : ℝ) ^ 2) * bregmanDist halfNormSq (x 2) (x 1) +
                (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖z 2 - z 1‖ ^ 2)) := by
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let h₁ : ℝ → ℝ := fun x ↦ -x
  let θBar : ℕ → ℝ := fun k ↦ if k = 1 then 3 else 1
  have hθBar : ∀ k : ℕ, 1 ≤ θBar k := fun k ↦ by dsimp only [θBar]; split_ifs <;> norm_num
  obtain ⟨θ, τ, σ, x, zBar, z, hx0, hz0, hseq, hacc⟩ :=
    buildScalarLineSearch h₁ relSmooth_neg_id_ls A 0 (31 / 32) (1 / 4) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 0 θBar hθBar
  have hP := isBregmanStrongConvex_halfNormSq (E := ℝ)
  have hp := TauCeti.isDualNormPair_norm (E := ℝ)
  have hbdd := dualPairOpNorm_bounded hp hp A
  have hnormA : dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) A = 1 := by
    rw [dualPairOpNorm_eq_norm, ContinuousLinearMap.norm_id]
  have hdomφ : effDom (halfNormSq : ℝ → EReal) = univ := halfNormSq_real_effDom.1
  have hintφ : interior (effDom (halfNormSq : ℝ → EReal)) = univ := halfNormSq_real_effDom.2.1
  have hex0 : LineSearchExitCond (halfNormSq : ℝ → EReal) h₁ A (31 / 32)
      (θBar 0 * histPrev (1 / 4) τ 0) (θBar 0 * histPrev (1 / 3) σ 0) (x 0)
      (x 0 - (θBar 0 * histPrev (1 / 4) τ 0) *
        (A.adjoint (z 0 + θBar 0 * (z 0 - histPrev 0 z 0)) + gradient h₁ (x 0)))
      (z 0 + θBar 0 * (z 0 - histPrev 0 z 0))
      (z 0 + (θBar 0 * histPrev (1 / 3) σ 0) *
        (A (x 0 - (θBar 0 * histPrev (1 / 4) τ 0) *
          (A.adjoint (z 0 + θBar 0 * (z 0 - histPrev 0 z 0)) + gradient h₁ (x 0))) - 0)) := by
    refine lineSearchExitCond_of_step_le hp hP relSmooth_neg_id_ls hbdd ?_ ?_ ?_
      (hintφ ▸ mem_univ _) (hdomφ ▸ mem_univ _) _ _
    · rw [histPrev_zero]; norm_num [θBar]
    · rw [histPrev_zero]; norm_num [θBar]
    · rw [histPrev_zero, histPrev_zero, hnormA]; norm_num [θBar]
  obtain ⟨_, hτ0, hσ0, hzBar1, hx1, hz1⟩ := hacc 0 hex0
  simp only [hx0, hz0, histPrev_zero, θBar, zero_ne_one, ↓reduceIte, sub_self, mul_zero,
    add_zero, A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, h₁, grad_neg_id_ls,
    one_mul] at hτ0 hσ0 hzBar1 hx1 hz1
  norm_num at hτ0 hσ0 hx1 hz1
  have hex1 : LineSearchExitCond (halfNormSq : ℝ → EReal) h₁ A (31 / 32)
      (θBar 1 * histPrev (1 / 4) τ 1) (θBar 1 * histPrev (1 / 3) σ 1) (x 1)
      (x 1 - (θBar 1 * histPrev (1 / 4) τ 1) *
        (A.adjoint (z 1 + θBar 1 * (z 1 - histPrev 0 z 1)) + gradient h₁ (x 1)))
      (z 1 + θBar 1 * (z 1 - histPrev 0 z 1))
      (z 1 + (θBar 1 * histPrev (1 / 3) σ 1) *
        (A (x 1 - (θBar 1 * histPrev (1 / 4) τ 1) *
          (A.adjoint (z 1 + θBar 1 * (z 1 - histPrev 0 z 1)) + gradient h₁ (x 1))) - 0)) := by
    refine lineSearchExitCond_of_step_le hp hP relSmooth_neg_id_ls hbdd ?_ ?_ ?_
      (hintφ ▸ mem_univ _) (hdomφ ▸ mem_univ _) _ _
    · rw [histPrev_succ, hτ0]; norm_num [θBar]
    · rw [histPrev_succ, hσ0]; norm_num [θBar]
    · rw [histPrev_succ, histPrev_succ, hτ0, hσ0, hnormA]; norm_num [θBar]
  obtain ⟨_, _, _, hzBar2, hx2, hz2⟩ := hacc 1 hex1
  simp only [histPrev_succ, hτ0, hσ0, hz0, hx1, hz1, θBar, ↓reduceIte, A,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, h₁,
    grad_neg_id_ls] at hzBar2 hx2 hz2
  norm_num at hzBar2 hx2 hz2
  have hAx0 : A (x 0) = 0 := by simp [A, hx0]
  have hopt : IsOptimalPair f₀ (charIndicator ({(0 : ℝ)} : Set ℝ)) univ h₁ A 0 1 :=
    isOptimalPair_neg_id_ls
  have hφ_conv : ConvexOn ℝ (effDom (halfNormSq : ℝ → EReal))
      (fun u ↦ ((halfNormSq : ℝ → EReal) u).toReal) := halfNormSq_real_effDom.2.2.1
  have hφ_diff : ∀ u ∈ interior (effDom (halfNormSq : ℝ → EReal)),
      DifferentiableAt ℝ (fun w ↦ ((halfNormSq : ℝ → EReal) w).toReal) u :=
    halfNormSq_real_effDom.2.2.2
  have hf_bot : ∀ u : ℝ, f₀ u ≠ ⊥ := fun _ ↦ EReal.zero_ne_bot
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f₀ p.1 ≤ (p.2 : EReal)} := by
    have heq : {p : ℝ × ℝ | f₀ p.1 ≤ (p.2 : EReal)} = {p : ℝ × ℝ | 0 ≤ p.2} := by
      ext p; simp [f₀]
    rw [heq]
    exact fun ⟨_, r⟩ hr ⟨_, s⟩ hs a b ha hb _ ↦ by
      change 0 ≤ a * r + b * s; exact add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs)
  have hh_conv : ConvexOn ℝ univ h₁ := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [h₁, smul_eq_mul]; nlinarith
  have hh_diff : ∀ u ∈ (univ : Set ℝ), DifferentiableAt ℝ h₁ u :=
    fun u _ ↦ (hasDerivAt_id u).neg.differentiableAt
  have hxS_eff : (0 : ℝ) ∈ effDom f₀ ∩ effDom (halfNormSq : ℝ → EReal) :=
    ⟨by rw [mem_effDom_iff]; exact EReal.zero_ne_top, hdomφ ▸ mem_univ _⟩
  have hpar := lineSearch_param_lbnd hp hP (by norm_num) relSmooth_neg_id_ls hbdd hseq
  have h1iter : ∀ k : ℕ, eqLagrangian f₀ h₁ A 0 (x (k + 1)) 1 -
        eqLagrangian f₀ h₁ A 0 0 (zBar (k + 1)) ≤
      (τ k)⁻¹ * (bregmanDist halfNormSq 0 (x k) - bregmanDist halfNormSq 0 (x (k + 1)) -
          (1 - (31 / 32 : ℝ) ^ 2) * bregmanDist halfNormSq (x (k + 1)) (x k)) +
        (1 / (2 * σ k)) * (‖(1 : ℝ) - z k‖ ^ 2 - ‖(1 : ℝ) - z (k + 1)‖ ^ 2 -
          ‖zBar (k + 1) - z k‖ ^ 2) := fun k ↦
    lineSearch_one_iter hp hP (by norm_num) relSmooth_neg_id_ls hbdd hφ_conv hφ_diff
      hf_bot hf_conv hh_conv hh_diff hseq (.inr hAx0) hxS_eff 1
  have herg1 : ∀ k : ℕ, 1 ≤ k →
      eqLagrangian f₀ h₁ A 0 (weightedErgodicAvg τ x 1 k) 1 -
        eqLagrangian f₀ h₁ A 0 0 (weightedErgodicAvg τ zBar 1 k) ≤
      ((k : ℝ) * lineSearchTauMin (1 / 4) ((1 / 3) / (1 / 4))
          (dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) A) (1 / 4) (31 / 32))⁻¹ *
        (bregmanDist halfNormSq 0 (x 0) +
          (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 0‖ ^ 2) := fun k hk ↦ by
    have he := lineSearch_ergodic_le_of_feasible hp hP (by norm_num) relSmooth_neg_id_ls hbdd
      hφ_conv hφ_diff hf_bot hf_conv hh_conv hh_diff hseq hAx0 hk hxS_eff 1
    exact he.1.trans he.2
  have herg2 : ∀ k : ℕ, 2 ≤ k →
      eqLagrangian f₀ h₁ A 0 (weightedErgodicAvg τ x 2 k) 1 -
        eqLagrangian f₀ h₁ A 0 0 (weightedErgodicAvg τ zBar 2 k) ≤
      (((k - 1 : ℕ) : ℝ) * lineSearchTauMin (1 / 4) ((1 / 3) / (1 / 4))
          (dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) A) (1 / 4) (31 / 32))⁻¹ *
        (bregmanDist halfNormSq 0 (x 1) +
          (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z 1‖ ^ 2) := fun k hk ↦ by
    have he := lineSearch_ergodic_le hp hP (by norm_num) relSmooth_neg_id_ls hbdd
      hφ_conv hφ_diff hf_bot hf_conv hh_conv hh_diff hseq hk hxS_eff 1
    exact he.1.trans he.2
  have hfej : ∀ k : ℕ,
      bregmanDist halfNormSq 0 (x (k + 1)) +
          (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z (k + 1)‖ ^ 2 ≤
        bregmanDist halfNormSq 0 (x k) +
          (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖(1 : ℝ) - z k‖ ^ 2 -
          ((1 - (31 / 32 : ℝ) ^ 2) * bregmanDist halfNormSq (x (k + 1)) (x k) +
            (1 / (2 * ((1 / 3) / (1 / 4) : ℝ))) * ‖zBar (k + 1) - z k‖ ^ 2) := fun k ↦
    lineSearch_fejer hp hP (by norm_num) relSmooth_neg_id_ls hbdd hφ_conv hφ_diff hf_bot hf_conv
      hh_conv hh_diff hseq hopt (hdomφ ▸ mem_univ _) (.inr hAx0)
  have hres := lineSearch_tendsto_residuals hp hP (by norm_num) relSmooth_neg_id_ls hbdd
    hφ_conv hφ_diff hf_bot hf_conv hh_conv hh_diff hseq hopt (hdomφ ▸ mem_univ _)
  have htend : Tendsto (fun k ↦ zBar (k + 1) - z k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bregmanDist halfNormSq (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    ⟨hres.1, hres.2.1 (by norm_num), hres.2.2 (by norm_num) ⟨1, zero_lt_one, fun u ↦ by simp⟩⟩
  refine ⟨θ, τ, σ, x, zBar, z, hseq, hAx0, hopt, hpar, h1iter, herg1, herg2, hfej, htend,
    ⟨hx1, hz1, hzBar2, hx2, hz2⟩, ?_⟩
  simp only [bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs, hx1, hz1, hx2, hz2]
  norm_num

private lemma grad_sq_ls (u : ℝ) : gradient (fun x : ℝ ↦ x ^ 2) u = 2 * u := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by simp)
  exact hd.hasGradientAt.gradient

private lemma relSmooth_sq_ls :
    IsRelativelySmooth (halfNormSq : ℝ → EReal) univ (fun x : ℝ ↦ x ^ 2) 2 := by
  rw [isRelativelySmooth_iff]
  refine ⟨subset_univ _, fun u _ v _ ↦ ?_⟩
  rw [grad_sq_ls, real_inner_mul_ls, bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (u - v)]

/-- **Zero-operator boundary and strict-backtracking witness**: when `A = 0 : ℝ →L[ℝ] ℝ`,
`dualPairOpNorm norm norm A = 0` (so the raw formula `(e-ls-param-lbnd)` divides by zero),
whereas `lineSearchTauMin 1 1 0 2 (1 / 2) = 1 / 16 > 0`; on `h(x) = x^2` (`L = 2`), `x 0 = 1`,
`τInit = 1`, `δ = 1 / 2`, and `θBar = 1`, backtracking strictly reduces `τ 0 < 1` while
satisfying `1 / 16 ≤ τ 0`. -/
theorem lineSearchTauMin_zero_A_div_zero_and_strict_backtrack :
    dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) (0 : ℝ →L[ℝ] ℝ) = 0 ∧
      lineSearchTauMin 1 1 0 2 (1 / 2) = 1 / 16 ∧
      (0 : ℝ) < lineSearchTauMin 1 1 0 2 (1 / 2) ∧
      ∃ (θ τ σ x zBar z : ℕ → ℝ),
        IsLineSearchSeq (halfNormSq : ℝ → EReal) (fun _ ↦ 0) univ (fun u ↦ u ^ 2)
            (0 : ℝ →L[ℝ] ℝ) 0 (1 / 2) 1 1 (fun _ ↦ 1) θ τ σ x zBar z ∧
          τ 0 < 1 ∧ 1 / 16 ≤ τ 0 := by
  have hnorm0 : dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) (0 : ℝ →L[ℝ] ℝ) = 0 := by
    rw [dualPairOpNorm_eq_norm, norm_zero]
  have hmin : lineSearchTauMin 1 1 0 2 (1 / 2) = 1 / 16 := by
    rw [lineSearchTauMin_def]
    simp only [↓reduceIte, show (0 : ℝ) < 2 by norm_num]
    norm_num
  have hmin_pos : (0 : ℝ) < lineSearchTauMin 1 1 0 2 (1 / 2) := by rw [hmin]; norm_num
  obtain ⟨θ, τ, σ, x, zBar, z, hx0, hz0, hseq, _⟩ :=
    buildScalarLineSearch (fun u : ℝ ↦ u ^ 2) relSmooth_sq_ls (0 : ℝ →L[ℝ] ℝ) 0 (1 / 2) 1 1
      (by norm_num) (by norm_num) one_pos one_pos 1 0 (fun _ ↦ 1) (fun _ ↦ le_rfl)
  have hτ0_lt : τ 0 < 1 := by
    obtain ⟨_, _, _, _, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
    obtain ⟨_, hstep0, hexit0, hbr0⟩ := hstep_all 0
    rcases hbr0 with ⟨hθ0, hτ0, hσ0⟩ | ⟨m, hθ0, hτ0, _, _⟩
    · rw [histPrev_zero] at hτ0 hσ0
      have hθ1 : θ 0 = 1 := hθ0
      have hτ1 : τ 0 = 1 := by rw [hτ0, hθ1, one_mul]
      have hσ1 : σ 0 = 1 := by rw [hσ0, hθ1, one_mul]
      obtain ⟨hzB, hx1, hz1⟩ := (scalar_lineSearchStep_iff ..).1 hstep0
      simp only [hx0, hz0, histPrev_zero, hθ1, hτ1, hσ1, sub_self, mul_zero, add_zero,
        map_zero ContinuousLinearMap.adjoint, zero_apply, zero_add, grad_sq_ls,
        mul_one] at hzB hx1 hz1
      rw [lineSearchExitCond_iff, hx0, hzB, hx1, hz1, hτ1, hσ1] at hexit0
      simp only [zero_apply, real_inner_mul_ls, grad_sq_ls, bregmanDist_halfNormSq,
        Real.norm_eq_abs, sq_abs] at hexit0
      norm_num at hexit0
    · rw [histPrev_zero, hθ0, mul_one, mul_one] at hτ0
      have hpow : (2 : ℝ) ^ (-((m : ℤ) + 1)) < 1 := by
        rw [← Nat.cast_add_one, zpow_neg, zpow_natCast]
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (m + 1) :=
          one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
        exact inv_lt_one_of_one_lt₀ hgt1
      linarith
  have hlbnd : 1 / 16 ≤ τ 0 := by
    have hp := TauCeti.isDualNormPair_norm (E := ℝ)
    have hpar := lineSearch_param_lbnd hp (isBregmanStrongConvex_halfNormSq (E := ℝ))
      (by norm_num) relSmooth_sq_ls (dualPairOpNorm_bounded hp hp (0 : ℝ →L[ℝ] ℝ)) hseq 0
    have hle := hpar.2.2.2.1
    simp only [div_one, hnorm0, hmin] at hle
    exact hle
  exact ⟨hnorm0, hmin, hmin_pos, θ, τ, σ, x, zBar, z, hseq, hτ0_lt, hlbnd⟩

end ErrataAndWitnesses

end Papers.arxiv_2203_00252

end

end
