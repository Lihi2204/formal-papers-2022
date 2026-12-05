module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.Covering
public import Papers.arxiv_2210_01443.InteractionDefs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Empirical Lp Covering Numbers and Pointwise Separability for Interaction DNNs

Uniform finite-dimensional subspace approximation, empirical `L_p` covering number bounds,
normalized `p = 1` empirical covering bounds, and countable pointwise-dense
subclasses for bounded-weight interaction deep neural networks under standard Lean axioms for
Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `interactionDNNClass`, `interactionDNNClass_def`, `mem_interactionDNNClass_iff`: bounded-weight
  interaction DNN function class without bias constraints.
* `exists_subspace_interactionDNN_uniform_approx`: finite-dimensional subspace of sums of
  coordinate-projected piecewise Taylor polynomials uniformly approximating interaction DNNs on
  `[-α, α]^d`.
* `empLpCoveringNumber_truncBetaFun_interactionDNN_le`: Lemma 7 for `1 ≤ p < ∞`.
* `empLpCoveringNumber_truncBetaFun_interactionDNN_one_le`,
  `empLpCoveringNumber_div_beta_interactionDNN_one_le`: `p = 1` empirical covering bounds for
  the interaction model with `dStar`-dimensional scaling.
* `hasCountablePointwiseDense_truncBetaFun_interactionDNN`,
  `hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN`: countable pointwise-dense
  subclasses for bounded-weight truncated interaction DNN classes.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{le7}`, `\label{le7eq1}`–`\label{le7eq3}` (lines 2613–2728):
    `exists_subspace_interactionDNN_uniform_approx`,
    `empLpCoveringNumber_truncBetaFun_interactionDNN_le`,
    `empLpCoveringNumber_truncBetaFun_interactionDNN_one_le`.
  - Section 4.6 (lines 2744–2746): `empLpCoveringNumber_div_beta_interactionDNN_one_le`,
    `hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN`.

## Formalization Notes

None (in `\label{le7eq3}`, `main.tex` line 2644 prints `j ∈ {1, ..., d}` for the subnetwork input
index of `w_I`, where each `w_I` acts on `x_I ∈ ℝ^{d*}` so `j` ranges over `Fin dStar`; this is
handled seamlessly in `interactionDNNClass`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Nat Topology

/-! ### 1. Subspace Approximation and Lemma 7 -/

section InteractionCovering

private def coordPullbackLinear {d dStar : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) :
    (EuclideanSpace ℝ (Fin dStar) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun g x := g (coordSubspaceProj I x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_finset_sup_map_le {d dStar : ℕ}
    (W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin dStar) → ℝ)) [Module.Finite ℝ W₀]
    (s : Finset {S : Finset (Fin d) // S.card = dStar}) :
    Module.finrank ℝ (↥(s.sup fun I ↦ W₀.map (coordPullbackLinear I) :
      Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))) ≤
      s.card * Module.finrank ℝ W₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert I s hIs ih =>
    have hsup : (insert I s).sup (fun J ↦ W₀.map (coordPullbackLinear J)) =
        W₀.map (coordPullbackLinear I) ⊔
          s.sup (fun J ↦ W₀.map (coordPullbackLinear J)) := Finset.sup_insert
    rw [Finset.card_insert_of_notMem hIs, Nat.succ_mul]
    have hmono : Module.finrank ℝ ↥((insert I s).sup fun J ↦ W₀.map (coordPullbackLinear J)) ≤
        Module.finrank ℝ ↥(W₀.map (coordPullbackLinear I) ⊔
          s.sup fun J ↦ W₀.map (coordPullbackLinear J)) :=
      Submodule.finrank_mono hsup.le
    have hadd := Submodule.finrank_add_le_finrank_add_finrank
      (W₀.map (coordPullbackLinear I))
      (s.sup fun J ↦ W₀.map (coordPullbackLinear J))
    have hmap : Module.finrank ℝ (W₀.map (coordPullbackLinear I)) ≤ Module.finrank ℝ W₀ :=
      Submodule.finrank_map_le _ _
    omega

/-- Class of interaction deep neural networks `interactionDNN σ w` whose subset slices `w_I`
satisfy outer `ℓ_1` norm `≤ C`, hidden-layer non-bias weights `≤ B`, and input-layer non-bias
weights `≤ A` (requiring no bounds on bias weights). -/
def interactionDNNClass (σ : ℝ → ℝ) (K d dStar r L : ℕ) (A B C : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ w : InteractionDNNWeights K d dStar r L,
    f = interactionDNN σ w ∧
    (∀ I : {S : Finset (Fin d) // S.card = dStar},
      ∑ j : Fin K, |interactionSlice I w (.outer j)| ≤ C) ∧
    (∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
      |interactionSlice I w (.hidden l k' i j.succ)| ≤ B) ∧
    (∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (k' : Fin K) (i : Fin r) (j : Fin dStar),
      |interactionSlice I w (.input k' i j.succ)| ≤ A)}

/-- Definitional expansion of `interactionDNNClass`. -/
theorem interactionDNNClass_def (σ : ℝ → ℝ) (K d dStar r L : ℕ) (A B C : ℝ) :
    interactionDNNClass σ K d dStar r L A B C =
      {f | ∃ w : InteractionDNNWeights K d dStar r L,
        f = interactionDNN σ w ∧
        (∀ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ j : Fin K, |interactionSlice I w (.outer j)| ≤ C) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
          |interactionSlice I w (.hidden l k' i j.succ)| ≤ B) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k' : Fin K) (i : Fin r) (j : Fin dStar),
          |interactionSlice I w (.input k' i j.succ)| ≤ A)} := rfl

/-- Membership characterization of `interactionDNNClass`. -/
@[simp, grind =]
theorem mem_interactionDNNClass_iff {σ : ℝ → ℝ} {K d dStar r L : ℕ} {A B C : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ interactionDNNClass σ K d dStar r L A B C ↔
      ∃ w : InteractionDNNWeights K d dStar r L,
        f = interactionDNN σ w ∧
        (∀ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ j : Fin K, |interactionSlice I w (.outer j)| ≤ C) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
          |interactionSlice I w (.hidden l k' i j.succ)| ≤ B) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k' : Fin K) (i : Fin r) (j : Fin dStar),
          |interactionSlice I w (.input k' i j.succ)| ≤ A) := Iff.rfl

/-- Finite-dimensional subspace of sums of coordinate-projected piecewise Taylor polynomials
uniformly approximating bounded-weight interaction DNNs on `[-α, α]^d`, with
dimension bound scaling in `dStar` rather than `d`. -/
theorem exists_subspace_interactionDNN_uniform_approx (d dStar r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c56 > (0 : ℝ), ∃ c56_0 > (0 : ℝ), ∀ {K : ℕ} {α A B C ε : ℝ},
      1 ≤ α → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε →
      ∃ (H : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)),
        Module.Finite ℝ H ∧
        (Module.finrank ℝ H : ℝ) ≤
          c56 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) +
            c56_0 ∧
        ∀ {w : InteractionDNNWeights K d dStar r L},
          (∀ I : {S : Finset (Fin d) // S.card = dStar},
            ∑ j : Fin K, |interactionSlice I w (.outer j)| ≤ C) →
          (∀ (I : {S : Finset (Fin d) // S.card = dStar})
            (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
            |interactionSlice I w (.hidden l k' i j.succ)| ≤ B) →
          (∀ (I : {S : Finset (Fin d) // S.card = dStar})
            (k' : Fin K) (i : Fin r) (j : Fin dStar),
            |interactionSlice I w (.input k' i j.succ)| ≤ A) →
          ∃ h ∈ H, ∀ x : EuclideanSpace ℝ (Fin d), (∀ j : Fin d, |x j| ≤ α) →
            |interactionDNN σ w x - h x| ≤ ε / 2 := by
  obtain ⟨c16, hc16, hsub⟩ :=
    exists_subspace_parallelDNN_uniform_approx dStar r L k hk hσ hσ_bdd
  let N_I : ℕ := d.choose dStar
  let Pdim : ℝ := ∑ m : Fin k, (dStar : ℝ) ^ m.1
  have hPdim_nn : 0 ≤ Pdim := Finset.sum_nonneg fun _ _ ↦ by positivity
  let c56 : ℝ := max 1 ((N_I : ℝ) * (max (N_I : ℝ) 1) ^ ((dStar : ℝ) / k) * c16)
  let c56_0 : ℝ := (N_I : ℝ) * (2 ^ dStar * Pdim) + 1
  refine ⟨c56, by positivity, c56_0, by positivity, fun {K} {α A B C ε} hα hA hB hC hε ↦ ?_⟩
  by_cases hNI0 : N_I = 0
  · refine ⟨⊥, inferInstance, ?_, fun {w} _ _ _ ↦ ⟨0, Submodule.zero_mem _, fun x _ ↦ ?_⟩⟩
    · simp only [finrank_bot, CharP.cast_eq_zero]
      have hd_nn : 0 ≤ (c56 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
          (C / ε) ^ ((dStar : ℝ) / k) + c56_0 : ℝ) := by positivity
      exact hd_nn
    · have hempty : IsEmpty {S : Finset (Fin d) // S.card = dStar} := by
        rw [← Fintype.card_eq_zero_iff, card_interactionSubsets]; exact hNI0
      rw [interactionDNN_def, Finset.univ_eq_empty, Finset.sum_empty]
      simp only [Pi.zero_apply, sub_self, abs_zero]
      exact (half_pos hε).le
  · have hNI_pos : 0 < N_I := Nat.pos_of_ne_zero hNI0
    have hNI_posR : (0 : ℝ) < N_I := Nat.cast_pos.mpr hNI_pos
    have hNI_ge1 : (1 : ℝ) ≤ N_I := Nat.one_le_cast.mpr hNI_pos
    let ε' : ℝ := ε / (N_I : ℝ)
    have hε' : 0 < ε' := div_pos hε hNI_posR
    obtain ⟨W₀, hW₀_fin, hW₀_dim, hW₀_app⟩ := hsub hα hA hB hC hε'
    let _ := hW₀_fin
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
      Finset.univ.sup fun I ↦ W₀.map (coordPullbackLinear I)
    have hH_fin : Module.Finite ℝ H := Submodule.finite_finset_sup _ _
    have hfin_le : Module.finrank ℝ H ≤ N_I * Module.finrank ℝ W₀ := by
      simpa [N_I, card_interactionSubsets] using finrank_finset_sup_map_le W₀ Finset.univ
    have hratio : (C / ε') ^ ((dStar : ℝ) / k) =
        (N_I : ℝ) ^ ((dStar : ℝ) / k) * (C / ε) ^ ((dStar : ℝ) / k) := by
      have hdiv : C / ε' = (N_I : ℝ) * (C / ε) := by dsimp [ε']; field_simp [hNI_posR.ne', hε.ne']
      rw [hdiv, Real.mul_rpow hNI_posR.le (div_nonneg (by linarith) hε.le)]
    have hc16_le : (N_I : ℝ) * (N_I : ℝ) ^ ((dStar : ℝ) / k) * c16 ≤ c56 := by
      dsimp [c56]
      rw [max_eq_left hNI_ge1]
      exact le_max_right _ _
    have hdim_bd : (Module.finrank ℝ H : ℝ) ≤
        c56 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) +
          c56_0 := by
      have hfinR : (Module.finrank ℝ H : ℝ) ≤ (N_I : ℝ) * (Module.finrank ℝ W₀ : ℝ) := by
        exact_mod_cast hfin_le
      have hmul := mul_le_mul_of_nonneg_left hW₀_dim hNI_posR.le
      have hsplit : (N_I : ℝ) *
          (c16 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε') ^ ((dStar : ℝ) / k) +
            2 ^ dStar * Pdim) =
          ((N_I : ℝ) * (N_I : ℝ) ^ ((dStar : ℝ) / k) * c16) *
            α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) +
          (N_I : ℝ) * (2 ^ dStar * Pdim) := by
        rw [hratio]; ring
      have hterm1 : ((N_I : ℝ) * (N_I : ℝ) ^ ((dStar : ℝ) / k) * c16) *
            α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) ≤
          c56 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc16_le (by positivity))
              (by positivity))
            (by positivity))
          (by positivity)
      have hterm2 : (N_I : ℝ) * (2 ^ dStar * Pdim) ≤ c56_0 := by
        dsimp [c56_0]; exact le_add_of_nonneg_right zero_le_one
      exact hfinR.trans ((hmul.trans_eq hsplit).trans (add_le_add hterm1 hterm2))
    refine ⟨H, hH_fin, hdim_bd, fun {w} hw_out hw_hid hw_in ↦ ?_⟩
    have hex_slice : ∀ I : {S : Finset (Fin d) // S.card = dStar},
        ∃ g ∈ W₀, ∀ y : EuclideanSpace ℝ (Fin dStar), (∀ j : Fin dStar, |y j| ≤ α) →
          |parallelDNN σ (interactionSlice I w) y - g y| ≤ ε' / 2 :=
      fun I ↦ hW₀_app (hw_out I) (hw_hid I) (hw_in I)
    choose g hgW₀ hg_bd using hex_slice
    let h : EuclideanSpace ℝ (Fin d) → ℝ :=
      ∑ I : {S : Finset (Fin d) // S.card = dStar}, coordPullbackLinear I (g I)
    have hh_mem : h ∈ H := Submodule.sum_mem H fun I _ ↦
      Finset.le_sup (f := fun J ↦ W₀.map (coordPullbackLinear J)) (Finset.mem_univ I)
        (Submodule.mem_map_of_mem (hgW₀ I))
    refine ⟨h, hh_mem, fun x hx ↦ ?_⟩
    have hxI : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (j : Fin dStar),
        |coordSubspaceProj I x j| ≤ α := fun I j ↦ hx (I.1.orderEmbOfFin I.2 j)
    have hhx : h x = ∑ I : {S : Finset (Fin d) // S.card = dStar},
        g I (coordSubspaceProj I x) := by
      simp [h, Finset.sum_apply, coordPullbackLinear]
    rw [interactionDNN_def, hhx, ← Finset.sum_sub_distrib]
    calc |∑ I : {S : Finset (Fin d) // S.card = dStar},
          (parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x) -
            g I (coordSubspaceProj I x))|
        ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
          |parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x) -
            g I (coordSubspaceProj I x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : {S : Finset (Fin d) // S.card = dStar}, ε' / 2 :=
          Finset.sum_le_sum fun I _ ↦ hg_bd I (coordSubspaceProj I x) (hxI I)
      _ = (N_I : ℝ) * (ε' / 2) := by
          rw [Finset.sum_const, Finset.card_univ, card_interactionSubsets, nsmul_eq_mul]
      _ = ε / 2 := by dsimp [ε']; field_simp [hNI_posR.ne']

/-- **Lemma 7**: Empirical `L_p` covering number bound for bounded-weight
`T_β`-truncated interaction deep neural networks (`1 ≤ p < ∞`, `0 < ε < β`, `x_1^n ∈ [-α, α]^d`),
without any bounds on bias weights. The constants `(c52, c53)` depend only on
`(d, dStar, r, L, k, σ)`, while `c51` depends only on `p` via the Pollard–Haussler factor
`6 * 4^p` at radius `ε / 2`. -/
theorem empLpCoveringNumber_truncBetaFun_interactionDNN_le (d dStar r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c52 > (0 : ℝ), ∃ c53 > (0 : ℝ), ∀ {p : ℝ}, 1 ≤ p → ∃ c51 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C ε : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε → ε < β →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        empLpCoveringNumber p ε
            (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x ≠ ⊤ ∧
          ((empLpCoveringNumber p ε
            (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x).toNat : ℝ) ≤
            (c51 * β ^ p / ε ^ p) ^
              (c52 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
                (C / ε) ^ ((dStar : ℝ) / k) + c53) := by
  obtain ⟨c56, hc56, c56_0, hc56_0, hsub⟩ :=
    exists_subspace_interactionDNN_uniform_approx d dStar r L k hk hσ hσ_bdd
  refine ⟨2 * c56, by positivity, 2 * c56_0 + 3, by positivity,
    fun {p} hp ↦ ⟨6 * 4 ^ p, by positivity, fun {K n} {α β A B C ε}
      hα hβ hA hB hC hε0 hεβ x hx ↦ ?_⟩⟩
  obtain ⟨H, hH_fin, hH_dim, hH_app⟩ := hsub hα hA hB hC hε0
  let 𝒢 : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (H : Set (EuclideanSpace ℝ (Fin d) → ℝ))
  have happrox : ∀ f ∈ interactionDNNClass σ K d dStar r L A B C,
      ∃ g ∈ 𝒢, ∀ i : Fin n, |f (x i) - g (x i)| ≤ ε / 2 := by
    rintro f ⟨w, rfl, hw_out, hw_hid, hw_in⟩
    obtain ⟨g, hgH, hg_bd⟩ := hH_app hw_out hw_hid hw_in
    exact ⟨g, hgH, fun i ↦ hg_bd (x i) (hx i)⟩
  have hcov_mono : empLpCoveringNumber p ε
        (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x ≤
      empLpCoveringNumber p (ε / 2) (truncBetaFun β '' 𝒢) x := by
    simpa [show ε - ε / 2 = ε / 2 by ring] using
      empLpCoveringNumber_truncBetaFun_le_of_uniform_approx hp β ε (half_pos hε0).le happrox
  have hpdim : HasPseudoDimLe (truncBetaFun β '' 𝒢) (Module.finrank ℝ H) :=
    (HasPseudoDimLe.of_subset_submodule_finrank_le H le_rfl Subset.rfl).image_truncBetaFun β
  obtain ⟨hfinG, hbdG⟩ := hpdim.empLpCoveringNumber_le hβ
    (by rintro _ ⟨g, _, rfl⟩ y; exact abs_truncBetaFun_le hβ.le g y)
    hp (half_pos hε0)
    ((half_lt_self hε0).trans (hεβ.trans (lt_mul_of_one_lt_left hβ one_lt_two))).le x
  have hfinF : empLpCoveringNumber p ε
      (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x ≠ ⊤ :=
    ne_of_lt (hcov_mono.trans_lt (lt_top_iff_ne_top.mpr hfinG))
  have htoNat_le : (empLpCoveringNumber p ε
        (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x).toNat ≤
      (empLpCoveringNumber p (ε / 2) (truncBetaFun β '' 𝒢) x).toNat :=
    ENat.toNat_le_of_le_natCast (by rwa [ENat.natCast_toNat hfinG])
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hbase_eq : 6 * (2 * β / (ε / 2)) ^ p = 6 * 4 ^ p * β ^ p / ε ^ p := by
    rw [show 2 * β / (ε / 2) = 4 * (β / ε) by ring, Real.mul_rpow zero_le_four (by positivity),
      Real.div_rpow hβ.le hε0.le]
    ring
  have hbase_ge8 : 8 ≤ 6 * 4 ^ p * β ^ p / ε ^ p := by
    have h4p : (4 : ℝ) ≤ 4 ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp
    have hβϵ : 1 ≤ (β / ε) ^ p :=
      Real.one_le_rpow ((one_le_div hε0).mpr hεβ.le) hp0.le
    rw [show 6 * 4 ^ p * β ^ p / ε ^ p = (6 * 4 ^ p) * (β / ε) ^ p by
      rw [Real.div_rpow hβ.le hε0.le]; ring]
    nlinarith [show (0 : ℝ) ≤ 6 * 4 ^ p by positivity]
  have hbase_ge1 : 1 ≤ 6 * 4 ^ p * β ^ p / ε ^ p := le_trans (by norm_num) hbase_ge8
  have hexp_le : ((2 * max (Module.finrank ℝ H) 1 + 1 : ℕ) : ℝ) ≤
      (2 * c56) * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
        (C / ε) ^ ((dStar : ℝ) / k) + (2 * c56_0 + 3) := by
    have hmax_le : ((max (Module.finrank ℝ H) 1 : ℕ) : ℝ) ≤ (Module.finrank ℝ H : ℝ) + 1 := by
      exact_mod_cast (by omega : max (Module.finrank ℝ H) 1 ≤ Module.finrank ℝ H + 1)
    push_cast at hmax_le ⊢
    linarith [hH_dim, hmax_le]
  refine ⟨hfinF, (Nat.cast_le.mpr htoNat_le).trans (hbdG.trans ?_)⟩
  rw [hbase_eq]
  calc 8 * (6 * 4 ^ p * β ^ p / ε ^ p) ^ (2 * max (Module.finrank ℝ H) 1)
      ≤ (6 * 4 ^ p * β ^ p / ε ^ p) *
          (6 * 4 ^ p * β ^ p / ε ^ p) ^ (2 * max (Module.finrank ℝ H) 1) :=
        mul_le_mul_of_nonneg_right hbase_ge8 (by positivity)
    _ = (6 * 4 ^ p * β ^ p / ε ^ p) ^ ((2 * max (Module.finrank ℝ H) 1 + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_succ']
    _ ≤ (6 * 4 ^ p * β ^ p / ε ^ p) ^
          ((2 * c56) * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
            (C / ε) ^ ((dStar : ℝ) / k) + (2 * c56_0 + 3)) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le

/-- Specialization of Lemma 7 to `p = 1`, where all constants `(c51, c52, c53)`
depend only on `(d, dStar, r, L, k, σ)`. -/
theorem empLpCoveringNumber_truncBetaFun_interactionDNN_one_le (d dStar r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c51 > (0 : ℝ), ∃ c52 > (0 : ℝ), ∃ c53 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C ε : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε → ε < β →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        empLpCoveringNumber 1 ε
            (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x ≠ ⊤ ∧
          ((empLpCoveringNumber 1 ε
            (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x).toNat : ℝ) ≤
            (c51 * β / ε) ^
              (c52 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
                (C / ε) ^ ((dStar : ℝ) / k) + c53) := by
  obtain ⟨c52, hc52, c53, hc53, hle7⟩ :=
    empLpCoveringNumber_truncBetaFun_interactionDNN_le d dStar r L k hk hσ hσ_bdd
  obtain ⟨c51, hc51, h⟩ := hle7 (p := 1) le_rfl
  refine ⟨c51, hc51, c52, hc52, c53, hc53, fun hα hβ hA hB hC hε0 hεβ x hx ↦ ?_⟩
  simpa using h hα hβ hA hB hC hε0 hεβ x hx

/-- Normalized `L_1` covering bound for `{(1 / β) * T_β f : f ∈ ℱ_interaction}` used in
Theorem 3 (`main.tex` lines 2744–2746), valid for arbitrary `δ > 0` by clamping `min δ (1 / 2)`. -/
theorem empLpCoveringNumber_div_beta_interactionDNN_one_le (d dStar r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c54 > (0 : ℝ), ∃ c55 > (0 : ℝ), ∃ c56 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C δ : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < δ →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        let ℱ_div : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
          (fun f y ↦ f y / β) ''
            (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C)
        empLpCoveringNumber 1 δ ℱ_div x ≠ ⊤ ∧
          ((empLpCoveringNumber 1 δ ℱ_div x).toNat : ℝ) ≤
            (c54 / min δ (1 / 2)) ^
              (c55 * α ^ dStar * A ^ dStar * B ^ ((L - 1) * dStar) *
                (C / (β * min δ (1 / 2))) ^ ((dStar : ℝ) / k) + c56) := by
  obtain ⟨c51, hc51, c52, hc52, c53, hc53, hle7⟩ :=
    empLpCoveringNumber_truncBetaFun_interactionDNN_one_le d dStar r L k hk hσ hσ_bdd
  refine ⟨c51, hc51, c52, hc52, c53, hc53, fun {K n} {α β A B C δ}
      hα hβ hA hB hC hδ x hx ↦ ?_⟩
  intro ℱ_div
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hanti : empLpCoveringNumber 1 δ ℱ_div x ≤ empLpCoveringNumber 1 δ' ℱ_div x :=
    empLpCoveringNumber_anti_eps 1 (min_le_left δ (1 / 2)) ℱ_div x
  have hdiv_eq : empLpCoveringNumber 1 δ' ℱ_div x =
      empLpCoveringNumber 1 (δ' * β)
        (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x :=
    empLpCoveringNumber_div_const_eq zero_lt_one hβ δ'
      (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x
  obtain ⟨hfin, hbd⟩ := hle7 (K := K) hα hβ hA hB hC (ε := δ' * β)
    (mul_pos hδ'0 hβ) (mul_lt_of_lt_one_left hβ hδ'1) x hx
  have hfin_div : empLpCoveringNumber 1 δ ℱ_div x ≠ ⊤ :=
    ne_of_lt ((hanti.trans_eq hdiv_eq).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have htoNat : (empLpCoveringNumber 1 δ ℱ_div x).toNat ≤
      (empLpCoveringNumber 1 (δ' * β)
        (truncBetaFun β '' interactionDNNClass σ K d dStar r L A B C) x).toNat :=
    ENat.toNat_le_of_le_natCast (by rw [ENat.natCast_toNat hfin, ← hdiv_eq]; exact hanti)
  refine ⟨hfin_div, (Nat.cast_le.mpr htoNat).trans (hbd.trans_eq ?_)⟩
  rw [show c51 * β / (δ' * β) = c51 / δ' by field_simp [hβ.ne'], mul_comm δ' β]

/-- Countable pointwise-dense subclass for `truncBetaFun β '' (interactionDNN σ '' S)` for any
parameter set `S : Set (InteractionDNNWeights K d dStar r L)` whenever `σ` is continuous. -/
theorem hasCountablePointwiseDense_truncBetaFun_interactionDNN {σ : ℝ → ℝ} (hσ : Continuous σ)
    {K d dStar r L : ℕ} (β : ℝ) (S : Set (InteractionDNNWeights K d dStar r L)) :
    HasCountablePointwiseDense (truncBetaFun β '' (interactionDNN σ '' S)) := by
  rw [← Set.image_comp]
  exact hasCountablePointwiseDense_image_of_continuous S
    (fun w x ↦ truncBeta β (interactionDNN σ w x)) fun x ↦
      (continuous_truncBeta β).comp
        (contDiff_interactionDNN_weights (contDiff_zero.mpr hσ) x).continuous

/-- Countable pointwise-dense subclass for scaled truncated interaction DNNs
`(fun f y ↦ f y / β) '' (truncBetaFun β '' (interactionDNN σ '' S))`. -/
theorem hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN {σ : ℝ → ℝ}
    (hσ : Continuous σ) {K d dStar r L : ℕ} (β : ℝ)
    (S : Set (InteractionDNNWeights K d dStar r L)) :
    HasCountablePointwiseDense
      ((fun f y ↦ f y / β) '' (truncBetaFun β '' (interactionDNN σ '' S))) := by
  rw [← Set.image_comp, ← Set.image_comp]
  exact hasCountablePointwiseDense_image_of_continuous S
    (fun w x ↦ truncBeta β (interactionDNN σ w x) / β) fun x ↦
      ((continuous_truncBeta β).comp
        (contDiff_interactionDNN_weights (contDiff_zero.mpr hσ) x).continuous).div_const β

end InteractionCovering

end Papers.arxiv_2210_01443

end
