module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v1),
   https://arxiv.org/abs/2207.12067v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12067.TheoreticalFoundations

/-!
# Two-Step Latent Prediction Learns a Group Representation (`arXiv:2207.12067v1`)

This module formalizes Proposition 1 (`prop:twosteps`, Section 4 and Appendix B.1) of Hamza Keurti,
Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, and Bernhard Schölkopf, *"Homomorphism
Autoencoder -- Learning Group Structured Representations from Observed Transitions"*
(`arXiv:2207.12067v1`):

* `prop_twosteps_general`, `prop_twosteps`: continuous minimizers `(ρ, h, d)` of
  `E[L_pred^2(ρ, h) + γ L_rec^k(ρ, h, d)]` (for `γ > 0`, `t + 2 ≤ n`, `t + k ≤ n`) restrict on
  `V = Submodule.span ℝ (h '' (b '' S_i))` to a continuous group representation
  `ρ_V : G →ₜ* (V →L[ℝ] V)ˣ`, with `h` injective on `b '' S_i` and `(ρ_V, h)` group-structured on
  the `G`-invariant support `S_i`.
* `prop_twosteps_nontrivial_general`, `prop_twosteps_nontrivial`: when `G` acts non-trivially on
  `S_i` (`∃ g : G, ∃ w ∈ S_i, g • w ≠ w`), the restricted representation `ρ_V` is strictly
  non-trivial (`∃ g : G, ρ_V g ≠ 1`).
* `prop_twosteps_faithful_general`, `prop_twosteps_faithful`: when `G` acts faithfully on `S_i`,
  the restricted representation `ρ_V` is injective (faithful).

## Main declarations

* `prop_twosteps_general`, `prop_twosteps`.
* `prop_twosteps_nontrivial_general`, `prop_twosteps_nontrivial`.
* `prop_twosteps_faithful_general`, `prop_twosteps_faithful`.

## Source correspondence

* Section 4 & Appendix B.1 (`prop:twosteps`, `main.tex` lines 526–530; `supplement.tex` lines
  219–334): `prop_twosteps_general`, `prop_twosteps`, `prop_twosteps_nontrivial_general`,
  `prop_twosteps_nontrivial`, `prop_twosteps_faithful_general`, `prop_twosteps_faithful`.

## Formalization Notes

* In `prop:twosteps` (`supplement.tex` lines 219–224 and `main.tex` lines 526–530), non-triviality
  of the restricted representation `ρ_V` requires that `G` acts non-trivially on the `G`-invariant
  initial-state support `S_i` (`∃ g : G, ∃ w ∈ S_i, g • w ≠ w`), which is not implied by
  injectivity of `ρ*` on `W*` or injectivity of `h` on `b '' S_i`. The unconditional
  representation and equivariance conclusions are proved in `prop_twosteps` and
  `prop_twosteps_general`, the sharp repaired non-triviality statement in `prop_twosteps_nontrivial`
  and `prop_twosteps_nontrivial_general`, and a compiling counterexample on `Circle ⊕ Circle` in
  `Papers.arxiv_2207_12067.ExamplesAndErrata`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

open MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal

section PropositionTwoSteps

private lemma span_rep_of_step_eqs
    {G W O Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : W → O} {h : O → Z} {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hstep1 : ∀ w ∈ S_i, ∀ g : G, ρ g (h (b w)) = h (b (g • w)))
    (hstep2 : ∀ w ∈ S_i, ∀ g₁ g₂ : G, ρ g₂ (ρ g₁ (h (b w))) = h (b (g₂ • (g₁ • w)))) :
    let V : Submodule ℝ Z := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      ∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Z) = ρ g v := by
  intro V
  have hV_inv : ∀ (g : G), ∀ z ∈ V, ρ g z ∈ V := by
    intro g z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hstep1 w hw g]
      exact Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact V.add_mem hx hy
    · intro a x _ hx
      rw [map_smul]
      exact V.smul_mem a hx
  have hV_one : ∀ z ∈ V, ρ 1 z = z := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hstep1 w hw 1, one_smul]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro a x _ hx
      rw [map_smul, hx]
  have hV_mul : ∀ (g₁ g₂ : G), ∀ z ∈ V, ρ (g₂ * g₁) z = ρ g₂ (ρ g₁ z) := by
    intro g₁ g₂ z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hstep1 w hw (g₂ * g₁), mul_smul, hstep2 w hw g₁ g₂]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, map_add, hx, hy]
    · intro a x _ hx
      rw [map_smul, map_smul, map_smul, hx]
  let ρV : G →ₜ* (V →L[ℝ] V)ˣ :=
    { toFun g :=
        { val := restrictCLM (ρ g) V (hV_inv g)
          inv := restrictCLM (ρ g⁻¹) V (hV_inv g⁻¹)
          val_inv := by
            ext v
            change ρ g (ρ g⁻¹ v) = v
            rw [← hV_mul g⁻¹ g v v.2, mul_inv_cancel, hV_one v v.2]
          inv_val := by
            ext v
            change ρ g⁻¹ (ρ g v) = v
            rw [← hV_mul g g⁻¹ v v.2, inv_mul_cancel, hV_one v v.2] }
      map_one' := by
        apply Units.ext
        ext v
        exact hV_one v v.2
      map_mul' g₁ g₂ := by
        apply Units.ext
        ext v
        exact hV_mul g₂ g₁ v v.2
      continuous_toFun := by
        rw [Units.continuous_iff]
        refine ⟨continuous_restrictCLM hρ V hV_inv, ?_⟩
        exact continuous_restrictCLM (hρ.comp continuous_inv) V (fun g ↦ hV_inv g⁻¹) }
  exact ⟨ρV, fun _ _ ↦ rfl⟩

/-- Generalized Proposition 1 (`prop:twosteps`, Section 4 & Appendix B.1): under Assumption 1,
a smooth embedding `b : W → O`, a positive Borel measure `μ` on `W`, Haar probability measure
`μ_G` on `G`, and a trajectory distribution whose step-`t` pushforward has continuous nonnegative
density supported on `S_i × G × G` with `S_i` `G`-invariant, if
`Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z`, `γ > 0`, `t + 2 ≤ n`, and `t + k ≤ n`, then any
continuous `(ρ, h, d)` minimizing `E[L_pred^2(ρ, h) + γ L_rec^k(ρ, h, d)]` satisfies:
1. `ρ` restricts to a continuous group representation `ρ_V : G →ₜ* (V →L[ℝ] V)ˣ` on
   `V = Submodule.span ℝ (h '' (b '' S_i))`;
2. `h` is injective on `b '' S_i` (with left inverse `d`);
3. `(ρ_V, h)` is a group-structured (equivariant) representation on `S_i`. -/
theorem prop_twosteps_general
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Z →L[ℝ] Z) (h' : O → Z) (d' : Z → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Z := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Z) = ρ g v) ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) := by
  have : ContinuousSMul G W := continuousSMul_of_isLinearWorldAction hact
  obtain ⟨ρ₀, h₀, d₀, hρ₀, hh₀, hd₀, _, _, hpred₀, hrec₀⟩ :=
    exists_zero_loss_competitor hb hact hdim
  have hcomp_zero : ∀ q : W × (Fin n → G),
      theoryLoss k γ ρ₀ h₀ d₀ (rolloutObs b q.1 q.2) q.2 = 0 := fun q ↦ by
    rw [theoryLoss_def, hpred₀ 2 n q.1 q.2, hrec₀ k n q.1 q.2, mul_zero, add_zero]
  have hle0 : ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤ 0 := by
    have hle := hmin ρ₀ h₀ d₀ hρ₀ hh₀ hd₀
    simp only [hcomp_zero, integral_zero] at hle
    exact hle
  have hge0 : 0 ≤ ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν :=
    integral_nonneg fun q ↦ theoryLoss_nonneg hγ.le k ρ h d (rolloutObs b q.1 q.2) q.2
  have hint_zero : ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν = 0 :=
    le_antisymm hle0 hge0
  let F : W × (Fin n → G) → ℝ := fun q ↦ theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2
  have hb_cont : Continuous b := hb.contMDiff.continuous
  have hF_cont : Continuous F :=
    (continuous_subseqPredLoss_rollout hb_cont hρ hh n 2).add
      (continuous_const.mul (continuous_subseqReconLoss_rollout hb_cont hρ hh hd n k))
  have hF_nonneg : ∀ q, 0 ≤ F q :=
    fun q ↦ theoryLoss_nonneg hγ.le k ρ h d (rolloutObs b q.1 q.2) q.2
  have hpred_le_F : ∀ q, subseqPredLoss 2 ρ h (rolloutObs b q.1 q.2) q.2 ≤ F q := fun q ↦
    le_add_of_nonneg_right (mul_nonneg hγ.le (subseqReconLoss_nonneg k ρ h d _ _))
  have hrec_le_F : ∀ q, γ * subseqReconLoss k ρ h d (rolloutObs b q.1 q.2) q.2 ≤ F q := fun q ↦
    le_add_of_nonneg_left (subseqPredLoss_nonneg 2 ρ h _ _)
  -- Step 1: 1-step equivariance on S_i × G
  let ψ₁ : W × G × G → ℝ := fun x ↦ ‖h (b (x.2.1 • x.1)) - ρ x.2.1 (h (b x.1))‖ ^ 2
  have hψ₁_cont : Continuous ψ₁ := by
    have h1 : Continuous (fun x : W × G × G ↦ h (b (x.2.1 • x.1))) :=
      hh.comp (hb_cont.comp
        ((continuous_fst.comp continuous_snd).smul continuous_fst))
    have h2a : Continuous (fun x : W × G × G ↦ h (b x.1)) :=
      hh.comp (hb_cont.comp continuous_fst)
    have h2b : Continuous (fun x : W × G × G ↦ ρ x.2.1) :=
      hρ.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun x : W × G × G ↦ ρ x.2.1 (h (b x.1))) := by
      convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (h2a.prodMk h2b) using 1
      rfl
    exact ((h1.sub h2).norm).pow 2
  have hψ₁_le : ∀ q, ψ₁ (stepTriple t ht q) ≤ F q := by
    intro q
    let s : Fin (n + 1 - 2) := ⟨t, by omega⟩
    have hterm : latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) s)
        (sliceAct 2 q.2 s) ≤ subseqPredLoss 2 ρ h (rolloutObs b q.1 q.2) q.2 :=
      Finset.single_le_sum (f := fun u : Fin (n + 1 - 2) ↦
        latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) u) (sliceAct 2 q.2 u))
        (fun u _ ↦ latentPredLoss_nonneg ρ h _ _) (Finset.mem_univ s)
    have hj0 : ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s (0 : Fin 2).succ) -
        prefixProd ρ (sliceAct 2 q.2 s) (0 : Fin 2).succ
          (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 ≤
        latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) s) (sliceAct 2 q.2 s) :=
      Finset.single_le_sum
        (f := fun j : Fin 2 ↦ ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s j.succ) -
          prefixProd ρ (sliceAct 2 q.2 s) j.succ (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    have hEq : ψ₁ (stepTriple t ht q) =
        ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s (0 : Fin 2).succ) -
          prefixProd ρ (sliceAct 2 q.2 s) (0 : Fin 2).succ
            (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 := by
      have h1 : prefixProd ρ (sliceAct 2 q.2 s) (0 : Fin 2).succ = ρ (q.2 ⟨t, by omega⟩) :=
        prefixProd_one ρ (sliceAct 2 q.2 s)
      rw [h1]
      simp only [ψ₁, stepTriple_def, sliceObs_apply, rolloutObs_apply, s]
      have hsucc := rolloutStates_add_one q.1 q.2 (t := t) (by omega)
      simp only [Fin.val_succ, Fin.val_zero, add_zero, hsucc]
    rw [hEq]
    exact (hj0.trans hterm).trans (hpred_le_F q)
  have hvanish₁ := eq_zero_on_support_of_integral_eq_zero hact ht ν μ μ_G
    hp_cont hp_nonneg hdist hsupp hF_cont hF_nonneg hint_zero
    hψ₁_cont (fun _ ↦ sq_nonneg _) hψ₁_le
  have hstep1 : ∀ w ∈ S_i, ∀ g : G, ρ g (h (b w)) = h (b (g • w)) := by
    intro w hw g
    have h0 := hvanish₁ w hw g 1
    simp only [ψ₁, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  -- Step 2: 2-step identity on S_i × G × G
  let ψ₂ : W × G × G → ℝ :=
    fun x ↦ ‖h (b (x.2.2 • (x.2.1 • x.1))) - ρ x.2.2 (ρ x.2.1 (h (b x.1)))‖ ^ 2
  have hψ₂_cont : Continuous ψ₂ := by
    have h1 : Continuous (fun x : W × G × G ↦ h (b (x.2.2 • (x.2.1 • x.1)))) :=
      hh.comp (hb_cont.comp
        ((continuous_snd.comp continuous_snd).smul
          ((continuous_fst.comp continuous_snd).smul continuous_fst)))
    have h2a : Continuous (fun x : W × G × G ↦ h (b x.1)) :=
      hh.comp (hb_cont.comp continuous_fst)
    have h2b : Continuous (fun x : W × G × G ↦ ρ x.2.1) :=
      hρ.comp (continuous_fst.comp continuous_snd)
    have h2ab : Continuous (fun x : W × G × G ↦ ρ x.2.1 (h (b x.1))) := by
      convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (h2a.prodMk h2b) using 1
      rfl
    have h2c : Continuous (fun x : W × G × G ↦ ρ x.2.2) :=
      hρ.comp (continuous_snd.comp continuous_snd)
    have h2 : Continuous (fun x : W × G × G ↦ ρ x.2.2 (ρ x.2.1 (h (b x.1)))) := by
      convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (h2ab.prodMk h2c) using 1
      rfl
    exact ((h1.sub h2).norm).pow 2
  have hψ₂_le : ∀ q, ψ₂ (stepTriple t ht q) ≤ F q := by
    intro q
    let s : Fin (n + 1 - 2) := ⟨t, by omega⟩
    have hterm : latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) s)
        (sliceAct 2 q.2 s) ≤ subseqPredLoss 2 ρ h (rolloutObs b q.1 q.2) q.2 :=
      Finset.single_le_sum (f := fun u : Fin (n + 1 - 2) ↦
        latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) u) (sliceAct 2 q.2 u))
        (fun u _ ↦ latentPredLoss_nonneg ρ h _ _) (Finset.mem_univ s)
    have hj1 : ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s (1 : Fin 2).succ) -
        prefixProd ρ (sliceAct 2 q.2 s) (1 : Fin 2).succ
          (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 ≤
        latentPredLoss ρ h (sliceObs 2 (rolloutObs b q.1 q.2) s) (sliceAct 2 q.2 s) :=
      Finset.single_le_sum
        (f := fun j : Fin 2 ↦ ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s j.succ) -
          prefixProd ρ (sliceAct 2 q.2 s) j.succ (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
    have hEq : ψ₂ (stepTriple t ht q) =
        ‖h (sliceObs 2 (rolloutObs b q.1 q.2) s (1 : Fin 2).succ) -
          prefixProd ρ (sliceAct 2 q.2 s) (1 : Fin 2).succ
            (h (sliceObs 2 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 := by
      have h2 : prefixProd ρ (sliceAct 2 q.2 s) (1 : Fin 2).succ =
          ρ (q.2 ⟨t + 1, by omega⟩) ∘L ρ (q.2 ⟨t, by omega⟩) :=
        prefixProd_two ρ (sliceAct 2 q.2 s)
      rw [h2, ContinuousLinearMap.comp_apply]
      simp only [ψ₂, stepTriple_def, sliceObs_apply, rolloutObs_apply, s]
      have hsucc2 := rolloutStates_add_two q.1 q.2 ht
      simp only [Fin.val_succ, Fin.val_one, Fin.val_zero, add_zero, hsucc2]
    rw [hEq]
    exact (hj1.trans hterm).trans (hpred_le_F q)
  have hvanish₂ := eq_zero_on_support_of_integral_eq_zero hact ht ν μ μ_G
    hp_cont hp_nonneg hdist hsupp hF_cont hF_nonneg hint_zero
    hψ₂_cont (fun _ ↦ sq_nonneg _) hψ₂_le
  have hstep2 : ∀ w ∈ S_i, ∀ g₁ g₂ : G, ρ g₂ (ρ g₁ (h (b w))) = h (b (g₂ • (g₁ • w))) := by
    intro w hw g₁ g₂
    have h0 := hvanish₂ w hw g₁ g₂
    simp only [ψ₂, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  -- Step 3: 0-step reconstruction at time t gives injectivity of h on b '' S_i
  let ψ₀ : W × G × G → ℝ := fun x ↦ γ * ‖b x.1 - d (h (b x.1))‖ ^ 2
  have hψ₀_cont : Continuous ψ₀ :=
    continuous_const.mul <|
      (((hb_cont.comp continuous_fst).sub
        (hd.comp (hh.comp (hb_cont.comp continuous_fst)))).norm).pow 2
  have hψ₀_le : ∀ q, ψ₀ (stepTriple t ht q) ≤ F q := by
    intro q
    let s : Fin (n + 1 - k) := ⟨t, by omega⟩
    have hterm : reconLoss ρ h d (sliceObs k (rolloutObs b q.1 q.2) s)
        (sliceAct k q.2 s) ≤ subseqReconLoss k ρ h d (rolloutObs b q.1 q.2) q.2 :=
      Finset.single_le_sum (f := fun u : Fin (n + 1 - k) ↦
        reconLoss ρ h d (sliceObs k (rolloutObs b q.1 q.2) u) (sliceAct k q.2 u))
        (fun u _ ↦ reconLoss_nonneg ρ h d _ _) (Finset.mem_univ s)
    have hj0 : ‖sliceObs k (rolloutObs b q.1 q.2) s 0 -
        d (prefixProd ρ (sliceAct k q.2 s) 0 (h (sliceObs k (rolloutObs b q.1 q.2) s 0)))‖ ^ 2 ≤
        reconLoss ρ h d (sliceObs k (rolloutObs b q.1 q.2) s) (sliceAct k q.2 s) :=
      Finset.single_le_sum
        (f := fun j : Fin (k + 1) ↦ ‖sliceObs k (rolloutObs b q.1 q.2) s j -
          d (prefixProd ρ (sliceAct k q.2 s) j (h (sliceObs k (rolloutObs b q.1 q.2) s 0)))‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (k + 1)))
    have hEq : ψ₀ (stepTriple t ht q) = γ * ‖sliceObs k (rolloutObs b q.1 q.2) s 0 -
        d (prefixProd ρ (sliceAct k q.2 s) 0 (h (sliceObs k (rolloutObs b q.1 q.2) s 0)))‖ ^ 2 := by
      simp [ψ₀, stepTriple_def, s]
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left (hj0.trans hterm) hγ.le).trans (hrec_le_F q)
  have hvanish₀ := eq_zero_on_support_of_integral_eq_zero hact ht ν μ μ_G
    hp_cont hp_nonneg hdist hsupp hF_cont hF_nonneg hint_zero
    hψ₀_cont (fun _ ↦ mul_nonneg hγ.le (sq_nonneg _)) hψ₀_le
  have hinj : Set.InjOn h (b '' S_i) := by
    have hleft_inv : ∀ w ∈ S_i, d (h (b w)) = b w := by
      intro w hw
      have h0 := hvanish₀ w hw 1 1
      simp only [ψ₀, mul_eq_zero, hγ.ne', false_or, sq_eq_zero_iff, norm_eq_zero,
        sub_eq_zero] at h0
      exact h0.symm
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
    rw [← hleft_inv w₁ hw₁, ← hleft_inv w₂ hw₂, heq]
  -- Step 4: Restrict ρ to V = span (h '' (b '' S_i))
  obtain ⟨ρ_V, hρ_V⟩ := span_rep_of_step_eqs hρ hS_inv hstep1 hstep2
  refine ⟨ρ_V, hρ_V, hinj, fun g w hw ↦ ?_⟩
  apply Subtype.ext
  exact (hstep1 w hw g).symm.trans
    (hρ_V g ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩).symm

/-- Proposition 1 (`prop:twosteps`) on latent space `Z = Wstar`: continuous minimizers `(ρ, h, d)`
of `E[L_pred^2(ρ, h) + γ L_rec^k(ρ, h, d)]` restrict to a continuous group representation
`ρ_V : G →ₜ* (V →L[ℝ] V)ˣ` on `V = Submodule.span ℝ (h '' (b '' S_i))`, with `h` injective on
`b '' S_i` and `(ρ_V, h)` group-structured on `S_i`. -/
theorem prop_twosteps
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Wstar →L[ℝ] Wstar} {h : O → Wstar} {d : Wstar → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Wstar →L[ℝ] Wstar) (h' : O → Wstar) (d' : Wstar → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Wstar := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Wstar) = ρ g v) ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) :=
  prop_twosteps_general hb hact le_rfl ht htk hγ ν μ μ_G hp_cont hp_nonneg
    hS_inv hdist hsupp hρ hh hd hmin

/-- Sharp repaired Proposition 1 (`prop:twosteps`) for general `Z` with
`Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z`: when `G` acts non-trivially on the `G`-invariant
initial-state support `S_i` (`∃ g : G, ∃ w ∈ S_i, g • w ≠ w`), the restricted representation `ρ_V`
is strictly non-trivial (`∃ g : G, ρ_V g ≠ 1`). -/
theorem prop_twosteps_nontrivial_general
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hnontriv : ∃ g : G, ∃ w ∈ S_i, g • w ≠ w)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Z →L[ℝ] Z) (h' : O → Z) (d' : Z → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Z := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Z) = ρ g v) ∧
      (∃ g : G, ρ_V g ≠ 1) ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) := by
  obtain ⟨ρ_V, hres, hinj, hequiv⟩ :=
    prop_twosteps_general hb hact hdim ht htk hγ ν μ μ_G hp_cont hp_nonneg
      hS_inv hdist hsupp hρ hh hd hmin
  refine ⟨ρ_V, hres, ?_, hinj, hequiv⟩
  obtain ⟨g, w, hw, hgw⟩ := hnontriv
  refine ⟨g, fun h1 ↦ hgw ?_⟩
  have heq := hequiv g w hw
  rw [h1, Units.val_one, one_apply_eq_self] at heq
  have hhb : h (b (g • w)) = h (b w) := congrArg Subtype.val heq
  have hbw : b (g • w) = b w := hinj ⟨g • w, hS_inv g w hw, rfl⟩ ⟨w, hw, rfl⟩ hhb
  exact hb.isEmbedding.injective hbw

/-- Sharp repaired Proposition 1 (`prop:twosteps`) on latent space `Z = Wstar`: when `G` acts
non-trivially on `S_i`, the restricted representation `ρ_V` is strictly non-trivial. -/
theorem prop_twosteps_nontrivial
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hnontriv : ∃ g : G, ∃ w ∈ S_i, g • w ≠ w)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Wstar →L[ℝ] Wstar} {h : O → Wstar} {d : Wstar → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Wstar →L[ℝ] Wstar) (h' : O → Wstar) (d' : Wstar → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Wstar := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Wstar) = ρ g v) ∧
      (∃ g : G, ρ_V g ≠ 1) ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) :=
  prop_twosteps_nontrivial_general hb hact le_rfl ht htk hγ ν μ μ_G hp_cont hp_nonneg
    hS_inv hnontriv hdist hsupp hρ hh hd hmin

/-- Faithfulness strengthening of Proposition 1 (`prop:twosteps`): whenever `G` acts faithfully on
the `G`-invariant support `S_i`, the restricted representation `ρ_V : G →ₜ* (V →L[ℝ] V)ˣ` is
injective (faithful). -/
theorem prop_twosteps_faithful_general
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hfaithful : ∀ g₁ g₂ : G, (∀ w ∈ S_i, g₁ • w = g₂ • w) → g₁ = g₂)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Z →L[ℝ] Z) (h' : O → Z) (d' : Z → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Z := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Z) = ρ g v) ∧
      Function.Injective ρ_V ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) := by
  obtain ⟨ρ_V, hres, hinj, hequiv⟩ :=
    prop_twosteps_general hb hact hdim ht htk hγ ν μ μ_G hp_cont hp_nonneg
      hS_inv hdist hsupp hρ hh hd hmin
  refine ⟨ρ_V, hres, ?_, hinj, hequiv⟩
  intro g₁ g₂ hρeq
  refine hfaithful g₁ g₂ fun w hw ↦ ?_
  have h1 := hequiv g₁ w hw
  have h2 := hequiv g₂ w hw
  rw [hρeq] at h1
  have hhb : h (b (g₁ • w)) = h (b (g₂ • w)) := congrArg Subtype.val (h1.trans h2.symm)
  exact hb.isEmbedding.injective
    (hinj ⟨g₁ • w, hS_inv g₁ w hw, rfl⟩ ⟨g₂ • w, hS_inv g₂ w hw, rfl⟩ hhb)

/-- Faithfulness strengthening of Proposition 1 (`prop:twosteps`) on `Z = Wstar`. -/
theorem prop_twosteps_faithful
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t k : ℕ} (ht : t + 2 ≤ n) (htk : t + k ≤ n)
    {γ : ℝ} (hγ : 0 < γ)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W} (hS_inv : ∀ (g : G) (w : W), w ∈ S_i → g • w ∈ S_i)
    (hfaithful : ∀ g₁ g₂ : G, (∀ w ∈ S_i, g₁ • w = g₂ • w) → g₁ = g₂)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {ρ : G → Wstar →L[ℝ] Wstar} {h : O → Wstar} {d : Wstar → O}
    (hρ : Continuous ρ) (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (ρ' : G → Wstar →L[ℝ] Wstar) (h' : O → Wstar) (d' : Wstar → O),
      Continuous ρ' → Continuous h' → Continuous d' →
      ∫ q, theoryLoss k γ ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, theoryLoss k γ ρ' h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    let V : Submodule ℝ Wstar := Submodule.span ℝ (h '' (b '' S_i))
    ∃ ρ_V : G →ₜ* (V →L[ℝ] V)ˣ,
      (∀ (g : G) (v : V), ((ρ_V g : V →L[ℝ] V) v : Wstar) = ρ g v) ∧
      Function.Injective ρ_V ∧
      Set.InjOn h (b '' S_i) ∧
      (∀ (g : G) (w : W) (hw : w ∈ S_i),
        (⟨h (b (g • w)), Submodule.subset_span ⟨b (g • w), ⟨g • w, hS_inv g w hw, rfl⟩, rfl⟩⟩ : V) =
          (ρ_V g : V →L[ℝ] V) ⟨h (b w), Submodule.subset_span ⟨b w, ⟨w, hw, rfl⟩, rfl⟩⟩) :=
  prop_twosteps_faithful_general hb hact le_rfl ht htk hγ ν μ μ_G hp_cont hp_nonneg
    hS_inv hfaithful hdist hsupp hρ hh hd hmin

end PropositionTwoSteps

end Papers.arxiv_2207_12067
