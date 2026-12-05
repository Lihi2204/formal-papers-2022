module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.UrysohnForwardDynamics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Genuine-Carrier Urysohn Integrodifference Counterexamples

Genuine-carrier Urysohn integrodifference counterexamples on `Set.Icc (0 : ℝ) 1` equipped with
restricted Lebesgue measure (`Measure.comap Subtype.val volume`) for Section 5 of
`arXiv:2205.05556v1`, formalized under standard Lean axioms.

## Main declarations

* `prop54Kernel`, `prop54_openBall_counterexample`: refutation of forward absorption for the
  open-ball candidate $\overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))}$ at $R = 1 > 0$ on
  $\Omega = [0, 1]$ with Lebesgue measure and $Z = \{0\} \cup [1, 2]$.
* `thm55aKernel`, `thm55a_ide_counterexample`: refutation of asymptotic positive invariance of
  $\omega_{\mathcal{A}}^+$ without uniform attraction of $K$ to $\omega_{\mathcal{A}}^+$ on
  $\Omega = [0, 1]$ with $1$-Lipschitz kernels and compact $K$.
* `thm55bKernel`, `thm55b_ide_counterexample`: refutation of asymptotic negative invariance of
  $\omega_{\mathcal{A}}^+$ when finite-horizon Lipschitz products are bounded only pointwise in
  $\tau \in \mathbb{I}$.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 5, L1346–1407):
  Proposition 5.4 (, L1346–1375) and Theorem 5.5 (, L1377–1407).

## Formalization Notes

* **Proposition 5.4 (, L1349)**: At positive radius $R = 1 > 0$,
  `prop54_openBall_counterexample` shows that $\overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))} =
  \{0\}$ fails to absorb the constant solution $u \equiv 1 \in U$; repaired with
  `Metric.closedBall` in `prop_urysohn_ide_dissipativity`
  (`Papers.arxiv_2205_05556.IntegrodifferenceOperators`).
* **Theorem 5.5(a) (L1381–1383) & Theorem 5.5(b) (, L1384–1386)**:
  `thm55a_ide_counterexample` and `thm55b_ide_counterexample` refute the unamended claims on
  $C([0, 1], \mathbb{R}^1)$ with Lebesgue measure; repaired in
  `Papers.arxiv_2205_05556.UrysohnForwardDynamics`.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Genuine-carrier Urysohn IDE counterexamples on $\Omega = [0, 1]$ -/

section Counterexamples

private abbrev Ω₀ := Set.Icc (0 : ℝ) 1
private noncomputable abbrev μ₀ : Measure Ω₀ := Measure.comap Subtype.val (volume : Measure ℝ)
private abbrev Z₀ : Set (EucSpace 1) := {z : EucSpace 1 | z 0 ∈ Set.Icc (0 : ℝ) 1}

private noncomputable def euc1CLM : ℝ →L[ℝ] EucSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma euc1CLM_eq_single (c : ℝ) : euc1CLM c = EuclideanSpace.single (0 : Fin 1) c := by
  ext i; rw [Fin.eq_zero i]; simp [euc1CLM]

private lemma norm_euc1CLM (c : ℝ) : ‖euc1CLM c‖ = |c| := by
  simp [euc1CLM, norm_smul, PiLp.norm_single]

private lemma norm_euc1_eq_abs (z : EucSpace 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def scalarConstMap (c : ℝ) : C(Ω₀, EucSpace 1) :=
  ContinuousMap.const Ω₀ (euc1CLM c)

private lemma scalarConstMap_zero : scalarConstMap 0 = 0 := by ext x i; simp [scalarConstMap]

private lemma norm_scalarConstMap_sub (a b : ℝ) :
    ‖scalarConstMap a - scalarConstMap b‖ = |a - b| := by
  have hx₀ : Ω₀ := ⟨0, le_rfl, zero_le_one⟩
  refine le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun _ ↦ ?_) ?_
  · simp [scalarConstMap, ← map_sub, norm_euc1CLM]
  · simpa [scalarConstMap, ← map_sub, norm_euc1CLM] using
      ContinuousMap.norm_coe_le_norm (scalarConstMap a - scalarConstMap b) hx₀

private lemma continuous_scalarConstMap : Continuous scalarConstMap :=
  Metric.continuous_iff.mpr fun a ε hε ↦
    ⟨ε, hε, fun b hb ↦ by rwa [dist_eq_norm, norm_scalarConstMap_sub, ← Real.dist_eq]⟩

private lemma scalarConstMap_mem_iff {c : ℝ} :
    scalarConstMap c ∈ ideStateSet Ω₀ Z₀ ↔ c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_ideStateSet_iff]
  refine ⟨fun h ↦ ?_, fun hc _ ↦ ?_⟩
  · simpa [scalarConstMap, Z₀, euc1CLM] using h ⟨0, le_rfl, zero_le_one⟩
  · simpa [scalarConstMap, Z₀, euc1CLM] using hc

private lemma isClosed_Z₀ : IsClosed Z₀ :=
  isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous

private lemma μ₀_univ : μ₀ Set.univ = 1 := by
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ measurableSet_Icc.subtype_image hs) volume MeasurableSet.univ,
    Subtype.coe_image_univ, Real.volume_Icc]
  norm_num

private lemma μ₀_real_univ : μ₀.real Set.univ = 1 := by simp [Measure.real, μ₀_univ]

/-- Kernel $k_t(x, y, z) = \min(z_0, 1)\,e_0$ for all $t \in \mathbb{Z}$. -/
noncomputable def prop54Kernel :
    ℤ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → EucSpace 1 → EucSpace 1 :=
  fun _ _ _ z ↦ EuclideanSpace.single (0 : Fin 1) (min (z 0) 1)

lemma prop54Kernel_def : prop54Kernel =
    fun _ _ _ z ↦ EuclideanSpace.single (0 : Fin 1) (min (z 0) 1) := by rfl

/-- Urysohn IDE counterexample on $\Omega = [0, 1]$ with Lebesgue measure ($\mu(\Omega) = 1$),
$Z = \{0\} \cup [1, 2]$, $\kappa_t \equiv 1$, and $R = 1 > 0$, where every hypothesis holds yet
the open-ball set $\{(t, u) \in \mathbb{N}_0 \times U :
u \in \overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))}\}$ has fibres $\{0\}$ and fails to absorb
the constant solution $u \equiv 1 \in U$. -/
theorem prop54_openBall_counterexample :
    let Ω := Set.Icc (0 : ℝ) 1
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | z 0 = 0 ∨ z 0 ∈ Set.Icc (1 : ℝ) 2}
    let κ : ℤ → Ω → Ω → ℝ := fun _ _ _ ↦ 1
    let U := ideStateSet Ω Z
    let F := fun t ↦ urysohnOp μ (prop54Kernel t) Z
    let R := ⨆ t : natZeroInterval, urysohnBound μ (κ t.1)
    let 𝒜_open := {p ∈ natZeroInterval ×ˢ U |
      p.2 ∈ closure (F (ideStepIndex natZeroInterval p.1) '' (U ∩ Metric.ball 0 R))}
    IsClosed Z ∧ Z.Nonempty ∧ IsFiniteMeasure μ ∧ μ Set.univ = 1 ∧
      (∀ t ∈ natZeroInterval,
        HypH2 μ (prop54Kernel t) Z ∧ HypH3 μ (prop54Kernel t) Z (κ t) ∧ MapsTo (F t) U U) ∧
      BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) ∧
      R = 1 ∧ 0 < R ∧
      (∀ t ∈ natZeroInterval, nonautFibre 𝒜_open t = {0}) ∧
      (∃ u₁ ∈ U, ∀ s : ℕ, genSol F s 0 u₁ = u₁ ∧ genSol F s 0 u₁ ∉ nonautFibre 𝒜_open s) ∧
      ¬ IsForwardAbsorbing natZeroInterval U F 𝒜_open := by
  intro Ω μ Z κ U F R 𝒜_open
  have : IsProbabilityMeasure μ₀ := ⟨μ₀_univ⟩
  have hx₀ : Ω₀ := ⟨0, le_rfl, zero_le_one⟩
  have : Nonempty Ω₀ := ⟨hx₀⟩
  have hZ_cl : IsClosed Z :=
    (isClosed_singleton.union isClosed_Icc).preimage (EuclideanSpace.proj 0).continuous
  have hZ_ne : Z.Nonempty := ⟨0, Or.inl (by simp)⟩
  have hk_clm : ∀ t, prop54Kernel t = fun _ _ z ↦ euc1CLM (min (z 0) 1) := fun _ ↦ by
    ext x y z i; simp [prop54Kernel, euc1CLM_eq_single]
  have hH2 : ∀ t, HypH2 μ₀ (prop54Kernel t) Z := fun t ↦ hypH2_iff.mpr
    ⟨fun _ _ _ ↦ measurable_const, Filter.Eventually.of_forall fun _ _ ↦ by
        rw [hk_clm t]
        exact (euc1CLM.continuous.comp ((EuclideanSpace.proj 0).continuous.min
          continuous_const)).continuousOn,
      fun r _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
        rcases (Z ∩ Metric.closedBall 0 r).eq_empty_or_nonempty with h | h
        · simpa [prop54Kernel, h] using hε
        · simpa [prop54Kernel, h.image_const] using hε⟩⟩
  have hκ_int : ∀ t : ℤ, ∀ x : Ω₀, ∫ y : Ω₀, κ t x y ∂μ₀ = 1 := fun _ _ ↦ by
    simp [κ, integral_const]
  have hρ_eq : ∀ t : ℤ, urysohnBound μ₀ (κ t) = 1 := fun t ↦ by
    simp only [urysohnBound_def, hκ_int t, ciSup_const]
  have hH3 : ∀ t, HypH3 μ₀ (prop54Kernel t) Z (κ t) := fun t ↦ hypH3_iff.mpr
    ⟨fun _ _ ↦ zero_le_one, fun _ ↦ integrable_const 1,
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hκ_int t x).le⟩,
      Filter.Eventually.of_forall fun _ _ z hz ↦ by
        rw [hk_clm t, norm_euc1CLM]
        rcases hz with hz0 | ⟨hz1, _⟩
        · simp [hz0, κ]
        · rw [min_eq_right hz1]; simp [κ]⟩
  have hbdd_ρ : BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hρ_eq t.1).le⟩
  have : Nonempty natZeroInterval := ⟨⟨0, by simp⟩⟩
  have hR_eq : R = 1 := by
    change (⨆ t : natZeroInterval, urysohnBound μ₀ (κ t.1)) = 1
    simp only [hρ_eq, ciSup_const]
  have h0_mem_U : (0 : C(Ω₀, EucSpace 1)) ∈ U := mem_ideStateSet_iff.mpr fun _ ↦ Or.inl rfl
  let u₁ : C(Ω₀, EucSpace 1) := scalarConstMap 1
  have hu₁_eval : ∀ x : Ω₀, u₁ x 0 = 1 := fun _ ↦ by
    simp [u₁, scalarConstMap, euc1CLM_eq_single]
  have hu₁_Icc : ∀ x : Ω₀, u₁ x 0 ∈ Set.Icc (1 : ℝ) 2 := fun x ↦ by
    rw [hu₁_eval x]; norm_num
  have hu₁_mem_U : u₁ ∈ U := mem_ideStateSet_iff.mpr fun x ↦ Or.inr (hu₁_Icc x)
  have hu_dichot : ∀ u ∈ U, (∀ y : Ω₀, u y 0 = 0) ∨ (∀ y : Ω₀, u y 0 ∈ Set.Icc (1 : ℝ) 2) := by
    intro u hu; rw [mem_ideStateSet_iff] at hu
    by_contra! hboth; rcases hboth with ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩
    have hy₁_in : u y₁ 0 ∈ Set.Icc (1 : ℝ) 2 := (hu y₁).resolve_left hy₁
    have hy₀_eq : u y₀ 0 = 0 := (hu y₀).resolve_right hy₀
    let clamp : ℝ → Ω₀ := fun θ ↦
      ⟨max 0 (min 1 θ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have hy₀_cl : clamp y₀.1 = y₀ := by
      ext; dsimp [clamp]; rw [min_eq_right y₀.2.2, max_eq_right y₀.2.1]
    have hy₁_cl : clamp y₁.1 = y₁ := by
      ext; dsimp [clamp]; rw [min_eq_right y₁.2.2, max_eq_right y₁.2.1]
    let g : ℝ → ℝ := fun θ ↦ u (clamp θ) 0
    have hg_cont : Continuous g :=
      ((EuclideanSpace.proj 0).continuous.comp u.continuous).comp hclamp_cont
    have hmid : (1 / 2 : ℝ) ∈ Set.Icc (g y₀.1) (g y₁.1) := by
      dsimp [g]; rw [hy₀_cl, hy₁_cl, hy₀_eq]; exact ⟨by norm_num, by linarith [hy₁_in.1]⟩
    obtain ⟨θ, -, hθ⟩ := isPreconnected_univ.intermediate_value trivial trivial
      hg_cont.continuousOn hmid
    rcases hu (clamp θ) with h0 | ⟨h1, _⟩ <;> linarith [show u (clamp θ) 0 = 1 / 2 from hθ]
  have hF_zero : ∀ t, F t 0 = 0 := fun t ↦ by
    ext x i; have h := urysohnOp_apply_of_mem (hH2 t) (hH3 t) h0_mem_U x
    dsimp [F] at *; rw [h]; simp [prop54Kernel]
  have hF_u₁ : ∀ t, ∀ u ∈ U, (∀ y : Ω₀, u y 0 ∈ Set.Icc (1 : ℝ) 2) → F t u = u₁ :=
    fun t u hu hge ↦ by
      ext x i
      have h := urysohnOp_apply_of_mem (hH2 t) (hH3 t) hu x
      have hint : (∫ y : Ω₀, prop54Kernel t x y (u y) ∂μ₀) = euc1CLM 1 := by
        have hconst : (fun y : Ω₀ ↦ prop54Kernel t x y (u y)) = fun _ ↦ euc1CLM 1 := by
          ext y j; rw [hk_clm t]; simp [min_eq_right (hge y).1]
        rw [hconst, integral_const, μ₀_real_univ, one_smul]
      dsimp [F, u₁, scalarConstMap] at *; rw [h, hint]; rfl
  have hMaps : ∀ t, MapsTo (F t) U U := fun t u hu ↦ by
    rcases hu_dichot u hu with h0 | h1
    · have hu0 : u = 0 := by ext y i; rw [Fin.eq_zero i]; exact h0 y
      rw [hu0, hF_zero t]; exact h0_mem_U
    · rw [hF_u₁ t u hu h1]; exact hu₁_mem_U
  have hBall_eq : U ∩ Metric.ball 0 R = {0} := by
    ext u; simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, hR_eq, mem_singleton_iff]
    refine ⟨fun ⟨huU, hlt⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨h0_mem_U, by simp⟩⟩
    rcases hu_dichot u huU with h0 | h1
    · ext y i; rw [Fin.eq_zero i]; exact h0 y
    · have hge1 : (1 : ℝ) ≤ ‖u‖ := (h1 hx₀).1.trans
        ((le_abs_self _).trans ((norm_euc1_eq_abs (u hx₀)).symm.trans_le
          (ContinuousMap.norm_coe_le_norm u hx₀)))
      linarith
  have hFibre_open : ∀ t ∈ natZeroInterval, nonautFibre 𝒜_open t = {0} := fun t ht ↦ by
    ext u; rw [mem_nonautFibre_iff, mem_singleton_iff]
    change ((t ∈ natZeroInterval ∧ u ∈ U) ∧
      u ∈ closure (F (ideStepIndex natZeroInterval t) '' (U ∩ Metric.ball 0 R))) ↔ u = 0
    rw [hBall_eq, image_singleton, hF_zero, closure_singleton, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ht, h ▸ h0_mem_U⟩, h⟩⟩
  have hu₁_ne_zero : u₁ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₁ - 0‖ = 1 := by
      rw [← scalarConstMap_zero, norm_scalarConstMap_sub]; norm_num
    rw [h0, sub_self, norm_zero] at hnorm; norm_num at hnorm
  have hOrb_u₁ : ∀ s : ℕ, genSol F s 0 u₁ = u₁ := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.cast_succ, genSol_succ_of_le F (Nat.cast_nonneg s), ih]
      exact hF_u₁ s u₁ hu₁_mem_U hu₁_Icc
  refine ⟨hZ_cl, hZ_ne, inferInstance, μ₀_univ, fun t _ ↦ ⟨hH2 t, hH3 t, hMaps t⟩, hbdd_ρ,
    hR_eq, hR_eq ▸ zero_lt_one, hFibre_open,
    ⟨u₁, hu₁_mem_U, fun s ↦ ⟨hOrb_u₁ s, ?_⟩⟩, fun hAbs ↦ ?_⟩
  · rw [hOrb_u₁ s, hFibre_open s (mem_natZeroInterval_iff.mpr (Nat.cast_nonneg s)),
      mem_singleton_iff]
    exact hu₁_ne_zero
  · let ℬ : Set (ℤ × C(Ω₀, EucSpace 1)) := natZeroInterval ×ˢ {u₁}
    have hℬ_sub : ℬ ⊆ natZeroInterval ×ˢ U :=
      prod_mono_right (singleton_subset_iff.mpr hu₁_mem_U)
    have hℬ_bdd : IsBoundedNonaut natZeroInterval ℬ := isBoundedNonaut_iff.mpr
      ⟨2, 0, by norm_num, fun t ht u hu ↦ by
        rw [nonautFibre_prod ht, mem_singleton_iff] at hu; subst hu
        rw [Metric.mem_ball, dist_eq_norm, ← scalarConstMap_zero, norm_scalarConstMap_sub]
        norm_num⟩
    obtain ⟨S, _, hS⟩ := (isForwardAbsorbing_iff.mp hAbs).2.2 0 (by simp) ℬ hℬ_sub hℬ_bdd
    have hmem : u₁ ∈ nonautFibre 𝒜_open (0 + S) :=
      hS S le_rfl ⟨u₁, by simp [ℬ], by rw [zero_add]; exact hOrb_u₁ S⟩
    rw [zero_add, hFibre_open S (mem_natZeroInterval_iff.mpr (Nat.cast_nonneg S)),
      mem_singleton_iff] at hmem
    exact hu₁_ne_zero hmem

private lemma scalarKernel_props {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ_maps : MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1))
    (hφ_lip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |φ a - φ b| ≤ L * |a - b|) :
    let k : Ω₀ → Ω₀ → EucSpace 1 → EucSpace 1 := fun _ _ z ↦
      EuclideanSpace.single (0 : Fin 1) (φ (z 0))
    let κ : Ω₀ → Ω₀ → ℝ := fun _ _ ↦ 1
    let lam : Ω₀ → Ω₀ → ℝ := fun _ _ ↦ L
    HypH2 μ₀ k Z₀ ∧ HypH3 μ₀ k Z₀ κ ∧ urysohnBound μ₀ κ = 1 ∧
      (∀ r : ℝ, HypH4At μ₀ k Z₀ r lam) ∧ urysohnBound μ₀ lam = L ∧
      (∀ u ∈ ideStateSet Ω₀ Z₀, ∃ c ∈ Set.Icc (0 : ℝ) 1,
        urysohnOp μ₀ k Z₀ u = scalarConstMap c ∧ c = ∫ y : Ω₀, φ (u y 0) ∂μ₀) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 1,
        urysohnOp μ₀ k Z₀ (scalarConstMap c) = scalarConstMap (φ c)) := by
  intro k κ lam
  have : IsProbabilityMeasure μ₀ := ⟨μ₀_univ⟩
  have : Nonempty Ω₀ := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hk_clm : k = fun _ _ z ↦ euc1CLM (φ (z 0)) := by ext x y z i; rw [euc1CLM_eq_single]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]; intro a ha ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun b hb hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiv : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hne : L + 1 ≠ 0 := by linarith
    calc |φ b - φ a| ≤ L * |b - a| := hφ_lip b hb a ha
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
      _ = (L / (L + 1)) * ε := by field_simp
      _ < 1 * ε := mul_lt_mul_of_pos_right hdiv hε
      _ = ε := one_mul _
  have hH2 : HypH2 μ₀ k Z₀ := hypH2_iff.mpr
    ⟨fun _ _ _ ↦ measurable_const, Filter.Eventually.of_forall fun _ _ ↦ by
        rw [hk_clm]; exact euc1CLM.continuous.comp_continuousOn
          (hφ_cont.comp (EuclideanSpace.proj 0).continuous.continuousOn fun _ hz ↦ hz),
      fun r _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
        rcases (Z₀ ∩ Metric.closedBall 0 r).eq_empty_or_nonempty with h | h
        · simpa [k, h] using hε
        · simpa [k, h.image_const] using hε⟩⟩
  have hκ_int : ∀ x : Ω₀, ∫ y : Ω₀, κ x y ∂μ₀ = 1 := fun _ ↦ by simp [κ, integral_const]
  have hlam_int : ∀ x : Ω₀, ∫ y : Ω₀, lam x y ∂μ₀ = L := fun _ ↦ by simp [lam, integral_const]
  have hH3 : HypH3 μ₀ k Z₀ κ := hypH3_iff.mpr
    ⟨fun _ _ ↦ zero_le_one, fun _ ↦ integrable_const 1,
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hκ_int x).le⟩,
      Filter.Eventually.of_forall fun _ _ z hz ↦ by
        rw [hk_clm, norm_euc1CLM, abs_of_nonneg (hφ_maps hz).1]; exact (hφ_maps hz).2⟩
  have hH4 : ∀ r : ℝ, HypH4At μ₀ k Z₀ r lam := fun _ ↦ hypH4At_iff.mpr
    ⟨fun _ _ ↦ hL, fun _ ↦ integrable_const L, ⟨L, by rintro _ ⟨x, rfl⟩; exact (hlam_int x).le⟩,
      Filter.Eventually.of_forall fun _ _ z hz z' hz' ↦ by
        rw [hk_clm, ← map_sub, norm_euc1CLM, norm_euc1_eq_abs]
        simpa [lam] using hφ_lip _ hz.1 _ hz'.1⟩
  have hEval : ∀ u ∈ ideStateSet Ω₀ Z₀, ∃ c ∈ Set.Icc (0 : ℝ) 1,
      urysohnOp μ₀ k Z₀ u = scalarConstMap c ∧ c = ∫ y : Ω₀, φ (u y 0) ∂μ₀ := by
    intro u hu; rw [mem_ideStateSet_iff] at hu
    have hcomp_cont : Continuous (fun y : Ω₀ ↦ φ (u y 0)) :=
      hφ_cont.comp_continuous ((EuclideanSpace.proj 0).continuous.comp u.continuous) fun y ↦ hu y
    have hint : Integrable (fun y : Ω₀ ↦ φ (u y 0)) μ₀ :=
      (integrable_const (1 : ℝ)).mono' hcomp_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hφ_maps (hu y)).1]; exact (hφ_maps (hu y)).2)
    let c : ℝ := ∫ y : Ω₀, φ (u y 0) ∂μ₀
    have hc1 : c ≤ 1 :=
      (integral_mono hint (integrable_const 1) fun y ↦ (hφ_maps (hu y)).2).trans_eq
        (by simp [integral_const])
    refine ⟨c, ⟨integral_nonneg fun y ↦ (hφ_maps (hu y)).1, hc1⟩, ?_, rfl⟩
    ext x i
    have h1 := congrArg (fun v : EucSpace 1 ↦ v i)
      (urysohnOp_apply_of_mem hH2 hH3 (mem_ideStateSet_iff.mpr hu) x)
    have hcomm : (∫ y : Ω₀, k x y (u y) ∂μ₀) = euc1CLM c := by
      rw [hk_clm]; exact euc1CLM.integral_comp_comm hint
    rw [h1, hcomm]; rfl
  refine ⟨hH2, hH3, by simp only [urysohnBound_def, hκ_int, ciSup_const], hH4,
    by simp only [urysohnBound_def, hlam_int, ciSup_const], hEval, fun c hc ↦ ?_⟩
  rcases hEval (scalarConstMap c) (scalarConstMap_mem_iff.mpr hc) with ⟨d, _, hd_eq, hd_val⟩
  rw [hd_eq]; congr 1
  simpa [scalarConstMap, euc1CLM, integral_const, μ₀_real_univ] using hd_val

/-- Kernel $k_t(x, y, z) = \min(1, z_0 + 1/2)\,e_0$ at $t = 4^m - 1$ ($m \ge 2$) and $0$
otherwise. -/
noncomputable def thm55aKernel :
    ℤ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → EucSpace 1 → EucSpace 1 := fun t _ _ z ↦
  let := Classical.propDecidable
  if ∃ m : ℕ, 2 ≤ m ∧ t = (4 : ℤ) ^ m - 1 then
    EuclideanSpace.single (0 : Fin 1) (min 1 (z 0 + 1 / 2))
  else 0

lemma thm55aKernel_def : thm55aKernel = fun t _ _ z ↦
    let := Classical.propDecidable
    if ∃ m : ℕ, 2 ≤ m ∧ t = (4 : ℤ) ^ m - 1 then
      EuclideanSpace.single (0 : Fin 1) (min 1 (z 0 + 1 / 2))
    else 0 := by rfl

/-- Urysohn IDE counterexample on $\Omega = [0, 1]$ with Lebesgue measure where $1$-Lipschitz
kernels and compact $K$ satisfy all hypotheses, yet $\omega_{\mathcal{A}}^+ = \{0, 1/2\}$ is not
asymptotically positively invariant. -/
theorem thm55a_ide_counterexample :
    let Ω := Set.Icc (0 : ℝ) 1
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | z 0 ∈ Set.Icc (0 : ℝ) 1}
    let κ : ℤ → Ω → Ω → ℝ := fun _ _ _ ↦ 1
    let U := ideStateSet Ω Z
    let F := fun t ↦ urysohnOp μ (thm55aKernel t) Z
    let 𝒜 := urysohnAbsorbingSet natZeroInterval μ thm55aKernel Z κ
    let K := urysohnUnionTarget natZeroInterval μ thm55aKernel Z κ
    IsClosed Z ∧ Z.Nonempty ∧
      (∀ t ∈ natZeroInterval, HypH2 μ (thm55aKernel t) Z ∧ HypH3 μ (thm55aKernel t) Z (κ t) ∧
        HypH4 μ (thm55aKernel t) Z ∧ MapsTo (F t) U U) ∧
      BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) ∧
      IsCompact K ∧
      ¬ IsAsymptoticallyPosInvariant natZeroInterval F
        (forwardOmegaPlus natZeroInterval F 𝒜) := by
  classical
  intro Ω μ Z κ U F 𝒜 K
  let φ : ℤ → ℝ → ℝ := fun t c ↦
    if ∃ m : ℕ, 2 ≤ m ∧ t = (4 : ℤ) ^ m - 1 then min 1 (c + 1 / 2) else 0
  have hk_eq : ∀ t, thm55aKernel t = fun _ _ z ↦
      EuclideanSpace.single (0 : Fin 1) (φ t (z 0)) := fun t ↦ by
    ext x y z i; by_cases h : ∃ m : ℕ, 2 ≤ m ∧ t = (4 : ℤ) ^ m - 1 <;> simp [thm55aKernel, φ, h]
  have hprops : ∀ t, _ := fun t ↦ scalarKernel_props (φ := φ t) (L := 1) zero_le_one
    (fun c hc ↦ by dsimp [φ]; split_ifs <;> [exact ⟨le_min zero_le_one (by linarith [hc.1]),
      min_le_left _ _⟩; exact ⟨le_rfl, zero_le_one⟩])
    (fun a _ b _ ↦ by
      dsimp [φ]; split_ifs
      · rw [one_mul]
        have h1 := abs_min_sub_min_le_max (1 : ℝ) (a + 1 / 2) 1 (b + 1 / 2)
        refine h1.trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        exact le_of_eq (by ring_nf)
      · simp)
  have hMaps : ∀ t, MapsTo (F t) U U := fun t u hu ↦ by
    change urysohnOp μ (thm55aKernel t) Z u ∈ U; rw [hk_eq t]
    rcases (hprops t).2.2.2.2.2.1 u hu with ⟨c, hc, heq, _⟩
    exact heq ▸ scalarConstMap_mem_iff.mpr hc
  have hbdd_ρ : BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hprops t.1).2.2.1.le⟩
  have hZ_ne : Z.Nonempty := ⟨0, ⟨by simp, by simp⟩⟩
  have hK_comp : IsCompact K := by
    have hIcc : IsCompact (scalarConstMap '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image continuous_scalarConstMap
    have hK_cl : IsClosed K := by
      dsimp only [K]; rw [urysohnUnionTarget_def]; exact isClosed_closure
    refine hIcc.of_isClosed_subset hK_cl ?_
    dsimp only [K]; rw [urysohnUnionTarget_def]
    refine closure_minimal (iUnion₂_subset fun t _ ↦ ?_) hIcc.isClosed
    rintro _ ⟨u, hu, rfl⟩; dsimp [F]; rw [hk_eq t]
    rcases (hprops t).2.2.2.2.2.1 u hu.1 with ⟨c, hc, heq, _⟩; exact ⟨c, hc, heq.symm⟩
  have hno_adj : ∀ m : ℕ, 2 ≤ m → ¬ ∃ j : ℕ, 2 ≤ j ∧ (4 : ℤ) ^ m - 2 = (4 : ℤ) ^ j - 1 := by
    rintro m hm ⟨j, hj, heq⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have h4m : 4 ∣ (4 : ℤ) ^ (m' + 2) := ⟨(4 : ℤ) ^ (m' + 1), by ring⟩
    have h4j : 4 ∣ (4 : ℤ) ^ (j' + 2) := ⟨(4 : ℤ) ^ (j' + 1), by ring⟩
    omega
  have hOrb_eq : ∀ τ ∈ natZeroInterval, ∀ s : ℕ, 2 ≤ s → ∀ u ∈ nonautFibre 𝒜 τ,
      genSol F (τ + s) τ u =
        if ∃ m : ℕ, 2 ≤ m ∧ τ + ((s - 1 : ℕ) : ℤ) = (4 : ℤ) ^ m - 1 then
          scalarConstMap (1 / 2) else 0 := by
    intro τ hτ s hs u hu
    have hts2 := isDiscreteInterval_natZeroInterval.add_nat_mem isUnboundedAbove_natZeroInterval
      hτ (s - 2)
    have hu_mem := mem_nonautFibre_iff.mp hu
    dsimp only [𝒜] at hu_mem; rw [urysohnAbsorbingSet_def] at hu_mem
    have hw2 := genSol_mem isDiscreteInterval_natZeroInterval (fun t _ ↦ hMaps t) hτ hts2
      (by omega) hu_mem.1.2
    have hw1 : genSol F (τ + (s - 1 : ℕ)) τ u =
        F (τ + (s - 2 : ℕ)) (genSol F (τ + (s - 2 : ℕ)) τ u) := by
      rw [show τ + ((s - 1 : ℕ) : ℤ) = (τ + ((s - 2 : ℕ) : ℤ)) + 1 by omega,
        genSol_succ_of_le F (by omega)]
    rw [show τ + (s : ℤ) = (τ + ((s - 1 : ℕ) : ℤ)) + 1 by omega,
      genSol_succ_of_le F (by omega)]
    split_ifs with hm
    · rcases hm with ⟨m, hm2, hm_eq⟩
      have hφ_prev : φ (τ + (s - 2 : ℕ)) = fun _ ↦ 0 := by
        ext c; simp [φ, show τ + ((s - 2 : ℕ) : ℤ) = (4 : ℤ) ^ m - 2 by omega, hno_adj m hm2]
      have hw1_zero : genSol F (τ + (s - 1 : ℕ)) τ u = scalarConstMap 0 := by
        rw [hw1]; dsimp [F]; rw [hk_eq]
        rcases (hprops _).2.2.2.2.2.1 _ hw2 with ⟨c, _, heq, hc_val⟩
        rw [heq, hc_val, hφ_prev]; simp
      rw [hw1_zero]; change urysohnOp μ₀ _ Z₀ (scalarConstMap 0) = _
      rw [hk_eq, (hprops (τ + (s - 1 : ℕ))).2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩]
      have hex : ∃ j : ℕ, 2 ≤ j ∧ τ + ((s - 1 : ℕ) : ℤ) = (4 : ℤ) ^ j - 1 := ⟨m, hm2, hm_eq⟩
      simp only [φ, hex, ite_true, zero_add]
      rw [min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    · change urysohnOp μ₀ _ Z₀ _ = 0; rw [hk_eq]
      rcases (hprops (τ + (s - 1 : ℕ))).2.2.2.2.2.1 _ (hw1 ▸ hMaps _ hw2) with ⟨c, _, heq, hc_val⟩
      have hφ0 : φ (τ + (s - 1 : ℕ)) = fun _ ↦ 0 := by ext; simp [φ, hm]
      rw [heq, hc_val, hφ0]; simp [scalarConstMap_zero]
  have hOm_sub : forwardOmegaPlus natZeroInterval F 𝒜 ⊆ {0, scalarConstMap (1 / 2)} := by
    have hcl : IsClosed ({0, scalarConstMap (1 / 2)} : Set C(Ω, EucSpace 1)) :=
      (Set.finite_singleton _ |>.insert _).isClosed
    rw [forwardOmegaPlus_def]
    refine closure_minimal (iUnion₂_subset fun τ hτ v hv ↦ ?_) hcl
    rw [forwardFibreLimitSet_def, mem_iInter] at hv
    refine closure_minimal (iUnion₂_subset fun s hs ↦ ?_) hcl (hv 2)
    rintro _ ⟨u, hu, rfl⟩; rw [hOrb_eq τ hτ s hs u hu]; split_ifs <;> simp
  have hhalf_mem : scalarConstMap (1 / 2) ∈ forwardOmegaPlus natZeroInterval F 𝒜 := by
    have h0_mem : (0 : ℤ) ∈ natZeroInterval := by simp
    obtain ⟨u₀, hu₀⟩ := (isFibreNonempty_iff.mp (isFibreNonempty_urysohnAbsorbingSet
      isDiscreteInterval_natZeroInterval hZ_ne
      (fun t _ ↦ hk_eq t ▸ (hprops t).1) (fun t _ ↦ hk_eq t ▸ (hprops t).2.1)
      hbdd_ρ (fun t _ ↦ hMaps t))) 0 h0_mem
    have hs_tend : Tendsto (fun k : ℕ ↦ 4 ^ (k + 2)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans ((Nat.le_add_right k 2).trans
        (Nat.lt_pow_self (a := 4) (by norm_num)).le)⟩
    refine forwardFibreLimitSet_subset_forwardOmegaPlus F 𝒜 h0_mem
      (mem_forwardFibreLimitSet_iff_seq.mpr ⟨fun k ↦ 4 ^ (k + 2), fun _ ↦ u₀, hs_tend,
        fun _ ↦ hu₀, tendsto_const_nhds.congr fun k ↦ ?_⟩)
    have hs2 : 2 ≤ 4 ^ (k + 2) := (by norm_num : 2 ≤ 4 ^ 2).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hOrb_eq 0 h0_mem (4 ^ (k + 2)) hs2 u₀ hu₀]
    have h1le : 1 ≤ 4 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    have hex : ∃ m : ℕ, 2 ≤ m ∧ (0 : ℤ) + ((4 ^ (k + 2) - 1 : ℕ) : ℤ) = (4 : ℤ) ^ m - 1 :=
      ⟨k + 2, by omega, by zify [h1le]; ring⟩
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hex h).symm
  refine ⟨isClosed_Z₀, hZ_ne, fun t _ ↦ ⟨hk_eq t ▸ (hprops t).1,
    hk_eq t ▸ (hprops t).2.1, hypH4_iff.mpr fun r _ ↦ ⟨_, hk_eq t ▸ (hprops t).2.2.2.1 r⟩,
    hMaps t⟩, hbdd_ρ, hK_comp, fun hApi ↦ ?_⟩
  rw [isAsymptoticallyPosInvariant_iff] at hApi
  obtain ⟨T, _, _, _, hT_prop⟩ := hApi (fun n : ℕ ↦ 1 / ((n : ℝ) + 4))
    (fun a b hab ↦ one_div_lt_one_div_of_lt (by positivity) (by gcongr)) (fun _ ↦ by positivity)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n ↦ by
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]; ring)
  let m : ℕ := max 2 ((T 0).toNat + 2)
  let τ : ℤ := (4 : ℤ) ^ m - 1
  have h4m : (m : ℤ) + 1 ≤ (4 : ℤ) ^ m :=
    mod_cast (Nat.lt_pow_self (a := 4) (by norm_num) (n := m))
  have hT_le : T 0 ≤ τ := by have := le_max_right 2 ((T 0).toNat + 2); dsimp [τ, m] at *; omega
  have hstep1 : genSol F (τ + (1 : ℕ)) τ (scalarConstMap (1 / 2)) = scalarConstMap 1 := by
    rw [show τ + ((1 : ℕ) : ℤ) = τ + 1 by norm_num, genSol_succ_of_le F le_rfl, genSol_self]
    change urysohnOp μ₀ _ Z₀ (scalarConstMap (1 / 2)) = _; rw [hk_eq]
    rw [(hprops τ).2.2.2.2.2.2 (1 / 2) (by norm_num)]
    have hex : ∃ j : ℕ, 2 ≤ j ∧ τ = (4 : ℤ) ^ j - 1 := ⟨m, le_max_left _ _, rfl⟩
    simp only [φ, hex, ite_true]; congr 1; norm_num
  have hthick := hT_prop 0 τ (mem_natZeroInterval_iff.mpr (by dsimp [τ]; omega)) hT_le 1
    ⟨scalarConstMap (1 / 2), hhalf_mem, hstep1⟩
  rcases Metric.mem_thickening_iff.mp hthick with ⟨w, hw, hdw⟩
  rcases hOm_sub hw with rfl | rfl
  · rw [← scalarConstMap_zero, dist_eq_norm, norm_scalarConstMap_sub] at hdw; norm_num at hdw
  · rw [dist_eq_norm, norm_scalarConstMap_sub] at hdw; norm_num at hdw

/-- Kernel $k_t(x, y, z) = \max(1 - 2^{t+1} z_0, 2^{-(t+1)})\,e_0$. -/
noncomputable def thm55bKernel :
    ℤ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → EucSpace 1 → EucSpace 1 := fun t _ _ z ↦
  EuclideanSpace.single (0 : Fin 1)
    (max (1 - (2 : ℝ) ^ (t.toNat + 1) * z 0) ((2 : ℝ)⁻¹ ^ (t.toNat + 1)))

lemma thm55bKernel_def : thm55bKernel = fun t _ _ z ↦
    EuclideanSpace.single (0 : Fin 1)
      (max (1 - (2 : ℝ) ^ (t.toNat + 1) * z 0) ((2 : ℝ)⁻¹ ^ (t.toNat + 1))) := by rfl

/-- Urysohn IDE counterexample on $\Omega = [0, 1]$ with Lebesgue measure where all hypotheses and
every pointwise-in-$\tau$ finite-horizon Lipschitz product bound hold, yet $\omega_{\mathcal{A}}^+
= \{0\}$ is not asymptotically negatively invariant. -/
theorem thm55b_ide_counterexample :
    let Ω := Set.Icc (0 : ℝ) 1
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | z 0 ∈ Set.Icc (0 : ℝ) 1}
    let κ : ℤ → Ω → Ω → ℝ := fun _ _ _ ↦ 1
    let lam : ℤ → Ω → Ω → ℝ := fun t _ _ ↦ (2 : ℝ) ^ (t.toNat + 1)
    let U := ideStateSet Ω Z
    let F := fun t ↦ urysohnOp μ (thm55bKernel t) Z
    let 𝒜 := urysohnAbsorbingSet natZeroInterval μ thm55bKernel Z κ
    let K := urysohnUnionTarget natZeroInterval μ thm55bKernel Z κ
    IsClosed Z ∧ Z.Nonempty ∧
      (∀ t ∈ natZeroInterval, HypH2 μ (thm55bKernel t) Z ∧ HypH3 μ (thm55bKernel t) Z (κ t) ∧
        (∀ r : ℝ, HypH4At μ (thm55bKernel t) Z r (lam t)) ∧ MapsTo (F t) U U) ∧
      BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) ∧
      IsCompact K ∧
      (∀ τ ∈ natZeroInterval, ∀ T : ℕ, BddAbove {p : ℝ | ∃ t ∈ natZeroInterval,
        τ ≤ t ∧ t ≤ τ + T ∧ ∃ x : Ω, p = ∏ s ∈ Finset.Ico τ t, ∫ y, lam s x y ∂μ}) ∧
      forwardOmegaPlus natZeroInterval F 𝒜 = {0} ∧
      ¬ IsAsymptoticallyNegInvariant natZeroInterval F
        (forwardOmegaPlus natZeroInterval F 𝒜) := by
  intro Ω μ Z κ lam U F 𝒜 K
  have : IsProbabilityMeasure μ₀ := ⟨μ₀_univ⟩
  have hZ_ne : Z.Nonempty := ⟨0, ⟨by simp, by simp⟩⟩
  let φ : ℤ → ℝ → ℝ := fun t c ↦
    max (1 - (2 : ℝ) ^ (t.toNat + 1) * c) ((2 : ℝ)⁻¹ ^ (t.toNat + 1))
  have hprops : ∀ t, _ := fun t ↦ scalarKernel_props (φ := φ t)
    (L := (2 : ℝ) ^ (t.toNat + 1)) (by positivity)
    (fun c hc ↦ ⟨le_max_of_le_right (by positivity),
      max_le (by nlinarith [hc.1, show (0 : ℝ) ≤ (2 : ℝ) ^ (t.toNat + 1) by positivity])
        (pow_le_one₀ (by norm_num) (by norm_num))⟩)
    (fun a _ b _ ↦ by
      dsimp [φ]
      refine (abs_max_sub_max_le_max (1 - (2 : ℝ) ^ (t.toNat + 1) * a)
        ((2 : ℝ)⁻¹ ^ (t.toNat + 1)) (1 - (2 : ℝ) ^ (t.toNat + 1) * b)
        ((2 : ℝ)⁻¹ ^ (t.toNat + 1))).trans ?_
      rw [show (2 : ℝ)⁻¹ ^ (t.toNat + 1) - (2 : ℝ)⁻¹ ^ (t.toNat + 1) = 0 from sub_self _,
        abs_zero, max_eq_left (abs_nonneg _)]
      exact le_of_eq (by
        rw [show (1 - (2 : ℝ) ^ (t.toNat + 1) * a) - (1 - (2 : ℝ) ^ (t.toNat + 1) * b) =
          -((2 : ℝ) ^ (t.toNat + 1) * (a - b)) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by positivity)]))
  have hk_eq : ∀ t, thm55bKernel t = fun _ _ z ↦
      EuclideanSpace.single (0 : Fin 1) (φ t (z 0)) := fun _ ↦ rfl
  have hMaps : ∀ t, MapsTo (F t) U U := fun t u hu ↦ by
    change urysohnOp μ₀ _ Z₀ u ∈ U; rw [hk_eq t]
    rcases (hprops t).2.2.2.2.2.1 u hu with ⟨c, hc, heq, _⟩
    exact heq ▸ scalarConstMap_mem_iff.mpr hc
  have hbdd_ρ : BddAbove (Set.range fun t : natZeroInterval ↦ urysohnBound μ (κ t.1)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hprops t.1).2.2.1.le⟩
  have hK_comp : IsCompact K := by
    have hIcc : IsCompact (scalarConstMap '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image continuous_scalarConstMap
    have hK_cl : IsClosed K := by
      dsimp only [K]; rw [urysohnUnionTarget_def]; exact isClosed_closure
    refine hIcc.of_isClosed_subset hK_cl ?_
    dsimp only [K]; rw [urysohnUnionTarget_def]
    refine closure_minimal (iUnion₂_subset fun t _ ↦ ?_) hIcc.isClosed
    rintro _ ⟨u, hu, rfl⟩; dsimp [F]; rw [hk_eq t]
    rcases (hprops t).2.2.2.2.2.1 u hu.1 with ⟨c, hc, heq, _⟩; exact ⟨c, hc, heq.symm⟩
  have hPtProd : ∀ τ ∈ natZeroInterval, ∀ T : ℕ, BddAbove {p : ℝ | ∃ t ∈ natZeroInterval,
      τ ≤ t ∧ t ≤ τ + T ∧ ∃ x : Ω, p = ∏ s ∈ Finset.Ico τ t, ∫ y, lam s x y ∂μ} := by
    intro τ _ T
    refine ⟨((2 : ℝ) ^ ((τ + T).toNat + 1)) ^ T, ?_⟩
    rintro _ ⟨t, _, hτt, htT, x, rfl⟩
    have hs_int : ∀ s : ℤ, ∫ y : Ω, lam s x y ∂μ = (2 : ℝ) ^ (s.toNat + 1) := fun s ↦ by
      simp [lam, integral_const]
    simp only [hs_int]
    have hle1 : (∏ s ∈ Finset.Ico τ t, (2 : ℝ) ^ (s.toNat + 1)) ≤
        ∏ _ ∈ Finset.Ico τ t, (2 : ℝ) ^ ((τ + T).toNat + 1) := by
      gcongr with s hs
      · norm_num
      · have := (Finset.mem_Ico.mp hs).2; omega
    rw [Finset.prod_const] at hle1
    exact hle1.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
      (by rw [Int.card_Ico]; omega))
  have hFib_sub : ∀ τ ∈ natZeroInterval, ∀ u ∈ nonautFibre 𝒜 τ,
      ∃ c ∈ Set.Icc (0 : ℝ) 1, u = scalarConstMap c ∧
        (2 : ℝ)⁻¹ ^ ((ideStepIndex natZeroInterval τ).toNat + 1) ≤ c := by
    intro τ _ u hu
    have hu_mem := mem_nonautFibre_iff.mp hu
    dsimp only [𝒜] at hu_mem; rw [urysohnAbsorbingSet_def] at hu_mem
    let tIdx := ideStepIndex natZeroInterval τ
    have hcl_sub : closure (F tIdx ''
        (U ∩ Metric.closedBall 0 (⨆ s : natZeroInterval, urysohnBound μ (κ s.1)))) ⊆
        scalarConstMap '' Set.Icc ((2 : ℝ)⁻¹ ^ (tIdx.toNat + 1)) 1 := by
      refine closure_minimal ?_ (isCompact_Icc.image continuous_scalarConstMap).isClosed
      rintro _ ⟨v, hv, rfl⟩
      rcases (hprops tIdx).2.2.2.2.2.1 v hv.1 with ⟨c, hc, heq, hc_val⟩
      refine ⟨c, ⟨?_, hc.2⟩, heq.symm⟩
      have hcomp_cont : Continuous (fun y : Ω₀ ↦ φ (ideStepIndex natZeroInterval τ) (v y 0)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).max
          continuous_const).comp ((EuclideanSpace.proj 0).continuous.comp v.continuous)
      have hv_mem := mem_ideStateSet_iff.mp hv.1
      have hint : Integrable (fun y : Ω₀ ↦ φ (ideStepIndex natZeroInterval τ) (v y 0)) μ₀ :=
        (integrable_const (1 : ℝ)).mono' hcomp_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ by
            have hy := hv_mem y
            have h0 : 0 ≤ φ (ideStepIndex natZeroInterval τ) (v y 0) :=
              le_max_of_le_right (by positivity)
            have h1 : φ (ideStepIndex natZeroInterval τ) (v y 0) ≤ 1 := max_le
              (by nlinarith [hy.1, show (0 : ℝ) ≤ 2 ^ ((ideStepIndex natZeroInterval τ).toNat + 1)
                by positivity]) (pow_le_one₀ (by norm_num) (by norm_num))
            rw [Real.norm_of_nonneg h0]; exact h1)
      have h1 := integral_mono (integrable_const _) hint fun _ ↦ le_max_right _ _
      simpa [hc_val, integral_const] using h1
    rcases hcl_sub hu_mem.2 with ⟨c, hc, rfl⟩
    exact ⟨c, ⟨le_trans (by positivity) hc.1, hc.2⟩, rfl, hc.1⟩
  have hStep_eval : ∀ t : ℤ, 0 ≤ t → ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (2 : ℝ)⁻¹ ^ ((ideStepIndex natZeroInterval t).toNat + 1) ≤ c →
      F t (scalarConstMap c) = scalarConstMap ((2 : ℝ)⁻¹ ^ (t.toNat + 1)) := by
    intro t ht0 c hc hlow
    change urysohnOp μ₀ _ Z₀ (scalarConstMap c) = _; rw [hk_eq t]
    rw [(hprops t).2.2.2.2.2.2 c hc]; congr 1; dsimp [φ]
    refine max_eq_right ((le_trans ?_ (by positivity : (0 : ℝ) ≤ _)))
    have hprod_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t.toNat + 1) * c := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · have hidx0 : ideStepIndex natZeroInterval 0 = 0 := by
          rw [ideStepIndex_def]; classical simp [mem_natZeroInterval_iff]
        rw [hidx0] at hlow; norm_num at hlow ⊢; linarith
      · have hidx := ideStepIndex_of_lt (by simp : (0 : ℤ) ∈ natZeroInterval) hpos
        rw [hidx, show (t - 1).toNat + 1 = t.toNat by omega] at hlow
        have hcancel : (2 : ℝ) ^ t.toNat * (2 : ℝ)⁻¹ ^ t.toNat = 1 := by
          rw [← mul_pow]; norm_num
        have h2 : (2 : ℝ) ^ (t.toNat + 1) * (2 : ℝ)⁻¹ ^ t.toNat = 2 := by
          rw [pow_succ', mul_assoc, hcancel, mul_one]
        linarith [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 ^ (t.toNat + 1))]
    linarith
  have hOrb : ∀ τ ∈ natZeroInterval, ∀ s : ℕ, 1 ≤ s → ∀ u ∈ nonautFibre 𝒜 τ,
      genSol F (τ + s) τ u = scalarConstMap ((2 : ℝ)⁻¹ ^ (τ.toNat + s)) := by
    intro τ hτ s hs u hu
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 1 := ⟨s - 1, by omega⟩; clear hs
    induction m with
    | zero =>
      rcases hFib_sub τ hτ u hu with ⟨c, hc, rfl, hlow⟩
      rw [show τ + ((0 + 1 : ℕ) : ℤ) = τ + 1 by norm_num, genSol_succ_of_le F le_rfl, genSol_self]
      exact hStep_eval τ (mem_natZeroInterval_iff.mp hτ) c hc hlow
    | succ m ih =>
      rw [show τ + ((m + 1 + 1 : ℕ) : ℤ) = (τ + ((m + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
        genSol_succ_of_le F (by omega), ih]
      have ht_pos : 0 < τ + ((m + 1 : ℕ) : ℤ) := by have := mem_natZeroInterval_iff.mp hτ; omega
      have hidx := ideStepIndex_of_lt (by simp : (0 : ℤ) ∈ natZeroInterval) ht_pos
      have hc : (2 : ℝ)⁻¹ ^ (τ.toNat + (m + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hlow : (2 : ℝ)⁻¹ ^ ((ideStepIndex natZeroInterval (τ + ((m + 1 : ℕ) : ℤ))).toNat + 1) ≤
          (2 : ℝ)⁻¹ ^ (τ.toNat + (m + 1)) := by
        rw [hidx, show (τ + ((m + 1 : ℕ) : ℤ) - 1).toNat + 1 = τ.toNat + (m + 1) by
          have := mem_natZeroInterval_iff.mp hτ; omega]
      rw [hStep_eval _ ht_pos.le _ hc hlow,
        show (τ + ((m + 1 : ℕ) : ℤ)).toNat + 1 = τ.toNat + (m + 1 + 1) by
          have := mem_natZeroInterval_iff.mp hτ; omega]
  have hOmFibre : ∀ τ ∈ natZeroInterval, forwardFibreLimitSet F 𝒜 τ = {0} := by
    intro τ hτ
    have hlim : Tendsto (fun s : ℕ ↦ scalarConstMap ((2 : ℝ)⁻¹ ^ (τ.toNat + s)))
        atTop (𝓝 0) := by
      rw [← scalarConstMap_zero]; refine (continuous_scalarConstMap.tendsto 0).comp ?_
      simpa [pow_add, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).const_mul ((2 : ℝ)⁻¹ ^ τ.toNat)
    obtain ⟨u₀, hu₀⟩ := (isFibreNonempty_iff.mp (isFibreNonempty_urysohnAbsorbingSet
      isDiscreteInterval_natZeroInterval hZ_ne (fun t _ ↦ (hprops t).1)
      (fun t _ ↦ (hprops t).2.1) hbdd_ρ (fun t _ ↦ hMaps t))) τ hτ
    ext v; rw [mem_forwardFibreLimitSet_iff_seq]
    refine ⟨fun ⟨s, a, hs, ha, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs 1
      exact mem_singleton_iff.mpr (tendsto_nhds_unique hv ((hlim.comp hs).congr'
        (eventually_atTop.mpr ⟨N, fun n hn ↦ (hOrb τ hτ (s n) (hN n hn) (a n) (ha n)).symm⟩)))
    · rw [mem_singleton_iff.mp hv]
      exact ⟨fun n ↦ n + 1, fun _ ↦ u₀, tendsto_add_atTop_nat 1, fun _ ↦ hu₀,
        (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
          (hOrb τ hτ (n + 1) (by omega) u₀ hu₀).symm⟩
  have hOmPlus : forwardOmegaPlus natZeroInterval F 𝒜 = {0} := by
    rw [forwardOmegaPlus_def]
    have hU : (⋃ τ ∈ natZeroInterval, forwardFibreLimitSet F 𝒜 τ) = {0} := by
      ext v; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨τ, hτ, hv⟩ ↦ by rwa [hOmFibre τ hτ] at hv,
        fun hv ↦ ⟨0, by simp, by rwa [hOmFibre 0 (by simp)]⟩⟩
    rw [hU, closure_singleton]
  refine ⟨isClosed_Z₀, hZ_ne, fun t _ ↦ ⟨(hprops t).1, (hprops t).2.1,
    (hprops t).2.2.2.1, hMaps t⟩, hbdd_ρ, hK_comp, hPtProd, hOmPlus, fun hAni ↦ ?_⟩
  rw [hOmPlus, isAsymptoticallyNegInvariant_iff] at hAni
  obtain ⟨sStar, _, _, uStar, huStar, hdist⟩ :=
    hAni 0 rfl (1 / 2) (by norm_num) 1 zero_lt_one 0 (by simp)
  rw [mem_singleton_iff] at huStar; subst huStar
  let tStar : ℤ := 0 + sStar - (1 : ℕ)
  have heval1 : genSol F (0 + sStar) tStar 0 = scalarConstMap 1 := by
    rw [show (0 : ℤ) + sStar = tStar + 1 by dsimp [tStar]; omega, ← scalarConstMap_zero,
      genSol_succ_of_le F le_rfl, genSol_self]
    change urysohnOp μ₀ _ Z₀ (scalarConstMap 0) = _; rw [hk_eq tStar]
    rw [(hprops tStar).2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩]
    congr 1; dsimp [φ]; rw [mul_zero, sub_zero]
    exact max_eq_left (pow_le_one₀ (by norm_num) (by norm_num))
  change dist (genSol F (0 + sStar) tStar 0) 0 < 1 / 2 at hdist
  rw [heval1, ← scalarConstMap_zero, dist_eq_norm, norm_scalarConstMap_sub] at hdist
  norm_num at hdist

end Counterexamples

end Papers.arxiv_2205_05556

end
