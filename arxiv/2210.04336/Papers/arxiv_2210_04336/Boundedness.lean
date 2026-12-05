module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.TestFunctions

/-!
# Section 2: Boundedness of $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$

This module formalizes Theorems 2.5, 2.6, and 2.7 of Hassanlou, Abbasi, Kanani Arpatapeh, and
Nasresfahani,
*"Product-type operators between minimal Möbius invariant spaces and Zygmund type spaces"*
(`arXiv:2210.04336v1`), characterizing the boundedness of the generalized Stević–Sharma operator
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ for $m > 2$, $m = 2$, and $m = 1$, together
with joint hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2210_04336

open Complex Metric Set Filter Topology

noncomputable section

/-! ## Linearity and Operator-Norm Helpers for $T^m_{u,v,\varphi}$ -/

/-- Exact function equality `(genStevicSharmaCLM hT f : ℂ → ℂ) = genStevicSharmaFun m u v φ f`
on all of `ℂ` (both agree on `ball 0 1` and vanish outside `ball 0 1`). -/
theorem coe_genStevicSharmaCLM_eq {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) (f : MinimalMoebiusSpace) :
    ((genStevicSharmaCLM hT f : ZygmundSpace α) : ℂ → ℂ) =
      genStevicSharmaFun m u v φ f := by
  funext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact genStevicSharmaCLM_eq_genStevicSharmaFun hT f hz
  · rw [(genStevicSharmaCLM hT f).apply_of_notMem hz,
      genStevicSharmaFun_apply_of_notMem m u v φ f hz]

/-- For a bounded operator $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$, the function-level
Zygmund norm of `genStevicSharmaFun m u v φ f` equals `‖genStevicSharmaCLM hT f‖`. -/
theorem zygmundNorm_genStevicSharmaFun_eq_norm_clm {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) (f : MinimalMoebiusSpace) :
    zygmundNorm α (genStevicSharmaFun m u v φ f) = ‖genStevicSharmaCLM hT f‖ := by
  rw [(genStevicSharmaCLM hT f).norm_eq_zygmundNorm, coe_genStevicSharmaCLM_eq hT f]

/-- Every image `genStevicSharmaFun m u v φ f` of a bounded operator $T^m_{u,v,\varphi}$
satisfies `SatisfiesZygmundBound α`. -/
theorem satisfiesZygmundBound_genStevicSharmaFun {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) (f : MinimalMoebiusSpace) :
    SatisfiesZygmundBound α (genStevicSharmaFun m u v φ f) := by
  rw [← coe_genStevicSharmaCLM_eq hT f]
  exact (genStevicSharmaCLM hT f).satisfiesZygmundBound

/-- Pointwise weighted second-derivative bound for `genStevicSharmaFun m u v φ f` when
$T^m_{u,v,\varphi}$ is bounded. -/
theorem weighted_iteratedDeriv_two_genStevicSharmaFun_le_norm_clm {α : ℝ} {m : ℕ}
    {u v φ : ℂ → ℂ} (hT : IsBoundedGenStevicSharma α m u v φ)
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z‖ ≤
      ‖genStevicSharmaCLM hT f‖ := by
  rw [← coe_genStevicSharmaCLM_eq hT f]
  exact (genStevicSharmaCLM hT f).mul_norm_iteratedDeriv_two_le_norm hz

/-- Pointwise weighted second-derivative bound from `SatisfiesZygmundBound` and a
`zygmundNorm` bound. -/
theorem weighted_iteratedDeriv_two_le_of_zygmundNorm_le {α : ℝ} {g : ℂ → ℂ}
    (hg : SatisfiesZygmundBound α g) {B : ℝ} (hB : zygmundNorm α g ≤ B)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 g z‖ ≤ B := by
  rcases satisfiesZygmundBound_iff.mp hg with ⟨C, hC⟩
  have hbdd : BddAbove (Set.range fun w : ball (0 : ℂ) 1 ↦
      (1 - ‖(w : ℂ)‖ ^ 2) ^ α * ‖iteratedDeriv 2 g (w : ℂ)‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hC w.1 w.2
  have hsemi : (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 g z‖ ≤ zygmundSeminorm α g := by
    rw [zygmundSeminorm_def]
    exact le_ciSup hbdd ⟨z, hz⟩
  have hle : zygmundSeminorm α g ≤ zygmundNorm α g := by
    rw [zygmundNorm_def]
    linarith [norm_nonneg (g 0), norm_nonneg (deriv g 0)]
  exact (hsemi.trans hle).trans hB

/-- Additivity of `genStevicSharmaFun` on $\mathbb{D}$ when
$\varphi(\mathbb{D}) \subseteq \mathbb{D}$. -/
theorem genStevicSharmaFun_add_of_mem (m : ℕ) (u v : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f g : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u v φ (f + g : MinimalMoebiusSpace) z =
      genStevicSharmaFun m u v φ f z + genStevicSharmaFun m u v φ g z := by
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  simp only [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz]
  have h0 : (f + g : MinimalMoebiusSpace) (φ z) = f (φ z) + g (φ z) := rfl
  have hm : iteratedDeriv m (f + g : MinimalMoebiusSpace) (φ z) =
      iteratedDeriv m f (φ z) + iteratedDeriv m g (φ z) := by
    have hf : ContDiffAt ℂ m (f : ℂ → ℂ) (φ z) := (f.analyticOnNhd (φ z) hφz).contDiffAt
    have hg : ContDiffAt ℂ m (g : ℂ → ℂ) (φ z) := (g.analyticOnNhd (φ z) hφz).contDiffAt
    exact iteratedDeriv_add hf hg
  rw [h0, hm]
  ring

/-- Scalar-multiplication linearity of `genStevicSharmaFun` on $\mathbb{D}$ when
$\varphi(\mathbb{D}) \subseteq \mathbb{D}$. -/
theorem genStevicSharmaFun_smul_of_mem (m : ℕ) (u v : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (c : ℂ) (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u v φ (c • f : MinimalMoebiusSpace) z =
      c * genStevicSharmaFun m u v φ f z := by
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  simp only [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz]
  have h0 : (c • f : MinimalMoebiusSpace) (φ z) = c * f (φ z) := rfl
  have hm : iteratedDeriv m (c • f : MinimalMoebiusSpace) (φ z) =
      c * iteratedDeriv m f (φ z) := by
    have hf : ContDiffAt ℂ m (f : ℂ → ℂ) (φ z) := (f.analyticOnNhd (φ z) hφz).contDiffAt
    exact iteratedDeriv_const_mul c hf
  rw [h0, hm]
  ring

/-- Linearity of `genStevicSharmaFun` on $\mathbb{D}$ with respect to finite linear combinations
in $B_1$. -/
theorem genStevicSharmaFun_sum_of_mem (m : ℕ) (u v : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u v φ (∑ i ∈ s, c i • g i : MinimalMoebiusSpace) z =
      ∑ i ∈ s, c i * genStevicSharmaFun m u v φ (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((0 : MinimalMoebiusSpace) : ℂ → ℂ) = 0 := rfl
    simp [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz, h0]
  | @insert r s' hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr,
      genStevicSharmaFun_add_of_mem m u v hφ_maps _ _ hz,
      genStevicSharmaFun_smul_of_mem m u v hφ_maps _ _ hz, ih]

/-- Second derivative of `genStevicSharmaFun` applied to a finite linear combination in $B_1$. -/
theorem iteratedDeriv_two_genStevicSharmaFun_sum (m : ℕ) {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun m u v φ
        (∑ i ∈ s, c i • g i : MinimalMoebiusSpace)) z =
      ∑ i ∈ s, c i * iteratedDeriv 2 (genStevicSharmaFun m u v φ (g i)) z := by
  classical
  have hsum : iteratedDeriv 2
      (fun w ↦ ∑ i ∈ s, c i * genStevicSharmaFun m u v φ (g i) w) z =
      ∑ i ∈ s, c i * iteratedDeriv 2 (genStevicSharmaFun m u v φ (g i)) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert r s' hr ih =>
      simp_rw [Finset.sum_insert hr]
      have h0 : ContDiffAt ℂ 2 (genStevicSharmaFun m u v φ (g r)) z :=
        ((differentiableOn_genStevicSharmaFun m hu hv hφ hφ_maps
          (g r).differentiableOn).analyticOnNhd isOpen_ball z hz).contDiffAt
      have h1 : ContDiffAt ℂ 2 (fun w ↦ c r * genStevicSharmaFun m u v φ (g r) w) z :=
        contDiffAt_const.mul h0
      have h2 : ContDiffAt ℂ 2
          (fun w ↦ ∑ i ∈ s', c i * genStevicSharmaFun m u v φ (g i) w) z := by
        clear hr ih h0 h1
        induction s' using Finset.induction_on with
        | empty =>
          simpa using (contDiffAt_const (c := (0 : ℂ)))
        | @insert x s'' hx ihs =>
          simp_rw [Finset.sum_insert hx]
          have hx0 : ContDiffAt ℂ 2 (genStevicSharmaFun m u v φ (g x)) z :=
            ((differentiableOn_genStevicSharmaFun m hu hv hφ hφ_maps
              (g x).differentiableOn).analyticOnNhd isOpen_ball z hz).contDiffAt
          exact (contDiffAt_const.mul hx0).add ihs
      change iteratedDeriv 2 ((fun w ↦ c r * genStevicSharmaFun m u v φ (g r) w) +
        (fun w ↦ ∑ i ∈ s', c i * genStevicSharmaFun m u v φ (g i) w)) z = _
      rw [iteratedDeriv_add h1 h2, ih, iteratedDeriv_const_mul (c r) h0]
  have hev : genStevicSharmaFun m u v φ (∑ i ∈ s, c i • g i : MinimalMoebiusSpace) =ᶠ[𝓝 z]
      fun w ↦ ∑ i ∈ s, c i * genStevicSharmaFun m u v φ (g i) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact genStevicSharmaFun_sum_of_mem m u v hφ_maps s c g hw
  rw [hev.iteratedDeriv_eq 2, hsum]

/-! ## General Sufficiency and Necessity Engines -/

/-- General sufficiency engine (`(iii) => (i)` in Theorems 2.5, 2.6, and 2.7,
`main.tex:225-241`): if $(T^m_{u,v,\varphi} f)''(z) = \sum_{k \in S} C_k(z) f^{(k)}(\varphi(z))$
on $\mathbb{D}$ and
$\sup_{z \in \mathbb{D}} \frac{(1 - |z|^2)^\alpha |C_k(z)|}{(1 - |\varphi(z)|^2)^k} < \infty$
for all $k \in S$, then $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded. -/
theorem isBoundedGenStevicSharma_of_coeff_bound {α : ℝ} (m : ℕ) {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    (hbound : ∀ k ∈ S, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) :
    IsBoundedGenStevicSharma α m u v φ := by
  classical
  have hbound_all : ∀ k : ℕ, ∃ M : ℝ, k ∈ S → ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M := fun k ↦
    if hk : k ∈ S then
      let ⟨M, hM⟩ := hbound k hk
      ⟨M, fun _ ↦ hM⟩
    else ⟨0, fun h ↦ (hk h).elim⟩
  choose M hM using hbound_all
  have hM_le : ∀ k ∈ S, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ max (M k) 0 :=
    fun k hk z hz ↦ (hM k hk z hz).trans (le_max_left (M k) 0)
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0 : φ 0 ∈ ball (0 : ℂ) 1 := hφ_maps hz0
  let Ksemi : ℝ := ∑ k ∈ S, max (M k) 0 * lemma21Const k
  let K0 : ℝ := 2 * ‖u 0‖ + ‖v 0‖ * lemma21Const m / (1 - ‖φ 0‖ ^ 2) ^ m
  let K1 : ℝ := 2 * ‖deriv u 0‖ +
    ‖u 0‖ * ‖deriv φ 0‖ * lemma21Const 1 / (1 - ‖φ 0‖ ^ 2) ^ 1 +
    ‖deriv v 0‖ * lemma21Const m / (1 - ‖φ 0‖ ^ 2) ^ m +
    ‖v 0‖ * ‖deriv φ 0‖ * lemma21Const (m + 1) / (1 - ‖φ 0‖ ^ 2) ^ (m + 1)
  have hsemi_pointwise : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z‖ ≤
        Ksemi * ‖f‖ := by
    intro f z hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
    rw [hderiv2 f hz]
    calc
      (1 - ‖z‖ ^ 2) ^ α * ‖∑ k ∈ S, C k z * iteratedDeriv k f (φ z)‖
          ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ k ∈ S, ‖C k z * iteratedDeriv k f (φ z)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
      _ = ∑ k ∈ S, (1 - ‖z‖ ^ 2) ^ α * (‖C k z‖ * ‖iteratedDeriv k f (φ z)‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_mul]
      _ ≤ ∑ k ∈ S, max (M k) 0 * lemma21Const k * ‖f‖ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hfk := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow k f hφz
            have hCk := hM_le k hk z hz
            have hprod_nonneg : 0 ≤ lemma21Const k * ‖f‖ :=
              mul_nonneg (lemma21Const_pos k).le (norm_nonneg f)
            calc
              (1 - ‖z‖ ^ 2) ^ α * (‖C k z‖ * ‖iteratedDeriv k f (φ z)‖)
                  ≤ (1 - ‖z‖ ^ 2) ^ α *
                      (‖C k z‖ * (lemma21Const k * ‖f‖ / (1 - ‖φ z‖ ^ 2) ^ k)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hfk (norm_nonneg _))
                      (Real.rpow_nonneg h1z_pos.le α)
              _ = ((1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) *
                    (lemma21Const k * ‖f‖) := by ring
              _ ≤ max (M k) 0 * (lemma21Const k * ‖f‖) :=
                    mul_le_mul_of_nonneg_right hCk hprod_nonneg
              _ = max (M k) 0 * lemma21Const k * ‖f‖ := by ring
      _ = Ksemi * ‖f‖ := by
            dsimp only [Ksemi]
            rw [← Finset.sum_mul]
  let toZyg : MinimalMoebiusSpace → ZygmundSpace α := fun f ↦
    ZygmundSpace.mkOfDifferentiableOn α (genStevicSharmaFun m u v φ f)
      (differentiableOn_genStevicSharmaFun m hu hv hφ hφ_maps f.differentiableOn)
      (fun z hz ↦ hsemi_pointwise f hz)
  have htoZyg_apply : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      toZyg f z = genStevicSharmaFun m u v φ f z :=
    fun f {_} hz ↦ ZygmundSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
  let L : MinimalMoebiusSpace →ₗ[ℂ] ZygmundSpace α :=
    { toFun := toZyg
      map_add' := fun f g ↦ ZygmundSpace.ext fun z hz ↦ by
        rw [ZygmundSpace.add_apply, htoZyg_apply (f + g) hz, htoZyg_apply f hz,
          htoZyg_apply g hz, genStevicSharmaFun_add_of_mem m u v hφ_maps f g hz]
      map_smul' := fun c f ↦ ZygmundSpace.ext fun z hz ↦ by
        rw [RingHom.id_apply, ZygmundSpace.smul_apply, htoZyg_apply (c • f) hz,
          htoZyg_apply f hz, genStevicSharmaFun_smul_of_mem m u v hφ_maps c f hz] }
  have hL_norm : ∀ f : MinimalMoebiusSpace, ‖L f‖ ≤ (K0 + K1 + Ksemi) * ‖f‖ := by
    intro f
    have hev0 : (L f : ℂ → ℂ) =ᶠ[𝓝 0] genStevicSharmaFun m u v φ f := by
      filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
      exact htoZyg_apply f hw
    have hL0 : L f 0 = genStevicSharmaFun m u v φ f 0 := htoZyg_apply f hz0
    have hL1 : deriv (L f) 0 = deriv (genStevicSharmaFun m u v φ f) 0 := hev0.deriv_eq
    have hsemi : (L f).seminorm ≤ Ksemi * ‖f‖ := by
      refine (L f).seminorm_le_of_forall_mem_ball fun z hz ↦ ?_
      have hevz : (L f : ℂ → ℂ) =ᶠ[𝓝 z] genStevicSharmaFun m u v φ f := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact htoZyg_apply f hw
      rw [hevz.iteratedDeriv_eq 2]
      exact hsemi_pointwise f hz
    have hf0_bound : ‖genStevicSharmaFun m u v φ f 0‖ ≤ K0 * ‖f‖ := by
      rw [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz0]
      dsimp only [K0]
      have h1 := f.norm_apply_le_two_mul_norm (φ 0)
      have h2 := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow m f hφ0
      calc
        ‖u 0 * f (φ 0) + v 0 * iteratedDeriv m f (φ 0)‖
            ≤ ‖u 0 * f (φ 0)‖ + ‖v 0 * iteratedDeriv m f (φ 0)‖ := norm_add_le _ _
        _ = ‖u 0‖ * ‖f (φ 0)‖ + ‖v 0‖ * ‖iteratedDeriv m f (φ 0)‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖u 0‖ * (2 * ‖f‖) +
              ‖v 0‖ * (lemma21Const m * ‖f‖ / (1 - ‖φ 0‖ ^ 2) ^ m) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (2 * ‖u 0‖ + ‖v 0‖ * lemma21Const m / (1 - ‖φ 0‖ ^ 2) ^ m) * ‖f‖ := by ring
    have hf1_bound : ‖deriv (genStevicSharmaFun m u v φ f) 0‖ ≤ K1 * ‖f‖ := by
      rw [deriv_genStevicSharmaFun_zero m hu hv hφ hφ_maps f.differentiableOn]
      dsimp only [K1]
      have h0 := f.norm_apply_le_two_mul_norm (φ 0)
      have h1 := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow 1 f hφ0
      rw [iteratedDeriv_one] at h1
      have hm := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow m f hφ0
      have hm1 := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow (m + 1) f hφ0
      calc
        ‖deriv u 0 * f (φ 0) + u 0 * deriv φ 0 * deriv f (φ 0) +
            deriv v 0 * iteratedDeriv m f (φ 0) +
            v 0 * deriv φ 0 * iteratedDeriv (m + 1) f (φ 0)‖
            ≤ ‖deriv u 0 * f (φ 0) + u 0 * deriv φ 0 * deriv f (φ 0) +
                deriv v 0 * iteratedDeriv m f (φ 0)‖ +
              ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) f (φ 0)‖ := norm_add_le _ _
        _ ≤ ‖deriv u 0 * f (φ 0) + u 0 * deriv φ 0 * deriv f (φ 0)‖ +
              ‖deriv v 0 * iteratedDeriv m f (φ 0)‖ +
              ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) f (φ 0)‖ := by
            linarith [norm_add_le (deriv u 0 * f (φ 0) + u 0 * deriv φ 0 * deriv f (φ 0))
              (deriv v 0 * iteratedDeriv m f (φ 0))]
        _ ≤ ‖deriv u 0 * f (φ 0)‖ + ‖u 0 * deriv φ 0 * deriv f (φ 0)‖ +
              ‖deriv v 0 * iteratedDeriv m f (φ 0)‖ +
              ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) f (φ 0)‖ := by
            linarith [norm_add_le (deriv u 0 * f (φ 0)) (u 0 * deriv φ 0 * deriv f (φ 0))]
        _ = ‖deriv u 0‖ * ‖f (φ 0)‖ + ‖u 0‖ * ‖deriv φ 0‖ * ‖deriv f (φ 0)‖ +
              ‖deriv v 0‖ * ‖iteratedDeriv m f (φ 0)‖ +
              ‖v 0‖ * ‖deriv φ 0‖ * ‖iteratedDeriv (m + 1) f (φ 0)‖ := by
            simp only [norm_mul]
        _ ≤ ‖deriv u 0‖ * (2 * ‖f‖) +
              ‖u 0‖ * ‖deriv φ 0‖ * (lemma21Const 1 * ‖f‖ / (1 - ‖φ 0‖ ^ 2) ^ 1) +
              ‖deriv v 0‖ * (lemma21Const m * ‖f‖ / (1 - ‖φ 0‖ ^ 2) ^ m) +
              ‖v 0‖ * ‖deriv φ 0‖ *
                (lemma21Const (m + 1) * ‖f‖ / (1 - ‖φ 0‖ ^ 2) ^ (m + 1)) := by
            refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
            · exact mul_le_mul_of_nonneg_left h0 (by positivity)
            · exact mul_le_mul_of_nonneg_left h1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hm (by positivity)
            · exact mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = (2 * ‖deriv u 0‖ +
              ‖u 0‖ * ‖deriv φ 0‖ * lemma21Const 1 / (1 - ‖φ 0‖ ^ 2) ^ 1 +
              ‖deriv v 0‖ * lemma21Const m / (1 - ‖φ 0‖ ^ 2) ^ m +
              ‖v 0‖ * ‖deriv φ 0‖ * lemma21Const (m + 1) / (1 - ‖φ 0‖ ^ 2) ^ (m + 1)) *
                ‖f‖ := by
            ring
    rw [(L f).norm_eq, hL0, hL1]
    linarith
  rw [isBoundedGenStevicSharma_iff]
  exact ⟨L.mkContinuous (K0 + K1 + Ksemi) hL_norm, fun f _ hz ↦ htoZyg_apply f hz⟩

/-- Key evaluation identity for `interpTestFun` under `genStevicSharmaFun` (`main.tex:264`):
$(T^m_{u,v,\varphi} g_{S, 1, i, \varphi(z)})''(z) =
C_i(z) \frac{\overline{\varphi(z)}^i}{(1 - |\varphi(z)|^2)^i}$
for all $i \in S$ and $z \in \mathbb{D}$. -/
theorem iteratedDeriv_two_genStevicSharmaFun_interpTestFun (m : ℕ) {u v φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    {i : ℕ} (hi : i ∈ S) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun m u v φ
        (interpTestFun zero_lt_one S i (φ z))) z =
      C i z * star (φ z) ^ i / ((1 - ‖φ z‖ ^ 2 : ℝ) : ℂ) ^ i := by
  classical
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  rw [hderiv2 _ hz]
  have hcongr : ∑ k ∈ S, C k z *
      iteratedDeriv k (interpTestFun zero_lt_one S i (φ z)) (φ z) =
      ∑ k ∈ S, (if i = k then C i z * star (φ z) ^ i / ((1 - ‖φ z‖ ^ 2 : ℝ) : ℂ) ^ i else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [iteratedDeriv_interpTestFun_self zero_lt_one S i hk hφz]
    by_cases hik : i = k
    · subst hik
      simp [mul_div_assoc]
    · simp [hik]
  rw [hcongr, Finset.sum_ite_eq S i]
  simp only [hi, ↓reduceIte]

/-- Pointwise lower bound for
$(1 - |z|^2)^\alpha |C_i(z)| \frac{|\varphi(z)|^i}{(1 - |\varphi(z)|^2)^i}$
in terms of the second derivative of $T^m_{u,v,\varphi}(g_{S, 1, i, \varphi(z)})$
(`main.tex:264-265`). -/
theorem weighted_coeff_mul_norm_pow_le_seminorm_interpTestFun (α : ℝ) (m : ℕ)
    {u v φ : ℂ → ℂ} (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    {i : ℕ} (hi : i ∈ S) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i ≤
      (1 - ‖z‖ ^ 2) ^ α *
        ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ
          (interpTestFun zero_lt_one S i (φ z))) z‖ := by
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hφz, norm_nonneg (φ z)]
  rw [iteratedDeriv_two_genStevicSharmaFun_interpTestFun m hφ_maps S C hderiv2 hi hz,
    norm_div, norm_mul, norm_pow, norm_star, norm_pow, Complex.norm_of_nonneg h1φ_pos.le]
  exact le_of_eq (by ring)

/-- Equality `interpTestFun hj₀ S i a = ∑ r ∈ ..., interpCoeff hj₀ S i r • testFun (j₀ + r) a`
in `MinimalMoebiusSpace`. -/
theorem interpTestFun_eq_sum {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) (a : ℂ) :
    interpTestFun hj₀ S i a =
      ∑ r ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i r • testFun (j₀ + r) a := by
  ext z _
  rw [interpTestFun_apply]
  induction (Finset.range ((S.erase i).card + 1)) using Finset.induction_on with
  | empty => rfl
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, MinimalMoebiusSpace.add_apply,
      MinimalMoebiusSpace.smul_apply, ih]

/-- General `(ii) => (iii)` engine (`main.tex:262-279`): if the test-function images
$T^m_{u,v,\varphi} f_{1+r, a}$ have uniformly bounded weighted second derivatives for
$0 \le r \le |S \setminus \{i\}|$ and
$\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |C_i(z)| < \infty$, then
$\sup_{z \in \mathbb{D}} \frac{(1 - |z|^2)^\alpha |C_i(z)|}{(1 - |\varphi(z)|^2)^i} < \infty$. -/
theorem coeff_div_pow_bound_of_testFun_and_unweighted_bound (α : ℝ) (m : ℕ)
    {u v φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    {i : ℕ} (hi : i ∈ S)
    (htest : ∀ r ∈ Finset.range ((S.erase i).card + 1),
      ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α *
          ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) a)) z‖ ≤ B)
    (hCi : ∃ A : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ ≤ A) :
    ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i ≤ M := by
  classical
  rcases hCi with ⟨A, hA⟩
  have htest_all : ∀ r : ℕ, ∃ B : ℝ, r ∈ Finset.range ((S.erase i).card + 1) →
      ∀ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α *
          ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) a)) z‖ ≤ B := fun r ↦
    if hr : r ∈ Finset.range ((S.erase i).card + 1) then
      let ⟨B, hB⟩ := htest r hr
      ⟨B, fun _ ↦ hB⟩
    else ⟨0, fun h ↦ (hr h).elim⟩
  choose B hB using htest_all
  have hB_le : ∀ r ∈ Finset.range ((S.erase i).card + 1),
      ∀ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α *
          ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) a)) z‖ ≤
        max (B r) 0 :=
    fun r hr a ha z hz ↦ (hB r hr a ha z hz).trans (le_max_left (B r) 0)
  let Klarge : ℝ := (3 : ℝ) ^ i * ∑ r ∈ Finset.range ((S.erase i).card + 1),
    ‖interpCoeff zero_lt_one S i r‖ * max (B r) 0
  let Ksmall : ℝ := (9 / 8 : ℝ) ^ i * max A 0
  refine ⟨max Klarge Ksmall, fun z hz ↦ ?_⟩
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hφz, norm_nonneg (φ z)]
  by_cases hφ_gt : (1 / 3 : ℝ) < ‖φ z‖
  · refine le_trans ?_ (le_max_left Klarge Ksmall)
    have hpow_ge : (1 / 3 : ℝ) ^ i ≤ ‖φ z‖ ^ i :=
      pow_le_pow_left₀ (by positivity) hφ_gt.le i
    have h1 := weighted_coeff_mul_norm_pow_le_seminorm_interpTestFun α m hφ_maps S C
      hderiv2 hi hz
    have hsum_bound : (1 - ‖z‖ ^ 2) ^ α *
        ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ
          (interpTestFun zero_lt_one S i (φ z))) z‖ ≤
        ∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff zero_lt_one S i r‖ * max (B r) 0 := by
      rw [interpTestFun_eq_sum zero_lt_one S i (φ z),
        iteratedDeriv_two_genStevicSharmaFun_sum m hu hv hφ hφ_maps _ _ _ hz]
      calc
        (1 - ‖z‖ ^ 2) ^ α * ‖∑ r ∈ Finset.range ((S.erase i).card + 1),
            interpCoeff zero_lt_one S i r *
              iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) (φ z))) z‖
            ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ r ∈ Finset.range ((S.erase i).card + 1),
                ‖interpCoeff zero_lt_one S i r *
                  iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) (φ z))) z‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
        _ = ∑ r ∈ Finset.range ((S.erase i).card + 1),
              ‖interpCoeff zero_lt_one S i r‖ *
                ((1 - ‖z‖ ^ 2) ^ α *
                  ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) (φ z))) z‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [norm_mul]
              ring
        _ ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1),
              ‖interpCoeff zero_lt_one S i r‖ * max (B r) 0 :=
              Finset.sum_le_sum fun r hr ↦
                mul_le_mul_of_nonneg_left (hB_le r hr (φ z) hφz z hz) (norm_nonneg _)
    have hquot_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg h1z_pos.le α) (norm_nonneg _))
        (pow_nonneg h1φ_pos.le i)
    have h2 : (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i ≤
        (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i := by
      calc
        (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i
            ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * ‖φ z‖ ^ i :=
              mul_le_mul_of_nonneg_left hpow_ge hquot_nonneg
        _ = (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i := by ring
    have h3 : (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i ≤
        ∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff zero_lt_one S i r‖ * max (B r) 0 :=
      h2.trans (h1.trans hsum_bound)
    have h3_mul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ i)
    have hcancel : (3 : ℝ) ^ i *
        ((1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i) =
        (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := by
      have h3inv : (3 : ℝ) ^ i * (1 / 3 : ℝ) ^ i = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (3 : ℝ) ^ i * ((1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i)
            = ((1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i) *
                ((3 : ℝ) ^ i * (1 / 3 : ℝ) ^ i) := by ring
        _ = (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := by rw [h3inv, mul_one]
    rw [hcancel] at h3_mul
    exact h3_mul
  · refine le_trans ?_ (le_max_right Klarge Ksmall)
    have hφ_le : ‖φ z‖ ≤ 1 / 3 := not_lt.mp hφ_gt
    have h1φ_ge : (8 / 9 : ℝ) ≤ 1 - ‖φ z‖ ^ 2 := by
      nlinarith [norm_nonneg (φ z), hφ_le]
    have hpow_ge : (8 / 9 : ℝ) ^ i ≤ (1 - ‖φ z‖ ^ 2) ^ i :=
      pow_le_pow_left₀ (by positivity) h1φ_ge i
    have hinv_le : ((1 - ‖φ z‖ ^ 2) ^ i)⁻¹ ≤ (9 / 8 : ℝ) ^ i := by
      have h89 : ((8 / 9 : ℝ) ^ i)⁻¹ = (9 / 8 : ℝ) ^ i := by
        rw [← inv_pow]
        norm_num
      rw [← h89]
      exact inv_anti₀ (by positivity) hpow_ge
    have hCi_le : (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ ≤ max A 0 :=
      (hA z hz).trans (le_max_left A 0)
    rw [div_eq_mul_inv]
    calc
      (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ((1 - ‖φ z‖ ^ 2) ^ i)⁻¹
          ≤ max A 0 * (9 / 8 : ℝ) ^ i :=
            mul_le_mul hCi_le hinv_le (by positivity) (le_max_right A 0)
      _ = Ksmall := by
            dsimp only [Ksmall]
            ring

/-! ## Falling Factorial Monomial Engine for `(i) => (ii)` (`main.tex:248-260`) -/

/-- Falling factorial $n(n-1)\cdots(n-k+1)$ giving the $k$-th derivative coefficient of $z^n$. -/
def descFact : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => (n - k) * descFact n k

theorem descFact_pos {n k : ℕ} (hk : k ≤ n) : 0 < descFact n k := by
  induction k with
  | zero =>
    simp [descFact]
  | succ m ih =>
    rw [descFact]
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem descFact_eq_zero_of_lt {n k : ℕ} (hk : n < k) : descFact n k = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [descFact]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [ih hlt, mul_zero]
    · simp

theorem iteratedDeriv_pow_eq_descFact (n k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ w ^ n) z = (descFact n k : ℂ) * z ^ (n - k) := by
  induction k generalizing z with
  | zero =>
    simp [descFact]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun w : ℂ ↦ w ^ n) =
        fun w : ℂ ↦ (descFact n m : ℂ) * w ^ (n - m) := by
      funext w; exact ih w
    rw [hfun]
    by_cases hmn : m < n
    · have hsub : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsub]
      have hd : HasDerivAt (fun w : ℂ ↦ (descFact n m : ℂ) * w ^ (n - (m + 1) + 1))
          ((descFact n m : ℂ) * (((n - (m + 1) + 1 : ℕ) : ℂ) * z ^ (n - (m + 1)))) z := by
        simpa using (hasDerivAt_pow (n - (m + 1) + 1) z).const_mul (descFact n m : ℂ)
      rw [hd.deriv, descFact, ← hsub]
      push_cast
      ring
    · have hsub : n - m = 0 := by omega
      have hsub1 : n - (m + 1) = 0 := by omega
      simp [hsub, hsub1, descFact]

/-- Formula for the $k$-th derivative of `MinimalMoebiusSpace.monomial n` on $\mathbb{D}$. -/
theorem iteratedDeriv_monomial_of_mem (n k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (MinimalMoebiusSpace.monomial n) z =
      (descFact n k : ℂ) * z ^ (n - k) := by
  have hev : (MinimalMoebiusSpace.monomial n : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ n := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact MinimalMoebiusSpace.monomial_apply_of_mem n hw
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_pow_eq_descFact]

/-- General `(i) => (ii)` monomial engine (`main.tex:248-260`): if
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded and
$(T^m_{u,v,\varphi} f)''(z) = \sum_{k \in S} C_k(z) f^{(k)}(\varphi(z))$, then testing on the
monomials $f_n(z) = z^n \in B_1$ yields
$\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |C_n(z)| < \infty$
for every $n \in S$. -/
theorem coeff_unweighted_bound_of_isBoundedGenStevicSharma {α : ℝ} (m : ℕ)
    {u v φ : ℂ → ℂ} (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    ∀ n ∈ S, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C n z‖ ≤ M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hih_all : ∀ k : ℕ, ∃ B : ℝ, k < n → k ∈ S → ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ ≤ B := fun k ↦
      if hk : k < n ∧ k ∈ S then
        let ⟨B, hB⟩ := ih k hk.1 hk.2
        ⟨B, fun _ _ ↦ hB⟩
      else ⟨0, fun h1 h2 ↦ (hk ⟨h1, h2⟩).elim⟩
    choose B hB using hih_all
    have hB_le : ∀ k ∈ S, k < n → ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ ≤ max (B k) 0 :=
      fun k hk hkn z hz ↦ (hB k hkn hk z hz).trans (le_max_left (B k) 0)
    let M0 : ℝ := ‖genStevicSharmaCLM hT (MinimalMoebiusSpace.monomial n)‖
    have hM0 : ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α *
          ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ
            (MinimalMoebiusSpace.monomial n)) z‖ ≤ M0 :=
      fun _ hz ↦ weighted_iteratedDeriv_two_genStevicSharmaFun_le_norm_clm hT
        (MinimalMoebiusSpace.monomial n) hz
    let d : ℝ := (descFact n n : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (descFact_pos le_rfl)
    refine ⟨(max M0 0 + ∑ k ∈ S.filter (· < n), max (B k) 0 * (descFact n k : ℝ)) / d,
      fun z hz ↦ ?_⟩
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
    have hφ_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp hφz
    have hid : iteratedDeriv 2 (genStevicSharmaFun m u v φ (MinimalMoebiusSpace.monomial n)) z =
        C n z * (descFact n n : ℂ) +
          ∑ k ∈ S.filter (· < n), C k z * ((descFact n k : ℂ) * φ z ^ (n - k)) := by
      rw [hderiv2 (MinimalMoebiusSpace.monomial n) hz]
      have hcongr : ∑ k ∈ S, C k z * iteratedDeriv k (MinimalMoebiusSpace.monomial n) (φ z) =
          ∑ k ∈ S, C k z * ((descFact n k : ℂ) * φ z ^ (n - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iteratedDeriv_monomial_of_mem n k hφz]
      rw [hcongr, ← Finset.add_sum_erase _ _ hn]
      have hhead : C n z * ((descFact n n : ℂ) * φ z ^ (n - n)) =
          C n z * (descFact n n : ℂ) := by simp
      rw [hhead]
      congr 1
      have hsub : S.filter (· < n) ⊆ S.erase n := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_erase.mpr ⟨hk.2.ne, hk.1⟩
      refine (Finset.sum_subset hsub ?_).symm
      intro k hk hnot
      rw [Finset.mem_erase] at hk
      rw [Finset.mem_filter, not_and] at hnot
      have hgt : n < k := by
        have hle : n ≤ k := not_lt.mp (hnot hk.2)
        exact lt_of_le_of_ne hle (Ne.symm hk.1)
      simp [descFact_eq_zero_of_lt hgt]
    have hC_eq : C n z * (descFact n n : ℂ) =
        iteratedDeriv 2 (genStevicSharmaFun m u v φ (MinimalMoebiusSpace.monomial n)) z -
          ∑ k ∈ S.filter (· < n), C k z * ((descFact n k : ℂ) * φ z ^ (n - k)) := by
      rw [hid, add_sub_cancel_right]
    have hnorm_head : ‖C n z * (descFact n n : ℂ)‖ = ‖C n z‖ * d := by
      rw [norm_mul, Complex.norm_natCast]
    have hbound_head : (1 - ‖z‖ ^ 2) ^ α * ‖C n z‖ * d ≤
        max M0 0 + ∑ k ∈ S.filter (· < n), max (B k) 0 * (descFact n k : ℝ) := by
      calc
        (1 - ‖z‖ ^ 2) ^ α * ‖C n z‖ * d
            = (1 - ‖z‖ ^ 2) ^ α * ‖C n z * (descFact n n : ℂ)‖ := by
                rw [hnorm_head]; ring
        _ ≤ (1 - ‖z‖ ^ 2) ^ α *
              (‖iteratedDeriv 2 (genStevicSharmaFun m u v φ
                (MinimalMoebiusSpace.monomial n)) z‖ +
              ‖∑ k ∈ S.filter (· < n), C k z * ((descFact n k : ℂ) * φ z ^ (n - k))‖) := by
            rw [hC_eq]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg h1z_pos.le α)
        _ = (1 - ‖z‖ ^ 2) ^ α *
              ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ
                (MinimalMoebiusSpace.monomial n)) z‖ +
            (1 - ‖z‖ ^ 2) ^ α *
              ‖∑ k ∈ S.filter (· < n), C k z * ((descFact n k : ℂ) * φ z ^ (n - k))‖ := by
            ring
        _ ≤ max M0 0 + ∑ k ∈ S.filter (· < n), max (B k) 0 * (descFact n k : ℝ) := by
            refine add_le_add ((hM0 z hz).trans (le_max_left M0 0)) ?_
            calc
              (1 - ‖z‖ ^ 2) ^ α *
                  ‖∑ k ∈ S.filter (· < n), C k z * ((descFact n k : ℂ) * φ z ^ (n - k))‖
                  ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ k ∈ S.filter (· < n),
                      ‖C k z * ((descFact n k : ℂ) * φ z ^ (n - k))‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
              _ = ∑ k ∈ S.filter (· < n),
                    ((1 - ‖z‖ ^ 2) ^ α * ‖C k z‖) * ((descFact n k : ℝ) * ‖φ z‖ ^ (n - k)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
                    ring
              _ ≤ ∑ k ∈ S.filter (· < n), max (B k) 0 * (descFact n k : ℝ) := by
                    refine Finset.sum_le_sum fun k hk ↦ ?_
                    rw [Finset.mem_filter] at hk
                    have hpow_le : ‖φ z‖ ^ (n - k) ≤ 1 :=
                      pow_le_one₀ (norm_nonneg _) hφ_lt.le
                    calc
                      ((1 - ‖z‖ ^ 2) ^ α * ‖C k z‖) * ((descFact n k : ℝ) * ‖φ z‖ ^ (n - k))
                          ≤ max (B k) 0 * ((descFact n k : ℝ) * 1) :=
                            mul_le_mul (hB_le k hk.1 hk.2 z hz)
                              (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
                              (by positivity) (le_max_right _ _)
                      _ = max (B k) 0 * (descFact n k : ℝ) := by ring
    exact (le_div_iff₀ hd_pos).mpr hbound_head

/-- Uniform bound on `zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a))` over
$a \in \mathbb{D}$ when $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded
(`main.tex:243-247`). -/
theorem bddAbove_zygmundNorm_testFun_of_isBoundedGenStevicSharma {α : ℝ} (m : ℕ)
    {u v φ : ℂ → ℂ} (hT : IsBoundedGenStevicSharma α m u v φ) (j : ℕ) :
    ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
      zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B := by
  refine ⟨‖genStevicSharmaCLM hT‖ * testFunNormBound j, fun a _ ↦ ?_⟩
  rw [zygmundNorm_genStevicSharmaFun_eq_norm_clm hT (testFun j a)]
  calc
    ‖genStevicSharmaCLM hT (testFun j a)‖
        ≤ ‖genStevicSharmaCLM hT‖ * ‖testFun j a‖ :=
          ContinuousLinearMap.le_opNorm (genStevicSharmaCLM hT) (testFun j a)
    _ ≤ ‖genStevicSharmaCLM hT‖ * testFunNormBound j :=
          mul_le_mul_of_nonneg_left (norm_testFun_le j a) (norm_nonneg _)

/-- For $m > 2$, the index set $\mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$ has cardinality $6$. -/
theorem card_indexSetQ {m : ℕ} (hm : 2 < m) : (indexSetQ m).card = 6 := by
  have hdisj : (0 : ℕ) ∉ ({1, 2, m, m + 1, m + 2} : Finset ℕ) ∧
      (1 : ℕ) ∉ ({2, m, m + 1, m + 2} : Finset ℕ) ∧
      (2 : ℕ) ∉ ({m, m + 1, m + 2} : Finset ℕ) ∧
      m ∉ ({m + 1, m + 2} : Finset ℕ) ∧
      m + 1 ∉ ({m + 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [indexSetQ_def, Finset.card_insert_of_notMem hdisj.1,
    Finset.card_insert_of_notMem hdisj.2.1,
    Finset.card_insert_of_notMem hdisj.2.2.1,
    Finset.card_insert_of_notMem hdisj.2.2.2.1,
    Finset.card_insert_of_notMem hdisj.2.2.2.2,
    Finset.card_singleton]

/-! ## Theorem 2.5: Boundedness of $T^m_{u,v,\varphi}$ for $m > 2$ -/

/-- **Theorem 2.5 (Test-Function Index Variant `j ∈ {1, ..., 6}`)** (`\label{th10}`,
`main.tex:211-223`):
Let $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), $u, v, \varphi \in H(\mathbb{D})$,
$\varphi : \mathbb{D} \to \mathbb{D}$, and $m > 2$. The following conditions are equivalent:
- `(i)` $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded;
- `(ii)` for each $j \in \{1, \dots, 6\}$,
  $\sup_{a \in \mathbb{D}} \|T^m_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha} < \infty$,
  and for each $k \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$,
  $\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |I_k(z)| < \infty$;
- `(iii)` for each $k \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$,
  $\sup_{z \in \mathbb{D}} \frac{(1 - |z|^2)^\alpha |I_k(z)|}{(1 - |\varphi(z)|^2)^k} < \infty$. -/
theorem theorem_2_5_Icc {α : ℝ} {m : ℕ} (hm : 2 < m) {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α m u v φ ↔
      ((∀ j ∈ Finset.Icc 1 6,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ ≤ M))) ∧
    (((∀ j ∈ Finset.Icc 1 6,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ ≤ M)) ↔
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M)) := by
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ indexSetQ m, coeffI m u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ hm hu hv hφ hφ_maps
        f.differentiableOn hz
  have hi_imp_ii : IsBoundedGenStevicSharma α m u v φ →
      (∀ j ∈ Finset.Icc 1 6,
        (∀ a ∈ ball (0 : ℂ) 1,
          SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
        ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
          zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ ≤ M) := by
    intro hT
    refine ⟨fun j _ ↦ ⟨fun a _ ↦ satisfiesZygmundBound_genStevicSharmaFun hT (testFun j a),
      bddAbove_zygmundNorm_testFun_of_isBoundedGenStevicSharma m hT j⟩,
      coeff_unweighted_bound_of_isBoundedGenStevicSharma m hφ_maps
        (indexSetQ m) (coeffI m u v φ) hderiv2 hT⟩
  have hii_imp_iii :
      ((∀ j ∈ Finset.Icc 1 6,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ ≤ M)) →
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) := by
    rintro ⟨htest, hI⟩ k hk
    have hcard : ((indexSetQ m).erase k).card + 1 = 6 := by
      rw [Finset.card_erase_of_mem hk, card_indexSetQ hm]
    refine coeff_div_pow_bound_of_testFun_and_unweighted_bound α m hu hv hφ hφ_maps
      (indexSetQ m) (coeffI m u v φ) hderiv2 hk (fun r hr ↦ ?_) (hI k hk)
    rw [hcard, Finset.mem_range] at hr
    have hj : 1 + r ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases (htest (1 + r) hj).2 with ⟨B, hB⟩
    exact ⟨B, fun a ha z hz ↦
      weighted_iteratedDeriv_two_le_of_zygmundNorm_le ((htest (1 + r) hj).1 a ha) (hB a ha) hz⟩
  have hiii_imp_i :
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) →
      IsBoundedGenStevicSharma α m u v φ :=
    isBoundedGenStevicSharma_of_coeff_bound m hu hv hφ hφ_maps
      (indexSetQ m) (coeffI m u v φ) hderiv2
  exact ⟨⟨hi_imp_ii, fun h ↦ hiii_imp_i (hii_imp_iii h)⟩,
    ⟨hii_imp_iii, fun h ↦ hi_imp_ii (hiii_imp_i h)⟩⟩

/-! ## Theorem 2.6: Boundedness of $T^2_{u,v,\varphi}$ ($m = 2$) -/

/-- **Theorem 2.6** (`\label{th11}`, `main.tex:282-297`):
Let $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), $u, v, \varphi \in H(\mathbb{D})$, and
$\varphi : \mathbb{D} \to \mathbb{D}$. The following conditions are equivalent:
- `(i)` $T^2_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded;
- `(ii)` for $j \in \{1, \dots, 5\}$,
  $\sup_{a \in \mathbb{D}} \|T^2_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha} < \infty$,
  and $\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |M_{2,k}(z)| < \infty$ for $0 \le k \le 4$;
- `(iii)` for $0 \le k \le 4$,
  $\sup_{z \in \mathbb{D}}
    \frac{(1 - |z|^2)^\alpha |M_{2,k}(z)|}{(1 - |\varphi(z)|^2)^k} < \infty$. -/
theorem theorem_2_6 {α : ℝ} {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α 2 u v φ ↔
      ((∀ j ∈ Finset.Icc 1 5,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 2 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 2 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ ≤ M))) ∧
    (((∀ j ∈ Finset.Icc 1 5,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 2 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 2 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ ≤ M)) ↔
      (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M)) := by
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun 2 u v φ f) z =
        ∑ k ∈ Finset.range 5, coeffM2 u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_two_eq_sum hu hv hφ hφ_maps f.differentiableOn hz
  have hi_imp_ii : IsBoundedGenStevicSharma α 2 u v φ →
      (∀ j ∈ Finset.Icc 1 5,
        (∀ a ∈ ball (0 : ℂ) 1,
          SatisfiesZygmundBound α (genStevicSharmaFun 2 u v φ (testFun j a))) ∧
        ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
          zygmundNorm α (genStevicSharmaFun 2 u v φ (testFun j a)) ≤ B) ∧
      (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ ≤ M) := by
    intro hT
    refine ⟨fun j _ ↦ ⟨fun a _ ↦ satisfiesZygmundBound_genStevicSharmaFun hT (testFun j a),
      bddAbove_zygmundNorm_testFun_of_isBoundedGenStevicSharma 2 hT j⟩,
      coeff_unweighted_bound_of_isBoundedGenStevicSharma 2 hφ_maps
        (Finset.range 5) (coeffM2 u v φ) hderiv2 hT⟩
  have hii_imp_iii :
      ((∀ j ∈ Finset.Icc 1 5,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 2 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 2 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ ≤ M)) →
      (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) := by
    rintro ⟨htest, hI⟩ k hk
    have hcard : ((Finset.range 5).erase k).card + 1 = 5 := by
      rw [Finset.card_erase_of_mem hk, Finset.card_range]
    refine coeff_div_pow_bound_of_testFun_and_unweighted_bound α 2 hu hv hφ hφ_maps
      (Finset.range 5) (coeffM2 u v φ) hderiv2 hk (fun r hr ↦ ?_) (hI k hk)
    rw [hcard, Finset.mem_range] at hr
    have hj : 1 + r ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases (htest (1 + r) hj).2 with ⟨B, hB⟩
    exact ⟨B, fun a ha z hz ↦
      weighted_iteratedDeriv_two_le_of_zygmundNorm_le ((htest (1 + r) hj).1 a ha) (hB a ha) hz⟩
  have hiii_imp_i :
      (∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) →
      IsBoundedGenStevicSharma α 2 u v φ :=
    isBoundedGenStevicSharma_of_coeff_bound 2 hu hv hφ hφ_maps
      (Finset.range 5) (coeffM2 u v φ) hderiv2
  exact ⟨⟨hi_imp_ii, fun h ↦ hiii_imp_i (hii_imp_iii h)⟩,
    ⟨hii_imp_iii, fun h ↦ hi_imp_ii (hiii_imp_i h)⟩⟩

/-! ## Theorem 2.7: Boundedness of $T_{u,v,\varphi}$ ($m = 1$) -/

/-- **Theorem 2.7** (`\label{th11z}`, `main.tex:299-314`):
Let $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), $u, v, \varphi \in H(\mathbb{D})$, and
$\varphi : \mathbb{D} \to \mathbb{D}$. The following conditions are equivalent:
- `(i)` $T_{u,v,\varphi} = T^1_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded;
- `(ii)` for $j \in \{1, \dots, 4\}$,
  $\sup_{a \in \mathbb{D}} \|T_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha} < \infty$,
  and $\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |M_{1,k}(z)| < \infty$ for $0 \le k \le 3$;
- `(iii)` for $0 \le k \le 3$,
  $\sup_{z \in \mathbb{D}}
    \frac{(1 - |z|^2)^\alpha |M_{1,k}(z)|}{(1 - |\varphi(z)|^2)^k} < \infty$. -/
theorem theorem_2_7 {α : ℝ} {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α 1 u v φ ↔
      ((∀ j ∈ Finset.Icc 1 4,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 1 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 1 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ ≤ M))) ∧
    (((∀ j ∈ Finset.Icc 1 4,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 1 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 1 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ ≤ M)) ↔
      (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M)) := by
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun 1 u v φ f) z =
        ∑ k ∈ Finset.range 4, coeffM1 u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_one_eq_sum hu hv hφ hφ_maps f.differentiableOn hz
  have hi_imp_ii : IsBoundedGenStevicSharma α 1 u v φ →
      (∀ j ∈ Finset.Icc 1 4,
        (∀ a ∈ ball (0 : ℂ) 1,
          SatisfiesZygmundBound α (genStevicSharmaFun 1 u v φ (testFun j a))) ∧
        ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
          zygmundNorm α (genStevicSharmaFun 1 u v φ (testFun j a)) ≤ B) ∧
      (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ ≤ M) := by
    intro hT
    refine ⟨fun j _ ↦ ⟨fun a _ ↦ satisfiesZygmundBound_genStevicSharmaFun hT (testFun j a),
      bddAbove_zygmundNorm_testFun_of_isBoundedGenStevicSharma 1 hT j⟩,
      coeff_unweighted_bound_of_isBoundedGenStevicSharma 1 hφ_maps
        (Finset.range 4) (coeffM1 u v φ) hderiv2 hT⟩
  have hii_imp_iii :
      ((∀ j ∈ Finset.Icc 1 4,
          (∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun 1 u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun 1 u v φ (testFun j a)) ≤ B) ∧
        (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ ≤ M)) →
      (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) := by
    rintro ⟨htest, hI⟩ k hk
    have hcard : ((Finset.range 4).erase k).card + 1 = 4 := by
      rw [Finset.card_erase_of_mem hk, Finset.card_range]
    refine coeff_div_pow_bound_of_testFun_and_unweighted_bound α 1 hu hv hφ hφ_maps
      (Finset.range 4) (coeffM1 u v φ) hderiv2 hk (fun r hr ↦ ?_) (hI k hk)
    rw [hcard, Finset.mem_range] at hr
    have hj : 1 + r ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases (htest (1 + r) hj).2 with ⟨B, hB⟩
    exact ⟨B, fun a ha z hz ↦
      weighted_iteratedDeriv_two_le_of_zygmundNorm_le ((htest (1 + r) hj).1 a ha) (hB a ha) hz⟩
  have hiii_imp_i :
      (∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) →
      IsBoundedGenStevicSharma α 1 u v φ :=
    isBoundedGenStevicSharma_of_coeff_bound 1 hu hv hφ hφ_maps
      (Finset.range 4) (coeffM1 u v φ) hderiv2
  exact ⟨⟨hi_imp_ii, fun h ↦ hiii_imp_i (hii_imp_iii h)⟩,
    ⟨hii_imp_iii, fun h ↦ hi_imp_ii (hiii_imp_i h)⟩⟩

/-! ## Joint Hypothesis Non-Vacuity Witness for Section 2 -/

/-- For the constant symbols $u(z) = 1$, $v(z) = 1$ and the strict contraction
$\varphi(z) = z / 2$, the operator $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_1$ is bounded for
every $m \ge 1$. -/
theorem isBoundedGenStevicSharma_const_one_half {m : ℕ} (hm : 0 < m) :
    IsBoundedGenStevicSharma 1 m (fun _ ↦ 1) (fun _ ↦ 1) (fun z ↦ (2⁻¹ : ℂ) * z) := by
  let u : ℂ → ℂ := fun _ ↦ 1
  let v : ℂ → ℂ := fun _ ↦ 1
  let φ : ℂ → ℂ := fun z ↦ (2⁻¹ : ℂ) * z
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_const (2⁻¹ : ℂ)).mul differentiableOn_id
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [φ]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [norm_nonneg z]
  have hφ_deriv : ∀ z : ℂ, deriv φ z = (2⁻¹ : ℂ) := by
    intro z
    have hd := (hasDerivAt_id' z).const_mul (2⁻¹ : ℂ)
    rw [mul_one] at hd
    exact hd.deriv
  have hφ_deriv2 : iteratedDeriv 2 φ = fun _ ↦ 0 := by
    ext z
    rw [iteratedDeriv_succ, iteratedDeriv_one, (funext hφ_deriv : deriv φ = fun _ ↦ (2⁻¹ : ℂ)),
      deriv_const]
  have hu_deriv : deriv u = fun _ ↦ 0 := by
    ext z; exact deriv_const z (1 : ℂ)
  have hu_deriv2 : iteratedDeriv 2 u = fun _ ↦ 0 := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hu_deriv, deriv_const]
  let S : Finset ℕ := {2, m + 2}
  let C : ℕ → ℂ → ℂ := fun _ _ ↦ (4⁻¹ : ℂ)
  have hne : (2 : ℕ) ≠ m + 2 := by omega
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z) := by
    intro f z hz
    rw [iteratedDeriv_two_genStevicSharmaFun_of_mem m hu hv hφ hφ_maps f.differentiableOn hz]
    dsimp only [S, C]
    rw [Finset.sum_pair hne, hu_deriv2, hu_deriv, hφ_deriv2, hφ_deriv z]
    dsimp only [u, v]
    ring
  refine isBoundedGenStevicSharma_of_coeff_bound m hu hv hφ hφ_maps S C hderiv2 fun k _ ↦ ?_
  refine ⟨(4 / 3 : ℝ) ^ k, fun z hz ↦ ?_⟩
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have h1z_le : (1 - ‖z‖ ^ 2) ^ (1 : ℝ) ≤ 1 := by
    rw [Real.rpow_one]
    nlinarith [sq_nonneg ‖z‖]
  have h1φ_ge : (3 / 4 : ℝ) ≤ 1 - ‖φ z‖ ^ 2 := by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp only [φ]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    nlinarith [norm_nonneg z]
  have hpow : (3 / 4 : ℝ) ^ k ≤ (1 - ‖φ z‖ ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) h1φ_ge k
  have hC_le : ‖C k z‖ ≤ 1 := by
    dsimp only [C]
    rw [norm_inv, Complex.norm_ofNat]
    norm_num
  have hnum_le : (1 - ‖z‖ ^ 2) ^ (1 : ℝ) * ‖C k z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hC_le (Real.rpow_nonneg h1z_pos.le 1)).trans
      (by linarith [h1z_le])
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hpow)]
  calc
    (1 - ‖z‖ ^ 2) ^ (1 : ℝ) * ‖C k z‖ ≤ 1 := hnum_le
    _ = (4 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (4 / 3 : ℝ) ^ k * (1 - ‖φ z‖ ^ 2) ^ k :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Joint non-vacuity witness for Theorems 2.5, 2.6, and 2.7: there exist non-zero holomorphic
symbols $u, v \in H(\mathbb{D})$ and a non-constant holomorphic self-map
$\varphi : \mathbb{D} \to \mathbb{D}$ ($u(z) = 1$, $v(z) = 1$, $\varphi(z) = z / 2$) such that
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_1$ is bounded and non-zero for $m = 3$ (Theorem 2.5),
$m = 2$ (Theorem 2.6), and $m = 1$ (Theorem 2.7). -/
theorem section2_boundedness_nonvacuous :
    ∃ (u v φ : ℂ → ℂ),
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ v (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      u 0 ≠ 0 ∧ v 0 ≠ 0 ∧ deriv φ 0 ≠ 0 ∧
      IsBoundedGenStevicSharma 1 3 u v φ ∧
      IsBoundedGenStevicSharma 1 2 u v φ ∧
      IsBoundedGenStevicSharma 1 1 u v φ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun z ↦ (2⁻¹ : ℂ) * z,
    differentiableOn_const 1, differentiableOn_const 1,
    (differentiableOn_const (2⁻¹ : ℂ)).mul differentiableOn_id,
    fun z hz ↦ ?_, one_ne_zero, one_ne_zero, ?_,
    isBoundedGenStevicSharma_const_one_half (by decide : 0 < 3),
    isBoundedGenStevicSharma_const_one_half (by decide : 0 < 2),
    isBoundedGenStevicSharma_const_one_half (by decide : 0 < 1)⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [norm_nonneg z]
  · have hd := (hasDerivAt_id' (0 : ℂ)).const_mul (2⁻¹ : ℂ)
    rw [mul_one] at hd
    rw [hd.deriv]
    norm_num

end

end Papers.arxiv_2210_04336
