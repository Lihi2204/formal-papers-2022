/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v3),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.Defs

import PaperLib.Analysis.UnboundedOperator.Friedrichs

/-!
# Midpoint Step Operators and Functional-Calculus Resolvers

Functional-calculus and Lax-Milgram operator resolver toolkit for the midpoint reformulation of the
three-layer nonlinear semi-discrete scheme of Rogava, Tsiklauri, and Vashakidze
(`arXiv:2201.12345v3`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`),
together with the $\ell^2(\mathbb{N}, \mathbb{R})$ realization of the domain equality
$D(A) = D(B^{1/2})$ on the unbounded beam operators `natLinShiftDiag` and `natSqShiftDiag`.
All declarations are verified under standard Lean axioms.

## Main declarations

* `abInvHalf`, `baInvHalf`, `abInvHalf_spec`, `baInvHalf_spec`,
  `baInvHalf_natLinShiftDiag_natSqShiftDiag`.
* `picardStepOp`, `picardSInvHalf`, `picardQ`, `picardG`, `picardGInv`, `picardStepInv`,
  `picardP`, `picardCInv`.
* `isSelfAdjoint_and_picardStepInv_spec`, `picardP_apply_B_and_norm_le`, `picardCInv_spec`,
  `picardP_and_apply_A_mem_domain_A`, `picardP_sub_picardP_apply`.

## Source correspondence

* Section 7 (`remark7.1`–`remark7.3`, `i3.5`–`i2.31`, `i45.3`–`i7.25`): `abInvHalf_spec`,
  `baInvHalf_spec`, `baInvHalf_natLinShiftDiag_natSqShiftDiag`,
  `isSelfAdjoint_and_picardStepInv_spec`, `picardP_apply_B_and_norm_le`, `picardCInv_spec`,
  `picardP_and_apply_A_mem_domain_A`, `picardP_sub_picardP_apply`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap Set Topology
open scoped InnerProductSpace LinearPMap NNReal ENNReal

/-! ### 1. Bounded Fractional-Power Transfer Operators -/

section PMapCongr
private lemma pmap_congr_arg {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E →ₗ.[ℝ] E}
    {x y : E} (hxy : x = y) (hx : x ∈ f.domain) (hy : y ∈ f.domain) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst hxy; rfl
private lemma pmap_congr_fun {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E →ₗ.[ℝ] E}
    (h : f = g) {x : E} (hxf : x ∈ f.domain) (hxg : x ∈ g.domain) :
    f ⟨x, hxf⟩ = g ⟨x, hxg⟩ := by subst h; rfl
private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : E →L[ℝ] E} (x : E) : (S * T) x = S (T x) := rfl
end PMapCongr

section OperatorToolkit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded operator $A B^{-1/2} : H \to_L H$ extending $B^{1/2} u \mapsto A u$ when
$D(B^{1/2}) \subseteq D(A)$ is dominated in energy, and $0$ otherwise. -/
def abInvHalf (A B : H →ₗ.[ℝ] H) : H →L[ℝ] H := by
  classical
  exact if h : ∃ L : H →L[ℝ] H, ∀ u : (B.posRpow (1 / 2)).domain,
      ∃ hu : (u : H) ∈ A.domain, L (B.posRpow (1 / 2) u) = A ⟨(u : H), hu⟩
    then h.choose else 0

/-- Definitional unfolding of `abInvHalf`. -/
theorem abInvHalf_def (A B : H →ₗ.[ℝ] H) :
    abInvHalf A B = @dite _ (∃ L : H →L[ℝ] H, ∀ u : (B.posRpow (1 / 2)).domain,
        ∃ hu : (u : H) ∈ A.domain, L (B.posRpow (1 / 2) u) = A ⟨(u : H), hu⟩)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Bounded operator $B^{1/2} A^{-1} : H \to_L H$ sending $A u \mapsto B^{1/2} u$ when
$D(A) \subseteq D(B^{1/2})$ for coercive self-adjoint $A$, and $0$ otherwise. -/
def baInvHalf (A B : H →ₗ.[ℝ] H) : H →L[ℝ] H := by
  classical
  exact if h : ∃ T : H →L[ℝ] H, ∀ u : A.domain,
      ∃ hu : (u : H) ∈ (B.posRpow (1 / 2)).domain, T (A u) = B.posRpow (1 / 2) ⟨(u : H), hu⟩
    then h.choose else 0

/-- Definitional unfolding of `baInvHalf`. -/
theorem baInvHalf_def (A B : H →ₗ.[ℝ] H) :
    baInvHalf A B = @dite _ (∃ T : H →L[ℝ] H, ∀ u : A.domain,
        ∃ hu : (u : H) ∈ (B.posRpow (1 / 2)).domain, T (A u) = B.posRpow (1 / 2) ⟨(u : H), hu⟩)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Evaluation and operator-norm bound $\|A B^{-1/2}\| \le b_0$ for `abInvHalf`. -/
theorem abInvHalf_spec {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ) :
    ‖abInvHalf A B‖ ≤ b₀ ∧ ∀ u : (B.posRpow (1 / 2)).domain, abInvHalf A B (B.posRpow (1 / 2) u) =
      A ⟨(u : H), posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB u.2⟩ := by
  obtain ⟨L, hL_norm, hL_eq⟩ :=
    B.exists_clm_comp_posRpow_half_eq_of_sq_le_inner hB hmB_pos hmB hA.isClosed hdom_BA hb₀ hAB
  have hex : ∃ L' : H →L[ℝ] H, ∀ u : (B.posRpow (1 / 2)).domain,
      ∃ hu : (u : H) ∈ A.domain, L' (B.posRpow (1 / 2) u) = A ⟨(u : H), hu⟩ :=
    ⟨L, fun u ↦ ⟨_, hL_eq u⟩⟩
  have hchoose_eq : hex.choose = L := by
    ext y; let u : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) y, B.posInv_rpow_mem_posRpow_domain (1 / 2) y⟩
    have hy : B.posRpow (1 / 2) u = y := B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) y
    obtain ⟨_, h1⟩ := hex.choose_spec u; rw [← hy, h1, hL_eq u]
  have hab : abInvHalf A B = L := by rw [abInvHalf_def]; simp only [hex, ↓reduceDIte, hchoose_eq]
  rw [hab]; exact ⟨hL_norm, hL_eq⟩

/-- Closed-Graph boundedness and evaluation of $B^{1/2} A^{-1}$ (`baInvHalf`) under the domain
equality $D(A) = D(B^{1/2})$. -/
theorem baInvHalf_spec {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) :
    (∀ u : A.domain, baInvHalf A B (A u) = B.posRpow (1 / 2) ⟨(u : H), hdom_eq ▸ u.2⟩) ∧
      ∀ x : H, baInvHalf A B x =
        B.posRpow (1 / 2) ⟨A.posInv x, hdom_eq ▸ A.posInv_mem_domain hA hmA_pos hmA x⟩ := by
  obtain ⟨T, hT_Au, hT_x⟩ := B.exists_clm_posRpow_half_of_domain_eq hA hmA_pos hmA hdom_eq
  have hex : ∃ T' : H →L[ℝ] H, ∀ u : A.domain,
      ∃ hu : (u : H) ∈ (B.posRpow (1 / 2)).domain, T' (A u) = B.posRpow (1 / 2) ⟨(u : H), hu⟩ :=
    ⟨T, fun u ↦ ⟨hdom_eq ▸ u.2, hT_Au u⟩⟩
  have hchoose_eq : hex.choose = T := by
    ext x; let u : A.domain := ⟨A.posInv x, A.posInv_mem_domain hA hmA_pos hmA x⟩
    have hx : A u = x := A.apply_posInv hA hmA_pos hmA x
    obtain ⟨_, h1⟩ := hex.choose_spec u; rw [← hx, h1, hT_Au u]
  have hba : baInvHalf A B = T := by rw [baInvHalf_def]; simp only [hex, ↓reduceDIte, hchoose_eq]
  rw [hba]; exact ⟨hT_Au, hT_x⟩

end OperatorToolkit

section BeamRealization

/-- Concrete realization on $\ell^2(\mathbb{N}, \mathbb{R})$ of the domain equality
$D(A) = D(B^{1/2})$ and isometric identity $B^{1/2} A^{-1} = I$ for the unbounded beam operators
`natLinShiftDiag` and `natSqShiftDiag`. -/
theorem baInvHalf_natLinShiftDiag_natSqShiftDiag :
    natLinShiftDiag.domain = (natSqShiftDiag.posRpow (1 / 2)).domain ∧
      baInvHalf natLinShiftDiag natSqShiftDiag = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ‖baInvHalf natLinShiftDiag natSqShiftDiag‖ = 1 := by
  have hid : baInvHalf natLinShiftDiag natSqShiftDiag =
      ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hspec := (baInvHalf_spec isSelfAdjoint_natLinShiftDiag zero_lt_one
      hasLowerBound_natLinShiftDiag natLinShiftDiag_domain_eq_posRpow_half).1
    ext x n; let u : natLinShiftDiag.domain := ⟨natLinShiftDiag.posInv x,
      natLinShiftDiag.posInv_mem_domain isSelfAdjoint_natLinShiftDiag zero_lt_one
        hasLowerBound_natLinShiftDiag x⟩
    have hAu : natLinShiftDiag u = x := natLinShiftDiag.apply_posInv isSelfAdjoint_natLinShiftDiag
      zero_lt_one hasLowerBound_natLinShiftDiag x
    have h1 := hspec u; rw [hAu] at h1
    have h2 : natSqShiftDiag.posRpow (1 / 2)
        ⟨(u : lp (fun _ : ℕ ↦ ℝ) 2), natLinShiftDiag_domain_eq_posRpow_half ▸ u.2⟩ =
        natLinShiftDiag u := pmap_congr_fun natLinShiftDiag_eq_posRpow_half.symm _ u.2
    rw [h1, h2, hAu]; rfl
  refine ⟨natLinShiftDiag_domain_eq_posRpow_half, hid, ?_⟩
  rw [hid]
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨0, lp.single 2 0 1, fun h ↦ by
    have := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h; simp at this⟩
  exact ContinuousLinearMap.norm_id

end BeamRealization

/-! ### 2. Unbounded Step Operator and Functional-Calculus Resolvers -/

section StepOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unbounded step operator $T = \alpha I + \beta B + \gamma A$ on $D(B)$ for
$D(B) \subseteq D(A)$. -/
def picardStepOp (A B : H →ₗ.[ℝ] H) (hdom_BA : B.domain ≤ A.domain) (α β γ : ℝ) : H →ₗ.[ℝ] H where
  domain := B.domain
  toFun :=
    { toFun := fun u ↦ α • (u : H) + β • B u + γ • A ⟨(u : H), hdom_BA u.2⟩
      map_add' := fun u v ↦ by
        have hsub : (⟨((u + v : B.domain) : H), hdom_BA (u + v).2⟩ : A.domain) =
            ⟨(u : H), hdom_BA u.2⟩ + ⟨(v : H), hdom_BA v.2⟩ := Subtype.ext rfl
        rw [hsub, B.map_add, A.map_add, Submodule.coe_add]; module
      map_smul' := fun c u ↦ by
        have hsub : (⟨((c • u : B.domain) : H), hdom_BA (c • u).2⟩ : A.domain) =
            c • ⟨(u : H), hdom_BA u.2⟩ := Subtype.ext rfl
        rw [hsub, B.map_smul, A.map_smul]
        simp only [RingHom.id_apply, Submodule.coe_smul]; module }

@[simp] theorem picardStepOp_domain (A B : H →ₗ.[ℝ] H) (hdom_BA : B.domain ≤ A.domain)
    (α β γ : ℝ) : (picardStepOp A B hdom_BA α β γ).domain = B.domain := by rfl

/-- Domain membership transfer $x \in D(B) \implies x \in D(T)$ for `picardStepOp`. -/
theorem mem_picardStepOp_domain {A B : H →ₗ.[ℝ] H} (hdom_BA : B.domain ≤ A.domain) (α β γ : ℝ)
    {x : H} (hx : x ∈ B.domain) : x ∈ (picardStepOp A B hdom_BA α β γ).domain := hx

/-- Pointwise action $T x = \alpha x + \beta B x + \gamma A x$ of `picardStepOp` on $D(B)$. -/
theorem picardStepOp_apply (A B : H →ₗ.[ℝ] H) (hdom_BA : B.domain ≤ A.domain) (α β γ : ℝ)
    {x : H} (hx : x ∈ (picardStepOp A B hdom_BA α β γ).domain) (hxB : x ∈ B.domain) :
    picardStepOp A B hdom_BA α β γ ⟨x, hx⟩ =
      α • x + β • B ⟨x, hxB⟩ + γ • A ⟨x, hdom_BA hxB⟩ := by rfl

/-- Symmetry of `picardStepOp` when $A$ and $B$ are formally self-adjoint. -/
theorem isFormalAdjoint_picardStepOp {A B : H →ₗ.[ℝ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) (hdom_BA : B.domain ≤ A.domain) (α β γ : ℝ) :
    (picardStepOp A B hdom_BA α β γ).IsFormalAdjoint (picardStepOp A B hdom_BA α β γ) := by
  intro u v; have huB : (u : H) ∈ B.domain := u.2; have hvB : (v : H) ∈ B.domain := v.2
  change ⟪picardStepOp A B hdom_BA α β γ ⟨(u : H), u.2⟩, (v : H)⟫_ℝ =
    ⟪(u : H), picardStepOp A B hdom_BA α β γ ⟨(v : H), v.2⟩⟫_ℝ
  rw [picardStepOp_apply A B hdom_BA α β γ u.2 huB, picardStepOp_apply A B hdom_BA α β γ v.2 hvB]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hB ⟨(u : H), huB⟩ ⟨(v : H), hvB⟩, hA ⟨(u : H), hdom_BA huB⟩ ⟨(v : H), hdom_BA hvB⟩]

/-- Coercivity lower bound $\langle u, T u\rangle \ge \alpha \|u\|^2$ for `picardStepOp` when
$A$ and $B$ have nonnegative quadratic forms and $\beta, \gamma \ge 0$. -/
theorem hasLowerBound_picardStepOp {A B : H →ₗ.[ℝ] H} {mA mB : ℝ} (hmA_nn : 0 ≤ mA)
    (hmA : A.HasLowerBound mA) (hmB_nn : 0 ≤ mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) (α : ℝ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (picardStepOp A B hdom_BA α β γ).HasLowerBound α := by
  intro u; have huB : (u : H) ∈ B.domain := u.2; rw [RCLike.re_to_real]
  change α * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), picardStepOp A B hdom_BA α β γ ⟨(u : H), u.2⟩⟫_ℝ
  rw [picardStepOp_apply A B hdom_BA α β γ u.2 huB, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hBu := (mul_nonneg hmB_nn (sq_nonneg _)).trans (hmB.le_inner_real ⟨(u : H), huB⟩)
  have hAu := (mul_nonneg hmA_nn (sq_nonneg _)).trans (hmA.le_inner_real ⟨(u : H), hdom_BA huB⟩)
  nlinarith

end StepOperators

section FunctionalCalculusResolvers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded functional-calculus operator $S^{-1/2} = (\alpha I + \beta B)^{-1/2}$ defined via the
real continuous functional calculus on `B.posInv`. -/
def picardSInvHalf (B : H →ₗ.[ℝ] H) (α β : ℝ) : H →L[ℝ] H :=
  cfc (fun z : ℝ ↦ Real.sqrt (z / (α * z + β))) B.posInv

/-- Definitional unfolding of `picardSInvHalf`. -/
theorem picardSInvHalf_def (B : H →ₗ.[ℝ] H) (α β : ℝ) :
    picardSInvHalf B α β = cfc (fun z : ℝ ↦ Real.sqrt (z / (α * z + β))) B.posInv := by rfl

/-- Bounded functional-calculus operator $Q = B^{1/2} S^{-1/2}$ defined via the real continuous
functional calculus on `B.posInv`. -/
def picardQ (B : H →ₗ.[ℝ] H) (α β : ℝ) : H →L[ℝ] H :=
  cfc (fun z : ℝ ↦ 1 / Real.sqrt (α * z + β)) B.posInv

/-- Definitional unfolding of `picardQ`. -/
theorem picardQ_def (B : H →ₗ.[ℝ] H) (α β : ℝ) :
    picardQ B α β = cfc (fun z : ℝ ↦ 1 / Real.sqrt (α * z + β)) B.posInv := by rfl

/-- Bounded symmetric coercive operator $G = I + \gamma S^{-1/2} A S^{-1/2}$ on $H$. -/
def picardG (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H +
    γ • ((picardSInvHalf B α β).comp ((abInvHalf A B).comp (picardQ B α β)))

/-- Definitional unfolding of `picardG`. -/
theorem picardG_def (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) :
    picardG A B α β γ = ContinuousLinearMap.id ℝ H +
      γ • ((picardSInvHalf B α β).comp ((abInvHalf A B).comp (picardQ B α β))) := by rfl

/-- Bounded inverse $G^{-1} : H \to_L H$ of `picardG` when bijective, and $0$ otherwise. -/
def picardGInv (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) : H →L[ℝ] H := by
  classical
  exact if h : Function.Bijective (picardG A B α β γ)
    then (ContinuousLinearEquiv.ofBijective (picardG A B α β γ)
      (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap
    else 0

/-- Definitional unfolding of `picardGInv`. -/
theorem picardGInv_def (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) :
    picardGInv A B α β γ = @dite _ (Function.Bijective (picardG A B α β γ))
      (Classical.propDecidable _) (fun h ↦ (ContinuousLinearEquiv.ofBijective (picardG A B α β γ)
        (LinearMap.ker_eq_bot.mpr h.1)
        (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap) (fun _ ↦ 0) := by rfl

/-- Bounded inverse $T^{-1} = S^{-1/2} G^{-1} S^{-1/2} : H \to_L H$ of `picardStepOp`. -/
def picardStepInv (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) : H →L[ℝ] H :=
  (picardSInvHalf B α β).comp ((picardGInv A B α β γ).comp (picardSInvHalf B α β))

/-- Definitional unfolding of `picardStepInv`. -/
theorem picardStepInv_def (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) :
    picardStepInv A B α β γ =
      (picardSInvHalf B α β).comp ((picardGInv A B α β γ).comp (picardSInvHalf B α β)) := by rfl

/-- Bounded fractional-power resolvent $P = B^{1/2} T^{-1} = Q G^{-1} S^{-1/2} : H \to_L H$. -/
def picardP (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) : H →L[ℝ] H :=
  (picardQ B α β).comp ((picardGInv A B α β γ).comp (picardSInvHalf B α β))

/-- Definitional unfolding of `picardP`. -/
theorem picardP_def (A B : H →ₗ.[ℝ] H) (α β γ : ℝ) :
    picardP A B α β γ =
      (picardQ B α β).comp ((picardGInv A B α β γ).comp (picardSInvHalf B α β)) := by rfl

/-- Bounded auxiliary inverse $C^{-1} = (\alpha I + \gamma A)^{-1} : H \to_L H$ defined on
`A.posInv` for $\gamma \neq 0$ and as $\alpha^{-1} I$ when $\gamma = 0$. -/
def picardCInv (A : H →ₗ.[ℝ] H) (α γ : ℝ) : H →L[ℝ] H :=
  if γ = 0 then α⁻¹ • ContinuousLinearMap.id ℝ H
  else cfc (fun z : ℝ ↦ z / (α * z + γ)) A.posInv

/-- Definitional unfolding of `picardCInv`. -/
theorem picardCInv_def (A : H →ₗ.[ℝ] H) (α γ : ℝ) :
    picardCInv A α γ = if γ = 0 then α⁻¹ • ContinuousLinearMap.id ℝ H
      else cfc (fun z : ℝ ↦ z / (α * z + γ)) A.posInv := by rfl

private lemma contOn_denom_pos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {S : Set ℝ}
    (hS : S ⊆ Ici 0) : ∀ z ∈ S, α * z + β ≠ 0 := fun z hz ↦ by linarith [mul_nonneg hα (hS hz)]
private lemma contOn_fS {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {S : Set ℝ} (hS : S ⊆ Ici 0) :
    ContinuousOn (fun z : ℝ ↦ Real.sqrt (z / (α * z + β))) S :=
  Real.continuous_sqrt.comp_continuousOn <|
    continuousOn_id.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      (contOn_denom_pos hα hβ hS)
private lemma contOn_fQ {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {S : Set ℝ} (hS : S ⊆ Ici 0) :
    ContinuousOn (fun z : ℝ ↦ 1 / Real.sqrt (α * z + β)) S :=
  continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
    (fun z hz ↦ (Real.sqrt_pos.mpr (by linarith [mul_nonneg hα (hS hz)])).ne')
private lemma contOn_fR {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {S : Set ℝ} (hS : S ⊆ Ici 0) :
    ContinuousOn (fun z : ℝ ↦ 1 / (α * z + β)) S :=
  continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    (contOn_denom_pos hα hβ hS)
private lemma spectrum_posInv_subset_Ici {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) : _root_.spectrum ℝ B.posInv ⊆ Ici 0 :=
  fun _ hz ↦ (B.spectrum_posInv_subset hB hmB_pos hmB hz).1
private lemma pmap_mem_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E →ₗ.[ℝ] E}
    (h : f = g) {x : E} (hxf : x ∈ f.domain) : x ∈ g.domain := by subst h; exact hxf

private lemma picardSInvHalf_eq_mul_picardQ {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    picardSInvHalf B α β = (B.posInv ^ (1 / 2 : ℝ)) * picardQ B α β ∧
      picardSInvHalf B α β = picardQ B α β * (B.posInv ^ (1 / 2 : ℝ)) := by
  have hS := spectrum_posInv_subset_Ici hB hmB_pos hmB
  have hB_nn := B.posInv_nonneg hB hmB_pos hmB
  have hrpow_cont : ContinuousOn (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) (_root_.spectrum ℝ B.posInv) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hQ_cont := contOn_fQ hα hβ hS
  refine ⟨?_, ?_⟩
  · rw [picardSInvHalf_def, picardQ_def, CFC.rpow_eq_cfc_real hB_nn,
      ← cfc_mul (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) (fun z : ℝ ↦ 1 / Real.sqrt (α * z + β))
        B.posInv hrpow_cont hQ_cont]
    exact cfc_congr fun z hz ↦ by
      rw [Real.sqrt_div (hS hz), Real.sqrt_eq_rpow z, div_eq_mul_one_div]
  · rw [picardSInvHalf_def, picardQ_def, CFC.rpow_eq_cfc_real hB_nn,
      ← cfc_mul (fun z : ℝ ↦ 1 / Real.sqrt (α * z + β)) (fun z : ℝ ↦ z ^ (1 / 2 : ℝ))
        B.posInv hQ_cont hrpow_cont]
    exact cfc_congr fun z hz ↦ by
      rw [Real.sqrt_div (hS hz), Real.sqrt_eq_rpow z, div_eq_mul_one_div, mul_comm]

/-- `picardSInvHalf` maps every vector of $H$ into $D(B^{1/2})$, with
$B^{1/2} (S^{-1/2} y) = Q y$. -/
theorem picardSInvHalf_mem_posRpow_half_and_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (y : H) : ∃ hy : picardSInvHalf B α β y ∈ (B.posRpow (1 / 2)).domain,
      B.posRpow (1 / 2) ⟨picardSInvHalf B α β y, hy⟩ = picardQ B α β y := by
  have hy_eq : picardSInvHalf B α β y = (B.posInv ^ (1 / 2 : ℝ)) (picardQ B α β y) := by
    rw [(picardSInvHalf_eq_mul_picardQ hB hmB_pos hmB hα hβ).1, clm_mul_apply]
  have hy_mem : picardSInvHalf B α β y ∈ (B.posRpow (1 / 2)).domain := by
    rw [hy_eq]; exact B.posInv_rpow_mem_posRpow_domain (1 / 2) _
  refine ⟨hy_mem, ?_⟩
  rw [show (⟨picardSInvHalf B α β y, hy_mem⟩ : (B.posRpow (1 / 2)).domain) =
    ⟨(B.posInv ^ (1 / 2 : ℝ)) (picardQ B α β y), B.posInv_rpow_mem_posRpow_domain (1 / 2) _⟩ from
    Subtype.ext hy_eq]
  exact B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) (picardQ B α β y)

/-- Action of `picardSInvHalf` on $B w$ ($w \in D(B)$): $S^{-1/2} (B w) = Q (B^{1/2} w)$. -/
theorem picardSInvHalf_apply_B {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (w : B.domain) : picardSInvHalf B α β (B w) =
      picardQ B α β (B.posRpow (1 / 2) ⟨(w : H), B.domain_le_posRpow_half hB hmB_pos hmB w.2⟩) := by
  rw [(picardSInvHalf_eq_mul_picardQ hB hmB_pos hmB hα hβ).2, clm_mul_apply]; congr 1
  have heq1 := B.posRpow_one_eq_self hB hmB_pos hmB
  have hw1 : (w : H) ∈ (B.posRpow 1).domain := pmap_mem_of_eq heq1.symm w.2
  have hconn := B.posRpow_eq_posInv_rpow_posRpow hB hmB_pos hmB (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨(w : H), hw1⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pmap_congr_fun heq1 hw1 w.2] at hconn
  exact hconn.symm

private lemma picardSInvHalf_sq_spec {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (x : H) :
    ∃ hx : picardSInvHalf B α β (picardSInvHalf B α β x) ∈ B.domain,
      α • picardSInvHalf B α β (picardSInvHalf B α β x) +
        β • B ⟨picardSInvHalf B α β (picardSInvHalf B α β x), hx⟩ = x := by
  have hS := spectrum_posInv_subset_Ici hB hmB_pos hmB
  have hB_sa := B.isSelfAdjoint_posInv hB hmB_pos hmB
  have hfS_cont := contOn_fS hα hβ hS; have hfR_cont := contOn_fR hα hβ hS
  let R : H →L[ℝ] H := cfc (fun z : ℝ ↦ 1 / (α * z + β)) B.posInv
  have hid_eq : B.posInv = cfc (fun z : ℝ ↦ z) B.posInv := (cfc_id' ℝ B.posInv hB_sa).symm
  have hsq : picardSInvHalf B α β * picardSInvHalf B α β = B.posInv * R := by
    rw [picardSInvHalf_def, ← cfc_mul _ _ B.posInv hfS_cont hfS_cont]
    conv_rhs => rw [hid_eq]
    rw [← cfc_mul (fun z : ℝ ↦ z) (fun z : ℝ ↦ 1 / (α * z + β)) B.posInv continuousOn_id hfR_cont]
    refine cfc_congr fun z hz ↦ ?_
    have hz0 : 0 ≤ z := hS hz; have hden : 0 < α * z + β := by linarith [mul_nonneg hα hz0]
    rw [Real.mul_self_sqrt (div_nonneg hz0 hden.le), div_eq_mul_one_div]
  have hx_eq : picardSInvHalf B α β (picardSInvHalf B α β x) = B.posInv (R x) := by
    simpa [clm_mul_apply] using congrArg (fun T : H →L[ℝ] H ↦ T x) hsq
  have hx_mem : picardSInvHalf B α β (picardSInvHalf B α β x) ∈ B.domain := by
    rw [hx_eq]; exact B.posInv_mem_domain hB hmB_pos hmB (R x)
  refine ⟨hx_mem, ?_⟩
  have hB_apply : B ⟨picardSInvHalf B α β (picardSInvHalf B α β x), hx_mem⟩ = R x := by
    rw [show (⟨picardSInvHalf B α β (picardSInvHalf B α β x), hx_mem⟩ : B.domain) =
      ⟨B.posInv (R x), B.posInv_mem_domain hB hmB_pos hmB (R x)⟩ from Subtype.ext hx_eq,
      B.apply_posInv hB hmB_pos hmB (R x)]
  rw [hB_apply, hx_eq]
  have hcomb : α • (B.posInv * R) + β • R = 1 := by
    let fR : ℝ → ℝ := fun z ↦ 1 / (α * z + β); let fzR : ℝ → ℝ := fun z ↦ z * fR z
    have hfzR_cont : ContinuousOn fzR (_root_.spectrum ℝ B.posInv) := continuousOn_id.mul hfR_cont
    have h1 : cfc fzR B.posInv = B.posInv * R := by
      dsimp only [R]
      rw [cfc_mul (fun z : ℝ ↦ z) fR B.posInv continuousOn_id hfR_cont, cfc_id' ℝ B.posInv hB_sa]
    rw [← h1]; dsimp only [R]
    rw [← cfc_smul α fzR B.posInv hfzR_cont, ← cfc_smul β fR B.posInv hfR_cont,
      ← cfc_add B.posInv (fun z ↦ α • fzR z) (fun z ↦ β • fR z)
        (hfzR_cont.const_smul α) (hfR_cont.const_smul β)]
    refine (cfc_congr fun z hz ↦ ?_).trans (cfc_const_one ℝ B.posInv hB_sa)
    dsimp only [fzR, fR, smul_eq_mul]; have hne := contOn_denom_pos hα hβ hS z hz; field_simp [hne]
  simpa [clm_mul_apply] using congrArg (fun T : H →L[ℝ] H ↦ T x) hcomb

/-- Operator-norm bounds $\|Q\| \le 1 / \sqrt{\beta}$ and $\|S^{-1/2}\| \le 1 / \sqrt{\alpha}$. -/
theorem norm_picardQ_and_picardSInvHalf_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ‖picardQ B α β‖ ≤ 1 / Real.sqrt β ∧ ‖picardSInvHalf B α β‖ ≤ 1 / Real.sqrt α := by
  rcases subsingleton_or_nontrivial H with hsub | _
  · exact ⟨by rw [Subsingleton.elim (picardQ B α β) 0, norm_zero]; positivity,
      by rw [Subsingleton.elim (picardSInvHalf B α β) 0, norm_zero]; positivity⟩
  · have hS := spectrum_posInv_subset_Ici hB hmB_pos hmB
    refine ⟨?_, ?_⟩
    · rw [picardQ_def]; refine norm_cfc_le (by positivity) fun z hz ↦ ?_
      have hz_nn : 0 ≤ α * z := mul_nonneg hα.le (hS hz)
      have hden : 0 < α * z + β := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hden))]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hβ) (Real.sqrt_le_sqrt (by linarith))
    · rw [picardSInvHalf_def]; refine norm_cfc_le (by positivity) fun z hz ↦ ?_
      have hz0 : 0 ≤ z := hS hz; have hden : 0 < α * z + β := by linarith [mul_nonneg hα.le hz0]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_div, ← Real.sqrt_inv, ← one_div]
      exact Real.sqrt_le_sqrt ((div_le_div_iff₀ hden hα).mpr (by linarith))

/-- Symmetry, coercivity, bijectivity, and contractive inverse bound $\|G^{-1}\| \le 1$ for
`picardG` and `picardGInv`. -/
theorem bijective_picardG_and_norm_picardGInv_le {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    Function.Bijective (picardG A B α β γ) ∧ ‖picardGInv A B α β γ‖ ≤ 1 ∧
      (∀ x : H, picardGInv A B α β γ (picardG A B α β γ x) = x) ∧
      (∀ y : H, picardG A B α β γ (picardGInv A B α β γ y) = y) := by
  obtain ⟨_, hL_eq⟩ := abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀ hAB
  have hS_sa : IsSelfAdjoint (picardSInvHalf B α β) := by
    rw [picardSInvHalf_def]; exact cfc_predicate _ B.posInv
  have hS_sym : ∀ u v : H,
      ⟪picardSInvHalf B α β u, v⟫_ℝ = ⟪u, picardSInvHalf B α β v⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa
  have hSm_A : ∀ y : H, picardSInvHalf B α β y ∈ A.domain := fun y ↦
    posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB
      (picardSInvHalf_mem_posRpow_half_and_apply hB hmB_pos hmB hα hβ y).choose
  have hLQ : ∀ y : H, abInvHalf A B (picardQ B α β y) = A ⟨picardSInvHalf B α β y, hSm_A y⟩ := by
    intro y; obtain ⟨hy, hy_eq⟩ := picardSInvHalf_mem_posRpow_half_and_apply hB hmB_pos hmB hα hβ y
    have h1 := hL_eq ⟨picardSInvHalf B α β y, hy⟩; rwa [hy_eq] at h1
  have hG_coerc : ∀ x : H, ‖x‖ ^ 2 ≤ ⟪picardG A B α β γ x, x⟫_ℝ := fun x ↦ by
    rw [picardG_def]
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [hS_sym, hLQ x]
    have hA_pos : 0 ≤ ⟪A ⟨picardSInvHalf B α β x, hSm_A x⟩, picardSInvHalf B α β x⟫_ℝ := by
      rw [real_inner_comm]
      exact (mul_nonneg hmA_pos.le (sq_nonneg _)).trans
        (hmA.le_inner_real ⟨picardSInvHalf B α β x, hSm_A x⟩)
    nlinarith
  have hG_norm : ∀ x : H, ‖x‖ ≤ ‖picardG A B α β γ x‖ := fun x ↦ by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right ((sq ‖x‖).symm ▸ (hG_coerc x).trans (real_inner_le_norm _ _))
        hx_pos
  have hinj : Function.Injective (picardG A B α β γ) := fun x y hxy ↦
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [_root_.map_sub, hxy] using hG_norm (x - y)))
  have hanti : AntilipschitzWith 1 (picardG A B α β γ) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      simpa [NNReal.coe_one, one_mul, dist_eq_norm, _root_.map_sub] using hG_norm (x - y)
  let K : Submodule ℝ H := LinearMap.range (picardG A B α β γ).toLinearMap
  have hK_closed : _root_.IsClosed (K : Set H) :=
    (hanti.isClosedEmbedding (picardG A B α β γ).uniformContinuous).isClosed_range
  have horth : Kᗮ = ⊥ := by
    ext z; simp only [Submodule.mem_bot]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ Kᗮ.zero_mem⟩
    have hinner0 : ⟪picardG A B α β γ z, z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal K z).mp hz _ ⟨z, rfl⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((hG_coerc z).trans_eq hinner0)
      (sq_nonneg _)))
  have hK_top : K = ⊤ := by
    rw [← hK_closed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.mpr horth
  have hbij : Function.Bijective (picardG A B α β γ) :=
    ⟨hinj, fun y ↦ by have hy : y ∈ K := hK_top.symm ▸ Submodule.mem_top; exact hy⟩
  let e := ContinuousLinearEquiv.ofBijective (picardG A B α β γ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hGInv_eq : picardGInv A B α β γ = e.symm.toContinuousLinearMap := by
    rw [picardGInv_def]; simp only [hbij, ↓reduceDIte]; rfl
  refine ⟨hbij, ?_, fun x ↦ by rw [hGInv_eq]; exact e.symm_apply_apply x,
    fun y ↦ by rw [hGInv_eq]; exact e.apply_symm_apply y⟩
  rw [hGInv_eq]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]; simpa [e] using hG_norm (e.symm y)

/-- Self-adjointness, coercivity, surjectivity, unique solvability, and fractional-power resolvent
identities for `picardStepOp`, `picardStepInv`, and `picardP`. -/
theorem isSelfAdjoint_and_picardStepInv_spec {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    IsSelfAdjoint (picardStepOp A B hdom_BA α β γ) ∧
      (picardStepOp A B hdom_BA α β γ).HasLowerBound α ∧
      ‖picardStepInv A B α β γ‖ ≤ 1 / α ∧ ‖picardP A B α β γ‖ ≤ 1 / Real.sqrt (α * β) ∧
      (∀ g : H, ∃ hu : picardStepInv A B α β γ g ∈ B.domain,
        picardStepOp A B hdom_BA α β γ
            ⟨picardStepInv A B α β γ g, mem_picardStepOp_domain hdom_BA α β γ hu⟩ = g ∧
          B.posRpow (1 / 2)
            ⟨picardStepInv A B α β γ g, B.domain_le_posRpow_half hB hmB_pos hmB hu⟩ =
            picardP A B α β γ g ∧
          A ⟨picardStepInv A B α β γ g, hdom_BA hu⟩ = abInvHalf A B (picardP A B α β γ g)) ∧
      (∀ v : B.domain,
        let vt : (picardStepOp A B hdom_BA α β γ).domain :=
          ⟨(v : H), mem_picardStepOp_domain hdom_BA α β γ v.2⟩
        picardStepInv A B α β γ (picardStepOp A B hdom_BA α β γ vt) = (v : H) ∧
          picardP A B α β γ (picardStepOp A B hdom_BA α β γ vt) =
            B.posRpow (1 / 2) ⟨(v : H), B.domain_le_posRpow_half hB hmB_pos hmB v.2⟩) := by
  obtain ⟨_, hL_eq⟩ := abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀ hAB
  obtain ⟨hQ_norm, hS_norm⟩ := norm_picardQ_and_picardSInvHalf_le hB hmB_pos hmB hα hβ
  obtain ⟨_, hGInv_norm, _, hGGInv⟩ :=
    bijective_picardG_and_norm_picardGInv_le hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hα.le
      hβ hγ
  have hlow := hasLowerBound_picardStepOp hmA_pos.le hmA hmB_pos.le hmB hdom_BA α hβ.le hγ
  have hsym := isFormalAdjoint_picardStepOp hA.isFormalAdjoint hB.isFormalAdjoint hdom_BA α β γ
  have hright : ∀ g : H, ∃ hu : picardStepInv A B α β γ g ∈ B.domain,
      picardStepOp A B hdom_BA α β γ
          ⟨picardStepInv A B α β γ g, mem_picardStepOp_domain hdom_BA α β γ hu⟩ = g ∧
        B.posRpow (1 / 2)
          ⟨picardStepInv A B α β γ g, B.domain_le_posRpow_half hB hmB_pos hmB hu⟩ =
          picardP A B α β γ g ∧
        A ⟨picardStepInv A B α β γ g, hdom_BA hu⟩ = abInvHalf A B (picardP A B α β γ g) := by
    intro g; let y : H := picardGInv A B α β γ (picardSInvHalf B α β g)
    have hGy : picardG A B α β γ y = picardSInvHalf B α β g := hGGInv _
    have hu_eq_Sy : picardStepInv A B α β γ g = picardSInvHalf B α β y := rfl
    obtain ⟨hu_half, hBhalf_u⟩ :=
      picardSInvHalf_mem_posRpow_half_and_apply hB hmB_pos hmB hα.le hβ y
    have hu_A : picardSInvHalf B α β y ∈ A.domain :=
      posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB hu_half
    have hQu : picardQ B α β y = picardP A B α β γ g := rfl
    have hLQy : abInvHalf A B (picardQ B α β y) = A ⟨picardSInvHalf B α β y, hu_A⟩ := by
      have h1 := hL_eq ⟨picardSInvHalf B α β y, hu_half⟩; rwa [hBhalf_u] at h1
    have hy_eq : y = picardSInvHalf B α β (g - γ • A ⟨picardSInvHalf B α β y, hu_A⟩) := by
      rw [picardG_def] at hGy
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, hLQy] at hGy
      rw [_root_.map_sub, ContinuousLinearMap.map_smul]; exact eq_sub_of_add_eq hGy
    obtain ⟨hu_B, hS_inv⟩ := picardSInvHalf_sq_spec hB hmB_pos hmB hα.le hβ
      (g - γ • A ⟨picardSInvHalf B α β y, hu_A⟩)
    have hu_double : picardStepInv A B α β γ g =
        picardSInvHalf B α β (picardSInvHalf B α β (g - γ • A ⟨picardSInvHalf B α β y, hu_A⟩)) := by
      rw [hu_eq_Sy, ← hy_eq]
    have hu_mem : picardStepInv A B α β γ g ∈ B.domain := hu_double ▸ hu_B
    refine ⟨hu_mem, ?_,
      by rw [pmap_congr_arg hu_eq_Sy (B.domain_le_posRpow_half hB hmB_pos hmB hu_mem) hu_half,
        hBhalf_u, hQu],
      by rw [pmap_congr_arg hu_eq_Sy (hdom_BA hu_mem) hu_A, ← hLQy, hQu]⟩
    rw [picardStepOp_apply A B hdom_BA α β γ (mem_picardStepOp_domain hdom_BA α β γ hu_mem) hu_mem,
      pmap_congr_arg hu_double hu_mem hu_B, pmap_congr_arg hu_eq_Sy (hdom_BA hu_mem) hu_A]
    conv_lhs => rw [hu_double]
    rw [hS_inv, sub_add_cancel]
  have hsa : IsSelfAdjoint (picardStepOp A B hdom_BA α β γ) :=
    LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym (μ := 0) fun g ↦ by
      obtain ⟨hu, hTu, -, -⟩ := hright g
      exact ⟨⟨picardStepInv A B α β γ g, mem_picardStepOp_domain hdom_BA α β γ hu⟩, by simp [hTu]⟩
  have hTInv_norm : ‖picardStepInv A B α β γ‖ ≤ 1 / α := by
    rw [picardStepInv_def]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul hS_norm (mul_le_mul hGInv_norm hS_norm (norm_nonneg _) zero_le_one)
        (by positivity) (by positivity)).trans_eq
        (by rw [one_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hα.le]))
  have hP_norm : ‖picardP A B α β γ‖ ≤ 1 / Real.sqrt (α * β) := by
    rw [picardP_def]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul hQ_norm (mul_le_mul hGInv_norm hS_norm (norm_nonneg _) zero_le_one)
        (by positivity) (by positivity)).trans_eq
        (by rw [one_mul, div_mul_div_comm, one_mul, mul_comm (Real.sqrt β),
          ← Real.sqrt_mul hα.le β]))
  refine ⟨hsa, hlow, hTInv_norm, hP_norm, hright, fun v ↦ ?_⟩
  let vt : (picardStepOp A B hdom_BA α β γ).domain :=
    ⟨(v : H), mem_picardStepOp_domain hdom_BA α β γ v.2⟩
  obtain ⟨hu, hTu, hPu, -⟩ := hright (picardStepOp A B hdom_BA α β γ vt)
  let diff : (picardStepOp A B hdom_BA α β γ).domain :=
    ⟨picardStepInv A B α β γ (picardStepOp A B hdom_BA α β γ vt),
      mem_picardStepOp_domain hdom_BA α β γ hu⟩ - vt
  have hdiff0 : picardStepOp A B hdom_BA α β γ diff = 0 := by
    rw [(picardStepOp A B hdom_BA α β γ).map_sub, hTu, sub_self]
  have hlow_diff := hlow.le_inner_real diff
  rw [show ⟪(diff : H), picardStepOp A B hdom_BA α β γ diff⟫_ℝ = 0 by
    rw [hdiff0, inner_zero_right]] at hlow_diff
  have heq_v : picardStepInv A B α β γ (picardStepOp A B hdom_BA α β γ vt) = (v : H) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlow_diff hα) (sq_nonneg _))))
  exact ⟨heq_v, by rw [← hPu]; exact pmap_congr_arg heq_v _ _⟩

/-- Action and norm bound for $P (B w)$ ($w \in D(B)$):
$P (B w) = Q G^{-1} Q B^{1/2} w$ and $\|P (B w)\| \le \beta^{-1} \|B^{1/2} w\|$. -/
theorem picardP_apply_B_and_norm_le {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {mA : ℝ}
    (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (w : B.domain) :
    let w_half := B.posRpow (1 / 2) ⟨(w : H), B.domain_le_posRpow_half hB hmB_pos hmB w.2⟩
    picardP A B α β γ (B w) = picardQ B α β (picardGInv A B α β γ (picardQ B α β w_half)) ∧
      ‖picardP A B α β γ (B w)‖ ≤ (1 / β) * ‖w_half‖ ∧
      ‖picardStepInv A B α β γ (B w)‖ ≤ (1 / Real.sqrt (α * β)) * ‖w_half‖ := by
  intro w_half
  obtain ⟨hQ_norm, hS_norm⟩ := norm_picardQ_and_picardSInvHalf_le hB hmB_pos hmB hα hβ
  obtain ⟨_, hGInv_norm, _, _⟩ := bijective_picardG_and_norm_picardGInv_le hA hmA_pos hmA hB
    hmB_pos hmB hdom_BA hb₀ hAB hα.le hβ hγ
  have hSB := picardSInvHalf_apply_B hB hmB_pos hmB hα.le hβ w
  have hPB : picardP A B α β γ (B w) =
      picardQ B α β (picardGInv A B α β γ (picardQ B α β w_half)) := by
    rw [picardP_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSB]
  have hTB : picardStepInv A B α β γ (B w) =
      picardSInvHalf B α β (picardGInv A B α β γ (picardQ B α β w_half)) := by
    rw [picardStepInv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSB]
  have hGQ_norm : ‖picardGInv A B α β γ (picardQ B α β w_half)‖ ≤
      (1 / Real.sqrt β) * ‖w_half‖ :=
    (picardGInv A B α β γ).le_opNorm _ |>.trans ((mul_le_mul hGInv_norm
      ((picardQ B α β).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ⟨hPB, ?_, ?_⟩
  · rw [hPB]; exact (picardQ B α β).le_opNorm _ |>.trans
      ((mul_le_mul hQ_norm hGQ_norm (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_div_comm, one_mul, Real.mul_self_sqrt hβ.le]))
  · rw [hTB]; exact (picardSInvHalf B α β).le_opNorm _ |>.trans
      ((mul_le_mul hS_norm hGQ_norm (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_div_comm, one_mul, ← Real.sqrt_mul hα.le β]))

/-- Domain invariance, commutation with $A$, inverse identity $(\alpha I + \gamma A) C^{-1} u = u$,
and operator-norm bound $\|C^{-1}\| \le \alpha^{-1}$ for `picardCInv`. -/
theorem picardCInv_spec {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    ‖picardCInv A α γ‖ ≤ 1 / α ∧
      ∀ u : A.domain, ∃ hx : picardCInv A α γ (u : H) ∈ A.domain,
        A ⟨picardCInv A α γ (u : H), hx⟩ = picardCInv A α γ (A u) ∧
          α • picardCInv A α γ (u : H) + γ • A ⟨picardCInv A α γ (u : H), hx⟩ = (u : H) := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hdef : picardCInv A α 0 = α⁻¹ • ContinuousLinearMap.id ℝ H := by simp [picardCInv_def]
    refine ⟨by rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), one_div]
               exact mul_le_of_le_one_right (inv_nonneg.mpr hα.le) ContinuousLinearMap.norm_id_le,
      fun u ↦ ?_⟩
    have hx0 : picardCInv A α 0 (u : H) ∈ A.domain := by
      rw [hdef]; exact A.domain.smul_mem α⁻¹ u.2
    refine ⟨hx0, ?_, by simp [hdef, smul_smul, mul_inv_cancel₀ hα.ne']⟩
    rw [show (⟨picardCInv A α 0 (u : H), hx0⟩ : A.domain) = α⁻¹ • u by ext1; simp [hdef],
      A.map_smul, hdef]; rfl
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hdef : picardCInv A α γ = cfc (fun z : ℝ ↦ z / (α * z + γ)) A.posInv := by
      simp [picardCInv_def, hγ0]
    have hS : _root_.spectrum ℝ A.posInv ⊆ Ici 0 := fun _ hz ↦
      (A.spectrum_posInv_subset hA hmA_pos hmA hz).1
    have hA_sa := A.isSelfAdjoint_posInv hA hmA_pos hmA
    refine ⟨?_, fun u ↦ ?_⟩
    · rcases subsingleton_or_nontrivial H with hsub | _
      · rw [Subsingleton.elim (picardCInv A α γ) 0, norm_zero]; positivity
      · rw [hdef]; refine norm_cfc_le (by positivity) fun z hz ↦ ?_
        have hz0 : 0 ≤ z := hS hz; have hden : 0 < α * z + γ := by linarith [mul_nonneg hα.le hz0]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hz0 hden.le), div_le_div_iff₀ hden hα]
        linarith
    · let g : ℝ → ℝ := fun z ↦ z / (α * z + γ)
      have heq1 := A.posRpow_one_eq_self hA hmA_pos hmA
      have hu1 : (u : H) ∈ (A.posRpow 1).domain := pmap_mem_of_eq heq1.symm u.2
      have hmem1 : cfc g A.posInv (u : H) ∈ (A.posRpow 1).domain :=
        A.cfc_posInv_mem_posRpow_domain g ⟨(u : H), hu1⟩
      have hmemA : cfc g A.posInv (u : H) ∈ A.domain := pmap_mem_of_eq heq1 hmem1
      have hdef_u : picardCInv A α γ (u : H) = cfc g A.posInv (u : H) :=
        congrArg (fun T : H →L[ℝ] H ↦ T (u : H)) hdef
      have hx : picardCInv A α γ (u : H) ∈ A.domain := hdef_u.symm ▸ hmemA
      have hcomm : A ⟨picardCInv A α γ (u : H), hx⟩ = picardCInv A α γ (A u) := by
        have hlhs := (pmap_congr_fun heq1 hmem1 hmemA).trans (pmap_congr_arg hdef_u.symm hmemA hx)
        rw [← hlhs, A.posRpow_cfc_posInv_apply g ⟨(u : H), hu1⟩, pmap_congr_fun heq1 hu1 u.2, hdef]
      refine ⟨hx, hcomm, ?_⟩
      rw [hcomm, hdef]
      have hu_inv : (u : H) = A.posInv (A u) := (A.posInv_apply hA hmA_pos hmA u).symm
      conv_lhs => rw [hu_inv]
      have hg_cont : ContinuousOn g (_root_.spectrum ℝ A.posInv) :=
        continuousOn_id.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
          (contOn_denom_pos hα.le hγ_pos hS)
      let gz : ℝ → ℝ := fun z ↦ g z * z
      have hgz_cont : ContinuousOn gz (_root_.spectrum ℝ A.posInv) := hg_cont.mul continuousOn_id
      have h1 : cfc gz A.posInv = cfc g A.posInv * A.posInv := by
        rw [cfc_mul g (fun z : ℝ ↦ z) A.posInv hg_cont continuousOn_id, cfc_id' ℝ A.posInv hA_sa]
      have hcomb : α • (cfc g A.posInv * A.posInv) + γ • cfc g A.posInv = A.posInv := by
        rw [← h1, ← cfc_smul α gz A.posInv hgz_cont, ← cfc_smul γ g A.posInv hg_cont,
          ← cfc_add A.posInv (fun z ↦ α • gz z) (fun z ↦ γ • g z)
            (hgz_cont.const_smul α) (hg_cont.const_smul γ)]
        refine (cfc_congr fun z hz ↦ ?_).trans (cfc_id' ℝ A.posInv hA_sa)
        dsimp only [gz, g, smul_eq_mul]; have hne := contOn_denom_pos hα.le hγ_pos hS z hz
        field_simp [hne]
      simpa [clm_mul_apply, hu_inv] using congrArg (fun T : H →L[ℝ] H ↦ T (A u)) hcomb

/-- Exact Kato-core resolvent representation and uniform operator bounds on $D(A)$ under
$D(A) = D(B^{1/2})$: for every $u \in D(A)$,
$P u = (B^{1/2} A^{-1}) C^{-1} (A u) - \beta Q G^{-1} Q (B^{1/2} A^{-1}) C^{-1} (A u)$,
$\|P u\| \le (2 / \alpha) \|B^{1/2} A^{-1}\| \|A u\|$, and
$\|A (T^{-1} u)\| \le \alpha^{-1} (1 + b_0 \|B^{1/2} A^{-1}\|) \|A u\|$. -/
theorem picardP_and_apply_A_mem_domain_A {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {mA : ℝ}
    (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (u : A.domain) :
    let z : H := baInvHalf A B (picardCInv A α γ (A u))
    picardP A B α β γ (u : H) =
        z - β • picardQ B α β (picardGInv A B α β γ (picardQ B α β z)) ∧
      ‖picardP A B α β γ (u : H)‖ ≤ (2 / α) * ‖baInvHalf A B‖ * ‖A u‖ ∧
      ∃ hTu : picardStepInv A B α β γ (u : H) ∈ B.domain,
        A ⟨picardStepInv A B α β γ (u : H), hdom_BA hTu⟩ =
            picardCInv A α γ (A u) -
              β • abInvHalf A B (picardQ B α β (picardGInv A B α β γ (picardQ B α β z))) ∧
          ‖A ⟨picardStepInv A B α β γ (u : H), hdom_BA hTu⟩‖ ≤
            (1 / α) * (1 + b₀ * ‖baInvHalf A B‖) * ‖A u‖ := by
  intro z
  obtain ⟨hL_norm, hL_eq⟩ := abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀ hAB
  obtain ⟨hBA_eq, -⟩ := baInvHalf_spec hA hmA_pos hmA hdom_eq
  obtain ⟨hQ_norm, -⟩ := norm_picardQ_and_picardSInvHalf_le hB hmB_pos hmB hα hβ
  obtain ⟨_, hGInv_norm, _, _⟩ := bijective_picardG_and_norm_picardGInv_le hA hmA_pos hmA hB
    hmB_pos hmB hdom_BA hb₀ hAB hα.le hβ hγ
  obtain ⟨_, _, _, _, hT_right, hT_left⟩ :=
    isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hα hβ hγ
  obtain ⟨hC_norm, hC_dom⟩ := picardCInv_spec hA hmA_pos hmA hα hγ
  obtain ⟨hxA, hAx_eq, hx_comb⟩ := hC_dom u
  let x : H := picardCInv A α γ (u : H)
  have hxB_half : x ∈ (B.posRpow (1 / 2)).domain := hdom_eq ▸ hxA
  have hz_eq : B.posRpow (1 / 2) ⟨x, hxB_half⟩ = z := by
    dsimp only [z]; rw [← hAx_eq, hBA_eq ⟨x, hxA⟩]
  have hcore : ∀ w : B.domain,
      let wh := B.posRpow (1 / 2) ⟨(w : H), B.domain_le_posRpow_half hB hmB_pos hmB w.2⟩
      picardP A B α β γ (α • (w : H) + γ • A ⟨(w : H), hdom_BA w.2⟩) =
        wh - β • picardQ B α β (picardGInv A B α β γ (picardQ B α β wh)) := fun w ↦ by
    intro wh; let wt : (picardStepOp A B hdom_BA α β γ).domain :=
      ⟨(w : H), mem_picardStepOp_domain hdom_BA α β γ w.2⟩
    have hsplit : α • (w : H) + γ • A ⟨(w : H), hdom_BA w.2⟩ =
        picardStepOp A B hdom_BA α β γ wt - β • B w := by
      rw [picardStepOp_apply A B hdom_BA α β γ wt.2 w.2]; abel
    rw [hsplit, _root_.map_sub, ContinuousLinearMap.map_smul, (hT_left w).2,
      (picardP_apply_B_and_norm_le hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hα hβ hγ w).1]
  obtain ⟨seq, hseq_x, hseq_half⟩ :=
    B.exists_seq_domain_tendsto_posRpow_half hB hmB_pos hmB ⟨x, hxB_half⟩
  have hseq_A : Tendsto (fun n ↦ A ⟨(seq n : H), hdom_BA (seq n).2⟩) atTop (𝓝 (A ⟨x, hxA⟩)) := by
    rw [show (fun n ↦ A ⟨(seq n : H), hdom_BA (seq n).2⟩) = fun n ↦ abInvHalf A B
        (B.posRpow (1 / 2) ⟨(seq n : H), B.domain_le_posRpow_half hB hmB_pos hmB (seq n).2⟩) by
      ext n; rw [hL_eq], (hL_eq ⟨x, hxB_half⟩).symm]
    exact ((abInvHalf A B).continuous.tendsto _).comp hseq_half
  have hlhs_tendsto : Tendsto
      (fun n ↦ picardP A B α β γ (α • (seq n : H) + γ • A ⟨(seq n : H), hdom_BA (seq n).2⟩))
      atTop (𝓝 (picardP A B α β γ (α • x + γ • A ⟨x, hxA⟩))) :=
    ((picardP A B α β γ).continuous.tendsto _).comp
      ((hseq_x.const_smul α).add (hseq_A.const_smul γ))
  let K_op : H →L[ℝ] H := ContinuousLinearMap.id ℝ H -
    β • ((picardQ B α β).comp ((picardGInv A B α β γ).comp (picardQ B α β)))
  have hrhs_tendsto := (K_op.continuous.tendsto (B.posRpow (1 / 2) ⟨x, hxB_half⟩)).comp hseq_half
  rw [show (fun n ↦ picardP A B α β γ
      (α • (seq n : H) + γ • A ⟨(seq n : H), hdom_BA (seq n).2⟩)) =
    fun n ↦ K_op (B.posRpow (1 / 2)
      ⟨(seq n : H), B.domain_le_posRpow_half hB hmB_pos hmB (seq n).2⟩) from
    funext fun n ↦ hcore (seq n)] at hlhs_tendsto
  have hlim_eq := tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  have hPu_eq : picardP A B α β γ (u : H) =
      z - β • picardQ B α β (picardGInv A B α β γ (picardQ B α β z)) := by
    dsimp only [x] at hx_comb hlim_eq; rwa [hx_comb, hz_eq] at hlim_eq
  have hQGQz_norm : ‖β • picardQ B α β (picardGInv A B α β γ (picardQ B α β z))‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    have h1 := (picardQ B α β).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg z))
    have h2 := (picardGInv A B α β γ).le_opNorm _ |>.trans
      ((mul_le_mul hGInv_norm h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have h3 := (picardQ B α β).le_opNorm _ |>.trans
      ((mul_le_mul hQ_norm h2 (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_div_comm, one_mul, Real.mul_self_sqrt hβ.le]))
    exact (mul_le_mul_of_nonneg_left h3 hβ.le).trans_eq
      (by rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul])
  have hz_norm : ‖z‖ ≤ (1 / α) * ‖baInvHalf A B‖ * ‖A u‖ := by
    dsimp only [z]
    exact ((baInvHalf A B).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
      ((picardCInv A α γ).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right hC_norm (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring)
  obtain ⟨hTu, -, -, hATu_eq⟩ := hT_right (u : H)
  have hLz : abInvHalf A B z = picardCInv A α γ (A u) := by
    rw [← hz_eq, hL_eq ⟨x, hxB_half⟩]; exact (pmap_congr_arg rfl _ hxA).trans hAx_eq
  have hATu_rep : A ⟨picardStepInv A B α β γ (u : H), hdom_BA hTu⟩ = picardCInv A α γ (A u) -
      β • abInvHalf A B (picardQ B α β (picardGInv A B α β γ (picardQ B α β z))) := by
    rw [hATu_eq, hPu_eq, _root_.map_sub, ContinuousLinearMap.map_smul, hLz]
  refine ⟨hPu_eq, ?_, hTu, hATu_rep, ?_⟩
  · rw [hPu_eq, show (2 / α) * ‖baInvHalf A B‖ * ‖A u‖ =
      2 * ((1 / α) * ‖baInvHalf A B‖ * ‖A u‖) by ring]
    linarith [norm_sub_le z (β • picardQ B α β (picardGInv A B α β γ (picardQ B α β z))),
      hQGQz_norm, hz_norm]
  · rw [hATu_rep]
    have hC_Au := (picardCInv A α γ).le_opNorm (A u) |>.trans
      (mul_le_mul_of_nonneg_right hC_norm (norm_nonneg _))
    have hL_term : ‖β • abInvHalf A B (picardQ B α β (picardGInv A B α β γ (picardQ B α β z)))‖ ≤
        b₀ * ((1 / α) * ‖baInvHalf A B‖ * ‖A u‖) := by
      rw [← ContinuousLinearMap.map_smul]
      exact (abInvHalf A B).le_opNorm _ |>.trans
        (mul_le_mul hL_norm (hQGQz_norm.trans hz_norm) (norm_nonneg _) hb₀)
    exact (norm_sub_le _ _).trans ((add_le_add hC_Au hL_term).trans_eq (by ring))

/-- Resolvent difference identity for two step operators sharing the same $B$-coefficient $\beta$:
$(P_1 - P_2) y = -(\alpha_1 - \alpha_2) P_1 (T_2^{-1} y) -
(\gamma_1 - \gamma_2) P_1 (A (T_2^{-1} y))$. -/
theorem picardP_sub_picardP_apply {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {mA : ℝ}
    (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {α₁ α₂ β γ₁ γ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (y : H) :
    ∃ hz₂ : picardStepInv A B α₂ β γ₂ y ∈ B.domain,
      picardP A B α₁ β γ₁ y - picardP A B α₂ β γ₂ y =
        -(α₁ - α₂) • picardP A B α₁ β γ₁ (picardStepInv A B α₂ β γ₂ y) -
          (γ₁ - γ₂) • picardP A B α₁ β γ₁ (A ⟨picardStepInv A B α₂ β γ₂ y, hdom_BA hz₂⟩) := by
  obtain ⟨_, _, _, _, _, hT₁_left⟩ :=
    isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hα₁ hβ hγ₁
  obtain ⟨_, _, _, _, hT₂_right, _⟩ :=
    isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hα₂ hβ hγ₂
  obtain ⟨hz₂, hT₂z₂, hP₂z₂, -⟩ := hT₂_right y
  let z₂ : B.domain := ⟨picardStepInv A B α₂ β γ₂ y, hz₂⟩
  let z₂t₁ : (picardStepOp A B hdom_BA α₁ β γ₁).domain :=
    ⟨(z₂ : H), mem_picardStepOp_domain hdom_BA α₁ β γ₁ hz₂⟩
  let z₂t₂ : (picardStepOp A B hdom_BA α₂ β γ₂).domain :=
    ⟨(z₂ : H), mem_picardStepOp_domain hdom_BA α₂ β γ₂ hz₂⟩
  refine ⟨hz₂, ?_⟩
  have hy_decomp : y = picardStepOp A B hdom_BA α₁ β γ₁ z₂t₁ -
      (α₁ - α₂) • (z₂ : H) - (γ₁ - γ₂) • A ⟨(z₂ : H), hdom_BA hz₂⟩ := by
    rw [← hT₂z₂, picardStepOp_apply A B hdom_BA α₂ β γ₂ z₂t₂.2 hz₂,
      picardStepOp_apply A B hdom_BA α₁ β γ₁ z₂t₁.2 hz₂]
    dsimp only [z₂]; module
  conv_lhs => rw [← hP₂z₂]; arg 1; rw [hy_decomp]
  rw [_root_.map_sub, _root_.map_sub, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    (hT₁_left z₂).2]
  dsimp only [z₂]; module

end FunctionalCalculusResolvers

end Papers.arxiv_2201_12345

end
