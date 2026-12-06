module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Molinarolo, "Existence of
   solutions for a singularly perturbed nonlinear non-autonomous transmission problem",
   arXiv:2211.12533, https://arxiv.org/abs/2211.12533. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12533.IntegralFormulation

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 6 (Part I): Exterior `C^{1,α}` Carrier and Auxiliary Transmission Problem (Lemma 6.1)

This module formalizes the local exterior `C^{1,α}` space `ExteriorC1Holder` (`main.tex:133`)
and Lemma 6.1 (`\label{limsyslem}`, `\eqref{aux}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`).

## Main declarations

* `Papers.arxiv_2211_12533.ExteriorC1Holder`: canonical carrier for `C^{1,α}_{loc}(ℝⁿ \ Ω)` with
  pointwise evaluation on `Ωᶜ`, local `ClosureC1Holder` restrictions, and outward normal derivative
  `ExteriorC1Holder.normalDeriv`.
* `Papers.arxiv_2211_12533.singleLayerExterior`, `Papers.arxiv_2211_12533.doubleLayerExterior`,
  `Papers.arxiv_2211_12533.fundamentalSolutionExterior`: exterior layer potentials and fundamental
  solution in `ExteriorC1Holder α Ωi`.
* `Papers.arxiv_2211_12533.IsExteriorAuxTransmissionSol`,
  `Papers.arxiv_2211_12533.existsUnique_exteriorAuxTransmission`:
  Lemma 6.1 (`limsyslem`, `aux`), using the internal ansatz `u^+ = v^+_{Ωi}[φ - μ]`
  (see `README.md#formalization-notes`).

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 133, 568–616):
  Equation `aux` and Lemma 6.1 (`limsyslem`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section ExteriorC1HolderCarrier

/-- Canonical carrier for `C^{1,α}_{loc}(ℝⁿ \ Ω)` (`main.tex:133`): functions on `ℝⁿ \ interior Ω`
(normalized to `0` on `interior Ω` for extensionality) whose restriction to `\overline{U}` lies in
`ClosureC1Holder α U ℝ` for every bounded open `U ⊆ (closure Ω)ᶜ`. -/
structure ExteriorC1Holder {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Pointwise value on `ℝⁿ`, normalized to `0` on `interior Ω`. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Zero normalization inside `interior Ω`. -/
  eq_zero_of_mem_interior : ∀ x ∈ interior Ω, toFun x = 0
  /-- Local `C^{1,α}(\overline{U})` restriction on any bounded open `U ⊆ (closure Ω)ᶜ`. -/
  restrictClosure : ∀ (U : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen U → Bornology.IsBounded U → U ⊆ (closure Ω)ᶜ → ClosureC1Holder α U ℝ
  /-- Pointwise compatibility of `restrictClosure` with `toFun`. -/
  restrictClosure_apply : ∀ U (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUsub : U ⊆ (closure Ω)ᶜ) (z : closure U),
    restrictClosure U hU hUb hUsub z = toFun z.1

namespace ExteriorC1Holder

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

instance : CoeFun (ExteriorC1Holder α Ω) (fun _ ↦ EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨toFun⟩

@[ext]
theorem ext {u v : ExteriorC1Holder α Ω} (h : ∀ x ∉ interior Ω, u x = v x) : u = v := by
  have hfun : u.toFun = v.toFun := funext fun x ↦ by
    by_cases hx : x ∈ interior Ω
    · rw [u.eq_zero_of_mem_interior x hx, v.eq_zero_of_mem_interior x hx]
    · exact h x hx
  cases u with
  | mk f₁ hz₁ r₁ hr₁ =>
    cases v with
    | mk f₂ hz₂ r₂ hr₂ =>
      dsimp only at hfun
      subst hfun
      congr 1
      funext U hU hUb hUsub
      apply ClosureC1Holder.ext; intro z
      rw [hr₁, hr₂]

instance : Zero (ExteriorC1Holder α Ω) where
  zero :=
    { toFun := 0
      eq_zero_of_mem_interior := fun _ _ ↦ rfl
      restrictClosure := fun _ _ _ _ ↦ 0
      restrictClosure_apply := fun _ _ _ _ _ ↦ ClosureC1Holder.zero_apply _ }

instance : Add (ExteriorC1Holder α Ω) where
  add u v :=
    { toFun := u.toFun + v.toFun
      eq_zero_of_mem_interior := fun x hx ↦ by
        simp [u.eq_zero_of_mem_interior x hx, v.eq_zero_of_mem_interior x hx]
      restrictClosure := fun U hU hUb hUsub ↦
        u.restrictClosure U hU hUb hUsub + v.restrictClosure U hU hUb hUsub
      restrictClosure_apply := fun U hU hUb hUsub z ↦ by
        rw [ClosureC1Holder.add_apply, u.restrictClosure_apply, v.restrictClosure_apply,
          Pi.add_apply] }

instance : Neg (ExteriorC1Holder α Ω) where
  neg u :=
    { toFun := -u.toFun
      eq_zero_of_mem_interior := fun x hx ↦ by simp [u.eq_zero_of_mem_interior x hx]
      restrictClosure := fun U hU hUb hUsub ↦ -u.restrictClosure U hU hUb hUsub
      restrictClosure_apply := fun U hU hUb hUsub z ↦ by
        rw [ClosureC1Holder.neg_apply, u.restrictClosure_apply, Pi.neg_apply] }

instance : Sub (ExteriorC1Holder α Ω) where
  sub u v :=
    { toFun := u.toFun - v.toFun
      eq_zero_of_mem_interior := fun x hx ↦ by
        simp [u.eq_zero_of_mem_interior x hx, v.eq_zero_of_mem_interior x hx]
      restrictClosure := fun U hU hUb hUsub ↦
        u.restrictClosure U hU hUb hUsub - v.restrictClosure U hU hUb hUsub
      restrictClosure_apply := fun U hU hUb hUsub z ↦ by
        rw [ClosureC1Holder.sub_apply, u.restrictClosure_apply, v.restrictClosure_apply,
          Pi.sub_apply] }

instance : SMul ℝ (ExteriorC1Holder α Ω) where
  smul c u :=
    { toFun := c • u.toFun
      eq_zero_of_mem_interior := fun x hx ↦ by simp [u.eq_zero_of_mem_interior x hx]
      restrictClosure := fun U hU hUb hUsub ↦ c • u.restrictClosure U hU hUb hUsub
      restrictClosure_apply := fun U hU hUb hUsub z ↦ by
        rw [ClosureC1Holder.smul_apply, u.restrictClosure_apply, Pi.smul_apply] }

instance : SMul ℕ (ExteriorC1Holder α Ω) where
  smul m u := (m : ℝ) • u

instance : SMul ℤ (ExteriorC1Holder α Ω) where
  smul m u := (m : ℝ) • u

@[simp] theorem zero_apply (x : EuclideanSpace ℝ (Fin n)) : (0 : ExteriorC1Holder α Ω) x = 0 := rfl
@[simp] theorem add_apply (u v : ExteriorC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (u + v) x = u x + v x := rfl
@[simp] theorem neg_apply (u : ExteriorC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (-u) x = -u x := rfl
@[simp] theorem sub_apply (u v : ExteriorC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (u - v) x = u x - v x := rfl
@[simp] theorem smul_apply (c : ℝ) (u : ExteriorC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (c • u) x = c * u x := rfl

@[simp] theorem restrictClosure_zero (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUsub : U ⊆ (closure Ω)ᶜ) :
    (0 : ExteriorC1Holder α Ω).restrictClosure U hU hUb hUsub = 0 := rfl

@[simp] theorem restrictClosure_add (u v : ExteriorC1Holder α Ω)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUsub : U ⊆ (closure Ω)ᶜ) :
    (u + v).restrictClosure U hU hUb hUsub =
      u.restrictClosure U hU hUb hUsub + v.restrictClosure U hU hUb hUsub := rfl

@[simp] theorem restrictClosure_sub (u v : ExteriorC1Holder α Ω)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUsub : U ⊆ (closure Ω)ᶜ) :
    (u - v).restrictClosure U hU hUb hUsub =
      u.restrictClosure U hU hUb hUsub - v.restrictClosure U hU hUb hUsub := rfl

@[simp] theorem restrictClosure_smul (c : ℝ) (u : ExteriorC1Holder α Ω)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUsub : U ⊆ (closure Ω)ᶜ) :
    (c • u).restrictClosure U hU hUb hUsub = c • u.restrictClosure U hU hUb hUsub := rfl

instance : AddCommGroup (ExteriorC1Holder α Ω) where
  add_assoc a b c := ext fun x _ ↦ add_assoc (a x) (b x) (c x)
  zero_add a := ext fun x _ ↦ zero_add (a x)
  add_zero a := ext fun x _ ↦ add_zero (a x)
  nsmul m a := (m : ℝ) • a
  nsmul_zero a := ext fun x _ ↦ by change ((0 : ℕ) : ℝ) * a x = 0; simp
  nsmul_succ m a := ext fun x _ ↦ by
    change ((m + 1 : ℕ) : ℝ) * a x = (m : ℝ) * a x + a x; push_cast; ring
  zsmul m a := (m : ℝ) • a
  zsmul_zero' a := ext fun x _ ↦ by change ((0 : ℤ) : ℝ) * a x = 0; simp
  zsmul_succ' m a := ext fun x _ ↦ by
    change ((Nat.succ m : ℤ) : ℝ) * a x = (m : ℝ) * a x + a x; push_cast; ring
  zsmul_neg' m a := ext fun x _ ↦ by
    change (Int.negSucc m : ℝ) * a x = -(((m + 1 : ℕ) : ℝ) * a x); push_cast; ring
  neg_add_cancel a := ext fun x _ ↦ neg_add_cancel (a x)
  add_comm a b := ext fun x _ ↦ add_comm (a x) (b x)
  sub_eq_add_neg a b := ext fun x _ ↦ sub_eq_add_neg (a x) (b x)

instance : Module ℝ (ExteriorC1Holder α Ω) where
  one_smul a := ext fun x _ ↦ one_mul (a x)
  mul_smul r s a := ext fun x _ ↦ mul_assoc r s (a x)
  smul_zero r := ext fun _ _ ↦ mul_zero r
  smul_add r a b := ext fun x _ ↦ mul_add r (a x) (b x)
  add_smul r s a := ext fun x _ ↦ add_mul r s (a x)
  zero_smul a := ext fun x _ ↦ zero_mul (a x)

private def canonicalShellRadius (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : ℝ :=
  max (hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).choose 0 + 1

private lemma canonicalShellRadius_pos
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    0 < canonicalShellRadius hΩ := by
  dsimp only [canonicalShellRadius]; positivity

private lemma closure_subset_canonicalShellBall
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    closure Ω ⊆ Metric.ball 0 (canonicalShellRadius hΩ) := by
  let hR₀ := (hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).choose_spec
  refine (closure_minimal hR₀ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr ?_
  have hx0 := mem_closedBall_zero_iff.mp hx
  dsimp only [canonicalShellRadius]
  linarith [le_max_left
    (hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).choose 0]

theorem frontier_subset_closure_shell
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hcl : closure Ω ⊆ Metric.ball 0 R) :
    frontier Ω ⊆ closure (Metric.ball 0 R \ closure Ω) := fun x hx ↦ by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hnot : x ∉ interior (closure Ω) := by
    rw [(isC1Domain_of_isBoundedCkHolderDomain hΩ).interior_closure_eq, ← hΩ.isOpen.interior_eq]
    exact hx.2
  rw [interior_eq_compl_closure_compl, mem_compl_iff, not_not] at hnot
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hcl (frontier_subset_closure hx))
  obtain ⟨y, hyc, hyd⟩ := Metric.mem_closure_iff.mp hnot (min δ (R - ‖x‖))
    (lt_min hδ (by linarith))
  refine ⟨y, ⟨mem_ball_zero_iff.mpr ?_, hyc⟩, hyd.trans_le (min_le_left _ _)⟩
  have htri := norm_add_le (y - x) x
  rw [sub_add_cancel, ← dist_eq_norm, dist_comm] at htri
  linarith [hyd.trans_le (min_le_right δ (R - ‖x‖))]

theorem sdiff_closure_subset_compl {n : ℕ} (A Ω : Set (EuclideanSpace ℝ (Fin n))) :
    A \ closure Ω ⊆ (closure Ω)ᶜ :=
  fun _ hx ↦ hx.2

private lemma shell_subset_shell {n : ℕ} {R₁ R₂ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : R₁ ≤ R₂) :
    Metric.ball 0 R₁ \ closure Ω ⊆ Metric.ball 0 R₂ \ closure Ω :=
  fun _ hx ↦ ⟨ball_subset_ball h hx.1, hx.2⟩

private lemma lipWith_inclusion_frontier_shell
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    LipschitzWith 1
      (Set.inclusion (frontier_subset_closure_shell hΩ (closure_subset_canonicalShellBall hΩ))) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [Subtype.dist_eq]

private lemma alpha_le_one_of_domain
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, hγ₁, _⟩
  exact hγ₁

/-- Outward-to-`Ω` normal derivative `ν_Ω · ∇ u` in `C^{0,α}(∂Ω)` for `u : ExteriorC1Holder α Ω`,
defined directly via restriction to the canonical enclosing shell. -/
def normalDeriv (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ExteriorC1Holder α Ω) : TauCeti.HolderSpace α (frontier Ω) ℝ :=
  let R := canonicalShellRadius hΩ
  let Ush := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure Ω
  let uSh := u.restrictClosure Ush (isOpen_ball.sdiff isClosed_closure)
    (isBounded_ball.subset sdiff_subset) (sdiff_closure_subset_compl _ _)
  let hsub := frontier_subset_closure_shell hΩ (closure_subset_canonicalShellBall hΩ)
  let gradFr := TauCeti.HolderSpace.compLipschitzL (Set.inclusion hsub)
    (lipWith_inclusion_frontier_shell hΩ) uSh.gradHolder
  let νH := c1OutwardNormalHolder (alpha_le_one_of_domain hΩ) hΩ
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂ gradFr νH

/-- On any enclosing shell `Metric.ball 0 R \ closure Ω`, `u.normalDeriv hΩ` agrees with
`(u.restrictClosure (ball 0 R \ closure Ω) ...).gradHolder` evaluated on `ν_Ω`. -/
theorem normalDeriv_eq_shell_gradHolder
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ExteriorC1Holder α Ω) {R : ℝ} (hcl : closure Ω ⊆ Metric.ball 0 R)
    (z : frontier Ω) :
    u.normalDeriv hΩ z =
      (u.restrictClosure (Metric.ball 0 R \ closure Ω) (isOpen_ball.sdiff isClosed_closure)
        (isBounded_ball.subset sdiff_subset) (sdiff_closure_subset_compl _ _)).gradHolder
        ⟨z.1, frontier_subset_closure_shell hΩ hcl z.2⟩
        (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1) := by
  let R₀ := canonicalShellRadius hΩ
  let hcl₀ := closure_subset_canonicalShellBall hΩ
  let U₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \ closure Ω
  let U₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure Ω
  let u₀ := u.restrictClosure U₀ (isOpen_ball.sdiff isClosed_closure)
    (isBounded_ball.subset sdiff_subset) (sdiff_closure_subset_compl _ _)
  let u₁ := u.restrictClosure U₁ (isOpen_ball.sdiff isClosed_closure)
    (isBounded_ball.subset sdiff_subset) (sdiff_closure_subset_compl _ _)
  dsimp only [normalDeriv]
  rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    TauCeti.HolderSpace.compLipschitzL_apply, c1OutwardNormalHolder_apply]
  congr 1
  let Rm := min R₀ R
  have hcl_m : closure Ω ⊆ Metric.ball 0 Rm := fun x hx ↦
    mem_ball_zero_iff.mpr (lt_min (mem_ball_zero_iff.mp (hcl₀ hx)) (mem_ball_zero_iff.mp (hcl hx)))
  let Um := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Rm \ closure Ω
  have hUm_open : IsOpen Um := isOpen_ball.sdiff isClosed_closure
  have hUm0 : Um ⊆ U₀ := shell_subset_shell (min_le_left _ _)
  have hUm1 : Um ⊆ U₁ := shell_subset_shell (min_le_right _ _)
  have hrest : ClosureC1Holder.restrictCLM hUm_open hUm0 u₀ =
      ClosureC1Holder.restrictCLM hUm_open hUm1 u₁ := by
    apply ClosureC1Holder.ext; intro w
    dsimp only [u₀, u₁]
    rw [ClosureC1Holder.restrictCLM_apply, ClosureC1Holder.restrictCLM_apply,
      u.restrictClosure_apply, u.restrictClosure_apply]
  have hz_m := frontier_subset_closure_shell hΩ hcl_m z.2
  have hg := congrArg (fun v : ClosureC1Holder α Um ℝ ↦ v.gradHolder ⟨z.1, hz_m⟩) hrest
  rwa [ClosureC1Holder.gradHolder_restrictCLM_apply,
    ClosureC1Holder.gradHolder_restrictCLM_apply] at hg

@[simp]
theorem normalDeriv_zero (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (0 : ExteriorC1Holder α Ω).normalDeriv hΩ = 0 := by
  ext z
  rw [normalDeriv_eq_shell_gradHolder hΩ 0 (closure_subset_canonicalShellBall hΩ) z,
    restrictClosure_zero, ClosureC1Holder.gradHolder_zero, TauCeti.HolderSpace.zero_apply,
    _root_.zero_apply, TauCeti.HolderSpace.zero_apply]

theorem normalDeriv_add (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u v : ExteriorC1Holder α Ω) :
    (u + v).normalDeriv hΩ = u.normalDeriv hΩ + v.normalDeriv hΩ := by
  ext z
  simp only [TauCeti.HolderSpace.add_apply,
    normalDeriv_eq_shell_gradHolder hΩ _ (closure_subset_canonicalShellBall hΩ) z,
    restrictClosure_add, ClosureC1Holder.gradHolder_add, _root_.add_apply]

theorem normalDeriv_sub (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u v : ExteriorC1Holder α Ω) :
    (u - v).normalDeriv hΩ = u.normalDeriv hΩ - v.normalDeriv hΩ := by
  ext z
  simp only [TauCeti.HolderSpace.sub_apply,
    normalDeriv_eq_shell_gradHolder hΩ _ (closure_subset_canonicalShellBall hΩ) z,
    restrictClosure_sub, ClosureC1Holder.gradHolder_sub, _root_.sub_apply]

theorem normalDeriv_smul (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (c : ℝ) (u : ExteriorC1Holder α Ω) :
    (c • u).normalDeriv hΩ = c • u.normalDeriv hΩ := by
  ext z
  simp only [TauCeti.HolderSpace.smul_apply,
    normalDeriv_eq_shell_gradHolder hΩ _ (closure_subset_canonicalShellBall hΩ) z,
    restrictClosure_smul, ClosureC1Holder.gradHolder_smul, _root_.smul_apply,
    smul_eq_mul]

/-- Every `u : ExteriorC1Holder α Ω` is continuous on `Ωᶜ`. -/
theorem continuousOn_compl (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ExteriorC1Holder α Ω) : ContinuousOn u Ωᶜ := fun x hx ↦ by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max (max R₀ 0) ‖x‖ + 1
  have hcl : closure Ω ⊆ Metric.ball 0 R :=
    (closure_minimal hR₀ isClosed_closedBall).trans fun y hy ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hy).trans_lt (by
        dsimp only [R]; linarith [le_max_left R₀ 0, le_max_left (max R₀ 0) ‖x‖]))
  let Ush := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure Ω
  let uSh := u.restrictClosure Ush (isOpen_ball.sdiff isClosed_closure)
    (isBounded_ball.subset sdiff_subset) (sdiff_closure_subset_compl _ _)
  have hcont_sh : ContinuousOn u (closure Ush) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (uSh.valHolder.continuous.congr fun q ↦ by
        change uSh.valHolder q = u q.1
        dsimp only [uSh]
        rw [ClosureC1Holder.valHolder_apply, u.restrictClosure_apply])
  have hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    mem_ball_zero_iff.mpr (by dsimp only [R]; linarith [le_max_right (max R₀ 0) ‖x‖])
  have hmem_cl : ∀ y ∈ Ωᶜ ∩ Metric.ball 0 R, y ∈ closure Ush := fun y ⟨hyc, hyb⟩ ↦ by
    by_cases hy_cl : y ∈ (closure Ω)ᶜ
    · exact subset_closure ⟨hyb, hy_cl⟩
    · exact frontier_subset_closure_shell hΩ hcl
        ⟨not_not.mp hy_cl, hΩ.isOpen.interior_eq.symm ▸ hyc⟩
  exact (hcont_sh x (hmem_cl x ⟨hx, hxR⟩)).mono_left
    (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
      (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hxR)) hmem_cl))

end ExteriorC1Holder

private lemma exists_enclosing_ball_ext {n : ℕ}
    {U Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) (hΩb : Bornology.IsBounded Ωi) :
    ∃ R : ℝ, 0 < R ∧ closure U ⊆ Metric.ball 0 R ∧ closure Ωi ⊆ Metric.ball 0 R := by
  obtain ⟨R₁, hR₁⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨R₂, hR₂⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max (max R₁ R₂) 0 + 1
  refine ⟨R, by positivity, ?_, ?_⟩
  · refine (closure_minimal hR₁ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr ?_
    linarith [mem_closedBall_zero_iff.mp hx, le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
  · refine (closure_minimal hR₂ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr ?_
    linarith [mem_closedBall_zero_iff.mp hx, le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]

private lemma subset_shell_of_compl_ext {n : ℕ}
    {U Ωi : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hclU : closure U ⊆ Metric.ball 0 R) (hUsub : U ⊆ (closure Ωi)ᶜ) :
    U ⊆ Metric.ball 0 R \ closure Ωi :=
  fun _ hx ↦ ⟨hclU (subset_closure hx), hUsub hx⟩

private lemma zero_notMem_closure_of_compl {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi U : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (hUsub : U ⊆ (closure Ωi)ᶜ) : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure U :=
  fun h0 ↦ disjoint_left.mp
    ((Disjoint.closure_left (disjoint_left.mpr fun _ hwU hwO ↦
      hUsub hwU (subset_closure hwO)) hdom.hΩi.isOpen)) h0 hdom.h0_mem_Ωi

private lemma two_le_of_hn {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    2 ≤ n := by have := hdom.hn; omega

/-- Exterior single-layer potential `v^-_{Ωi}[μ] ∈ ExteriorC1Holder α Ωi`. -/
def singleLayerExterior {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : TauCeti.HolderSpace α (frontier Ωi) ℝ) : ExteriorC1Holder α Ωi where
  toFun x := by
    classical
    exact if x ∈ interior Ωi then 0
      else singleLayerPotential Ωi (extFrontierFun Ωi fun w ↦ μ w) x
  eq_zero_of_mem_interior x hx := by classical exact ite_eq_left hx
  restrictClosure U hU hUb hUsub :=
    let hb := exists_enclosing_ball_ext hUb hdom.hΩi.isBounded
    ClosureC1Holder.restrictCLM hU (subset_shell_of_compl_ext hb.choose_spec.2.1 hUsub)
      (singleLayerMinusShellCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        hb.choose_spec.1 hb.choose_spec.2.2 μ).toClosureC1Holder
  restrictClosure_apply U hU hUb hUsub z := by
    have hz_not_int : z.1 ∉ interior Ωi := fun hint ↦
      disjoint_left.mp ((Disjoint.closure_left (disjoint_left.mpr fun w hwU hwO ↦
        hUsub hwU (subset_closure (interior_subset hwO))) isOpen_interior)) z.2 hint
    dsimp only
    rw [ClosureC1Holder.restrictCLM_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
      singleLayerMinusShellCLM_apply]
    classical exact (ite_eq_right hz_not_int).symm

theorem singleLayerExterior_apply_compl {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : TauCeti.HolderSpace α (frontier Ωi) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ωiᶜ) :
    singleLayerExterior hdom μ x = singleLayerPotential Ωi (extFrontierFun Ωi fun w ↦ μ w) x := by
  have hnot : x ∉ interior Ωi := fun hint ↦ hx (interior_subset hint)
  classical
  change (if x ∈ interior Ωi then 0 else _) = _
  exact ite_eq_right hnot

theorem frontier_subset_compl_of_isOpen {E : Type*} [TopologicalSpace E] {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ frontier U) : x ∈ Uᶜ := fun hm ↦ by
  rw [hU.frontier_eq] at hx
  exact hx.2 hm

theorem harmonicOnNhd_interior_of_open {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd f (interior U) :=
  fun x hx ↦ hf x (by rwa [hU.interior_eq] at hx)

theorem singleLayerExterior_frontier {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : TauCeti.HolderSpace α (frontier Ωi) ℝ) (t : frontier Ωi) :
    singleLayerExterior hdom μ t.1 =
      singleLayerBoundaryCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ t := by
  rw [singleLayerExterior_apply_compl hdom μ (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2),
    singleLayerBoundaryCLE_apply, singleLayerBoundaryOp_def]

private lemma exists_enclosing_ball_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    ∃ R : ℝ, 0 < R ∧ closure Ωi ⊆ Metric.ball 0 R := by
  obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨max R₀ 0 + 1, by positivity,
    (closure_minimal hR₀ isClosed_closedBall).trans fun _ hx ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [le_max_left R₀ 0]))⟩

theorem normalDeriv_singleLayerExterior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : TauCeti.HolderSpace α (frontier Ωi) ℝ) (t : frontier Ωi) :
    (singleLayerExterior hdom μ).normalDeriv hdom.hΩi t =
      (2 : ℝ)⁻¹ * μ t + adjointDoubleLayerCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ t := by
  obtain ⟨R, hR, hcl⟩ := exists_enclosing_ball_inner hdom
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (two_le_of_hn hdom) le_rfl
      hdom.hα₀.le hdom.hα₁.le hR 0) hdom.hΩi hcl
  let vSh := singleLayerMinusShellCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hR hcl μ
  have hrest_eq : (singleLayerExterior hdom μ).restrictClosure (Metric.ball 0 R \ closure Ωi)
      (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
      (ExteriorC1Holder.sdiff_closure_subset_compl _ _) = vSh.toClosureC1Holder := by
    apply ClosureC1Holder.ext; rintro ⟨x, hx⟩
    rw [(singleLayerExterior hdom μ).restrictClosure_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply, singleLayerMinusShellCLM_apply,
      singleLayerExterior_apply_compl hdom μ]
    rw [closure_sdiff_closure_of_isC1Domain
      (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR) hdom.hC1i hcl] at hx
    exact hx.2
  rw [ExteriorC1Holder.normalDeriv_eq_shell_gradHolder hdom.hΩi _ hcl t, hrest_eq]
  have hnd := normalDeriv_singleLayerMinusShellCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hR hcl
    hΩsh μ t
  have hnorm_neg : TauCeti.PDE.c1OutwardNormal hdom.hn_pos (Metric.ball 0 R \ closure Ωi) t.1 =
      -TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1 :=
    c1OutwardNormal_sdiff_closure_inner (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
      hdom.hC1i hcl t.2
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq,
    hnorm_neg, map_neg] at hnd
  linarith

/-- Exterior double-layer potential `w^-_{Ωi}[μ] ∈ ExteriorC1Holder α Ωi`. -/
def doubleLayerExterior {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : BoundaryC1Holder α Ωi) : ExteriorC1Holder α Ωi where
  toFun x := by
    classical
    exact if hx : x ∈ frontier Ωi then
      -(2 : ℝ)⁻¹ * μ ⟨x, hx⟩ + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ ⟨x, hx⟩
    else if x ∈ (closure Ωi)ᶜ then
      doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ w) x
    else 0
  eq_zero_of_mem_interior x hx := by
    have hnf : x ∉ frontier Ωi := fun hf ↦ hf.2 hx
    have hnc : x ∉ (closure Ωi)ᶜ := fun hc ↦ hc (subset_closure (interior_subset hx))
    classical rw [dite_eq_right hnf, ite_eq_right hnc]
  restrictClosure U hU hUb hUsub :=
    (doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hU hUb hUsub μ).toClosureC1Holder
  restrictClosure_apply U hU hUb hUsub z := by
    rw [HarmonicClosureC1Holder.toClosureC1Holder_apply]
    classical
    by_cases hzf : z.1 ∈ frontier Ωi
    · rw [dite_eq_left hzf,
        doubleLayerMinusOnCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hU hUb hUsub
          μ hzf]
    · have hz_not_int : z.1 ∉ interior Ωi := fun hint ↦
        disjoint_left.mp ((Disjoint.closure_left (disjoint_left.mpr fun w hwU hwO ↦
          hUsub hwU (subset_closure (interior_subset hwO))) isOpen_interior)) z.2 hint
      have hzc : z.1 ∈ (closure Ωi)ᶜ := fun hm ↦ hzf ⟨hm, hz_not_int⟩
      rw [dite_eq_right hzf, ite_eq_left hzc,
        doubleLayerMinusOnCLM_apply_of_compl_closure hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hU hUb
          hUsub μ hzc]

theorem doubleLayerExterior_apply_compl_closure {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : BoundaryC1Holder α Ωi) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closure Ωi)ᶜ) :
    doubleLayerExterior hdom μ x =
      doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ w) x := by
  have hnf : x ∉ frontier Ωi := fun hf ↦ hx (frontier_subset_closure hf)
  classical
  change (if h : x ∈ frontier Ωi then _ else if x ∈ (closure Ωi)ᶜ then _ else 0) = _
  rw [dite_eq_right hnf, ite_eq_left hx]

theorem doubleLayerExterior_frontier {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    doubleLayerExterior hdom μ t.1 =
      -(2 : ℝ)⁻¹ * μ t + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ t := by
  classical
  change (if h : t.1 ∈ frontier Ωi then _ else _) = _
  rw [dite_eq_left t.2]

theorem normalDeriv_doubleLayerExterior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    (doubleLayerExterior hdom μ).normalDeriv hdom.hΩi t =
      doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ t := by
  obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hcl : closure Ωi ⊆ Metric.ball 0 R :=
    (closure_minimal hR₀ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [le_max_left R₀ 0]))
  rw [ExteriorC1Holder.normalDeriv_eq_shell_gradHolder hdom.hΩi _ hcl t,
    doubleLayerMinusNormalDerivCLM_apply]
  dsimp only [doubleLayerExterior]
  rw [← HarmonicClosureC1Holder.gradHolder_eq]
  exact gradHolder_doubleLayerMinusOnCLM_normal hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
    (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
    (ExteriorC1Holder.sdiff_closure_subset_compl _ _) μ t _

/-- Fundamental solution `S_n|_{Ωiᶜ} ∈ ExteriorC1Holder α Ωi`. -/
def fundamentalSolutionExterior {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) : ExteriorC1Holder α Ωi where
  toFun x := by
    classical
    exact if x ∈ interior Ωi then 0 else laplaceFundamentalSolution n x
  eq_zero_of_mem_interior x hx := by classical exact ite_eq_left hx
  restrictClosure U hU hUb hUsub :=
    (laplaceFundamentalSolutionClosureC1Holder hU hUb hdom.hα_le_one
      (zero_notMem_closure_of_compl hdom hUsub)).toClosureC1Holder
  restrictClosure_apply U hU hUb hUsub z := by
    have hz_not : z.1 ∉ interior Ωi := fun hint ↦
      disjoint_left.mp ((Disjoint.closure_left (disjoint_left.mpr fun w hwU hwO ↦
        hUsub hwU (subset_closure (interior_subset hwO))) isOpen_interior)) z.2 hint
    rw [HarmonicClosureC1Holder.toClosureC1Holder_apply,
      laplaceFundamentalSolutionClosureC1Holder_apply]
    classical exact (ite_eq_right hz_not).symm

theorem fundamentalSolutionExterior_apply_compl {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ωiᶜ) :
    fundamentalSolutionExterior hdom x = laplaceFundamentalSolution n x := by
  have hnot : x ∉ interior Ωi := fun hint ↦ hx (interior_subset hint)
  classical
  change (if x ∈ interior Ωi then 0 else _) = _
  exact ite_eq_right hnot

theorem normalDeriv_fundamentalSolutionExterior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (t : frontier Ωi) :
    (fundamentalSolutionExterior hdom).normalDeriv hdom.hΩi t =
      fderiv ℝ (laplaceFundamentalSolution n) t.1
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) := by
  obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hcl : closure Ωi ⊆ Metric.ball 0 R :=
    (closure_minimal hR₀ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [le_max_left R₀ 0]))
  rw [ExteriorC1Holder.normalDeriv_eq_shell_gradHolder hdom.hΩi _ hcl t]
  dsimp only [fundamentalSolutionExterior]
  rw [← HarmonicClosureC1Holder.gradHolder_eq,
    gradHolder_laplaceFundamentalSolutionClosureC1Holder_apply]

end ExteriorC1HolderCarrier

section Lemma6_1

/-- Auxiliary exterior linear transmission problem `\eqref{aux}` of Lemma 6.1 (`\label{limsyslem}`).
-/
def IsExteriorAuxTransmissionSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (lam : ℝ) (f₁ : BoundaryC1Holder α Ωi) (f₂ : TauCeti.HolderSpace α (frontier Ωi) ℝ)
    (uMinus : ExteriorC1Holder α Ωi) (uPlus : ClosureC1Holder α Ωi ℝ) : Prop :=
  HarmonicOnNhd uMinus (closure Ωi)ᶜ ∧
  HarmonicOnNhd uPlus.extZero Ωi ∧
  (∀ t : frontier Ωi, uMinus t.1 = lam * uPlus ⟨t.1, frontier_subset_closure t.2⟩ + f₁ t) ∧
  (∀ t : frontier Ωi,
    uMinus.normalDeriv hdom.hΩi t -
      uPlus.gradHolder ⟨t.1, frontier_subset_closure t.2⟩
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) = f₂ t) ∧
  Tendsto uMinus (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)

theorem isExteriorAuxTransmissionSol_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (lam : ℝ) (f₁ : BoundaryC1Holder α Ωi) (f₂ : TauCeti.HolderSpace α (frontier Ωi) ℝ)
    (uMinus : ExteriorC1Holder α Ωi) (uPlus : ClosureC1Holder α Ωi ℝ) :
    IsExteriorAuxTransmissionSol hdom lam f₁ f₂ uMinus uPlus ↔
      HarmonicOnNhd uMinus (closure Ωi)ᶜ ∧
      HarmonicOnNhd uPlus.extZero Ωi ∧
      (∀ t : frontier Ωi, uMinus t.1 = lam * uPlus ⟨t.1, frontier_subset_closure t.2⟩ + f₁ t) ∧
      (∀ t : frontier Ωi,
        uMinus.normalDeriv hdom.hΩi t -
          uPlus.gradHolder ⟨t.1, frontier_subset_closure t.2⟩
            (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) = f₂ t) ∧
      Tendsto uMinus (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  rw [IsExteriorAuxTransmissionSol]

/-- Every exterior harmonic `C^{1,α}` function tending to `0` at infinity is automatically
harmonic at infinity (`IsHarmonicAtInfinity`) and uniquely represented via `innerBoundaryRepCLE`.
-/
theorem exterior_eq_doubleLayer_add_fundamentalSolution {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (u : ExteriorC1Holder α Ωi) (hu_harm : HarmonicOnNhd u (closure Ωi)ᶜ)
    (hu_lim : Tendsto u (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) :
    ∃! p : BoundaryC1HolderZero α Ωi × ℝ,
      u = doubleLayerExterior hdom p.1.toBoundaryC1Holder +
        p.2 • fundamentalSolutionExterior hdom := by
  obtain ⟨R, hR, hcl⟩ := exists_enclosing_ball_inner hdom
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (two_le_of_hn hdom) le_rfl
      hdom.hα₀.le hdom.hα₁.le hR 0) hdom.hΩi hcl
  let uSh := u.restrictClosure (Metric.ball 0 R \ closure Ωi)
    (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
    (ExteriorC1Holder.sdiff_closure_subset_compl _ _)
  let tr_i : BoundaryC1Holder α Ωi :=
    (BoundaryC1Holder.twoBoundaryCLE
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (two_le_of_hn hdom) le_rfl
        hdom.hα₀.le hdom.hα₁.le hR 0) hdom.hΩi hcl
      (BoundaryC1Holder.ofClosureC1HolderCLM hΩsh uSh)).2
  have htr_apply : ∀ t : frontier Ωi, tr_i t = u t.1 := fun t ↦ by
    dsimp only [tr_i, uSh]
    rw [BoundaryC1Holder.twoBoundaryCLE_apply_snd, BoundaryC1Holder.ofClosureC1HolderCLM_apply,
      u.restrictClosure_apply]
  let p₀ := (innerBoundaryRepCLE hdom).symm tr_i
  let w : ExteriorC1Holder α Ωi :=
    doubleLayerExterior hdom p₀.1.toBoundaryC1Holder + p₀.2 • fundamentalSolutionExterior hdom
  have hw_harm : HarmonicOnNhd w (closure Ωi)ᶜ := fun x hx ↦ by
    have hev : (w : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦
        doubleLayerPotential hdom.hn_pos Ωi
          (extFrontierFun Ωi fun z ↦ p₀.1.toBoundaryC1Holder z) y +
          p₀.2 * laplaceFundamentalSolution n y := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
        doubleLayerExterior_apply_compl_closure hdom _ hy,
        fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hy (subset_closure ho))]
    refine (harmonicAt_congr_nhds hev.symm).mp ?_
    exact (doubleLayer_harmonicOnNhd hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi p₀.1.toBoundaryC1Holder x
      (fun hf ↦ hx (frontier_subset_closure hf))).add
      ((harmonicAt_laplaceFundamentalSolution n
        (by rintro rfl; exact hx (subset_closure hdom.h0_mem_Ωi))).const_smul)
  have hw_lim : Tendsto w (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    have h1 := (doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      p₀.1.toBoundaryC1Holder).tendsto_zero hdom.hn
    have h2 : Tendsto (fun x ↦ p₀.2 * laplaceFundamentalSolution n x) (cocompact _) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_laplaceFundamentalSolution_atTop hdom.hn).const_mul p₀.2
    have h12 : Tendsto
        (fun x ↦ doubleLayerPotential hdom.hn_pos Ωi
            (extFrontierFun Ωi fun w ↦ p₀.1.toBoundaryC1Holder w) x +
          p₀.2 * laplaceFundamentalSolution n x)
        (cocompact _) (𝓝 0) := by
      simpa using h1.add h2
    refine h12.congr' ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
      (eventually_ge_atTop R)] with x hx
    have hxc : x ∈ (closure Ωi)ᶜ := fun hm ↦ by linarith [mem_ball_zero_iff.mp (hcl hm)]
    rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
      doubleLayerExterior_apply_compl_closure hdom _ hxc,
      fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hxc (subset_closure ho))]
  have hbdry : EqOn u w (frontier Ωi) := fun x hx ↦ by
    have hp := congrArg (fun φ : BoundaryC1Holder α Ωi ↦ φ ⟨x, hx⟩)
      ((innerBoundaryRepCLE hdom).apply_symm_apply tr_i)
    rw [innerBoundaryRepCLE_apply, htr_apply ⟨x, hx⟩] at hp
    rw [← hp, ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
      doubleLayerExterior_frontier hdom p₀.1.toBoundaryC1Holder ⟨x, hx⟩,
      BoundaryC1HolderZero.toBoundaryC1Holder_apply,
      fundamentalSolutionExterior_apply_compl hdom
        (fun ho ↦ by have h := hx; rw [hdom.hΩi.isOpen.frontier_eq] at h; exact h.2 ho)]
  have heq_compl : EqOn u w Ωiᶜ :=
    eqOn_exterior_of_harmonicOnNhd_tendsto_zero hdom.hn_pos hdom.hΩi.isOpen hdom.hΩi.isBounded
      (u.continuousOn_compl hdom.hΩi) (w.continuousOn_compl hdom.hΩi) hu_harm hw_harm hu_lim
      hw_lim hbdry
  have hu_eq_w : u = w := ExteriorC1Holder.ext fun x hx ↦
    heq_compl (by rwa [hdom.hΩi.isOpen.interior_eq] at hx)
  refine ⟨p₀, hu_eq_w, fun q hq ↦ (innerBoundaryRepCLE hdom).injective ?_⟩
  ext t
  rw [innerBoundaryRepCLE_apply, (innerBoundaryRepCLE hdom).apply_symm_apply, htr_apply t]
  have hqt := congrArg (fun v : ExteriorC1Holder α Ωi ↦ v t.1) hq
  rw [hqt, ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
    doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
    fundamentalSolutionExterior_apply_compl hdom
      (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2)]

theorem isHarmonicAtInfinity_of_exterior_tendsto_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (u : ExteriorC1Holder α Ωi) (hu_harm : HarmonicOnNhd u (closure Ωi)ᶜ)
    (hu_lim : Tendsto u (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) :
    IsHarmonicAtInfinity u := by
  obtain ⟨⟨μ, ξ⟩, hu_eq, _⟩ := exterior_eq_doubleLayer_add_fundamentalSolution hdom u hu_harm hu_lim
  obtain ⟨R, hR, hcl⟩ := exists_enclosing_ball_inner hdom
  have hinf := (doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
    μ.toBoundaryC1Holder).add ((isHarmonicAtInfinity_laplaceFundamentalSolution n).smul ξ)
  obtain ⟨v, hv_harm, hv_eq⟩ := isHarmonicAtInfinity_iff.mp hinf
  refine isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm, ?_⟩
  filter_upwards [hv_eq, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hR)),
    self_mem_nhdsWithin] with y hyv hyb hy_ne
  have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy_ne
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hR_lt : R < ‖(‖y‖ ^ 2)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hyn.ne', mul_one]
    exact (lt_inv_comm₀ hyn hR).mp (by simpa [Metric.mem_ball, dist_zero_right] using hyb)
  have hxc : (‖y‖ ^ 2)⁻¹ • y ∈ (closure Ωi)ᶜ :=
    fun hm ↦ by linarith [mem_ball_zero_iff.mp (hcl hm)]
  rw [hyv, InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq _ hy0,
    InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hy0, hu_eq]
  simp only [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, doubleLayerExterior_apply_compl_closure hdom _ hxc,
    fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hxc (subset_closure ho))]

private lemma eqOn_zero_of_continuousOn_ae_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : ContinuousOn g U)
    (hg_ae : g =ᵐ[volume.restrict U] 0) : ∀ x ∈ U, g x = 0 := by
  intro x hx; by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx)
    ((hg_cont.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (isOpen_ne.mem_nhds hne)))
  have hpos : 0 < (volume.restrict U) (ball x δ) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr fun y hy ↦ (hball hy).1]
    exact isOpen_ball.measure_pos volume ⟨x, mem_ball_self hδ⟩
  exact hpos.ne' (measure_mono_null (fun y hy ↦ (hball hy).2) (ae_iff.mp hg_ae))

private lemma harmonicOnNhd_shell_of_exterior {n : ℕ} {α : ℝ≥0}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ωi))
    {uMinus : ExteriorC1Holder α Ωi} (huM_harm : HarmonicOnNhd uMinus (closure Ωi)ᶜ) :
    HarmonicOnNhd (uMinus.restrictClosure (Metric.ball 0 R \ closure Ωi)
      (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
      (ExteriorC1Holder.sdiff_closure_subset_compl _ _)).extZero
      (interior (Metric.ball 0 R \ closure Ωi)) :=
  fun x hx ↦ by
    let uShC := uMinus.restrictClosure (Metric.ball 0 R \ closure Ωi)
      (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
      (ExteriorC1Holder.sdiff_closure_subset_compl _ _)
    have hx' : x ∈ Metric.ball 0 R \ closure Ωi := hΩsh.isOpen.interior_eq ▸ hx
    refine (harmonicAt_congr_nhds ?_).mp (huM_harm x hx'.2)
    filter_upwards [hΩsh.isOpen.mem_nhds hx'] with y hy
    rw [uShC.extZero_of_mem (subset_closure hy)]
    dsimp only [uShC]
    rw [uMinus.restrictClosure_apply]

theorem exteriorAuxTransmission_eq_zero_of_homogeneous {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {lam : ℝ} (hlam : 0 < lam)
    {uMinus : ExteriorC1Holder α Ωi} {uPlus : ClosureC1Holder α Ωi ℝ}
    (hsol : IsExteriorAuxTransmissionSol hdom lam 0 0 uMinus uPlus) :
    uMinus = 0 ∧ uPlus = 0 := by
  rcases hsol with ⟨huM_harm, huP_harm, hval, hnd, huM_lim⟩
  have huM_inf : IsHarmonicAtInfinity uMinus :=
    isHarmonicAtInfinity_of_exterior_tendsto_zero hdom uMinus huM_harm huM_lim
  let uPlusH : HarmonicClosureC1Holder α Ωi :=
    HarmonicClosureC1Holder.mkOfHarmonic uPlus
      (harmonicOnNhd_interior_of_open hdom.hΩi.isOpen huP_harm)
  have huPlusH_toClosure : uPlusH.toClosureC1Holder = uPlus :=
    HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic uPlus _
  obtain ⟨R, hR, hcl⟩ := exists_enclosing_ball_inner hdom
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (two_le_of_hn hdom) le_rfl
      hdom.hα₀.le hdom.hα₁.le hR 0) hdom.hΩi hcl
  let uShC := uMinus.restrictClosure (Metric.ball 0 R \ closure Ωi)
    (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
    (ExteriorC1Holder.sdiff_closure_subset_compl _ _)
  let uMinusSh : HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ωi) :=
    HarmonicClosureC1Holder.mkOfHarmonic uShC (harmonicOnNhd_shell_of_exterior hΩsh huM_harm)
  have hgreen_in := greenFirstIdentity_interior hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi uPlusH uPlusH
  have hgreen_ext_pair := greenFirstIdentity_exterior_shell hdom.hn hdom.hα₀ hdom.hα₁
    hdom.hΩi hR hcl hΩsh uMinus uMinusSh huM_harm huM_inf fun z ↦ by
      dsimp only [uMinusSh, uShC]
      rw [← HarmonicClosureC1Holder.toClosureC1Holder_apply,
        HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic, uMinus.restrictClosure_apply]
  have hint_out := hgreen_ext_pair.1
  have hgreen_out := hgreen_ext_pair.2
  let g_in : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    by classical exact if hx : x ∈ closure Ωi then ‖uPlus.gradHolder ⟨x, hx⟩‖ ^ 2 else 0
  have hg_in_cont : ContinuousOn g_in (closure Ωi) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((uPlus.gradHolder.continuous.norm.pow 2).congr fun z ↦ by
        change ‖uPlus.gradHolder z‖ ^ 2 = g_in z.1
        dsimp only [g_in]; classical rw [dite_eq_left z.2])
  have hint_in : IntegrableOn g_in Ωi volume :=
    (hg_in_cont.integrableOn_compact hdom.hΩi.isBounded.isCompact_closure).mono_set subset_closure
  have hgreen_in' : (∫ x in Ωi, g_in x) =
      ∫ x, extFrontierFun Ωi (fun w ↦ uPlus ⟨w.1, frontier_subset_closure w.2⟩) x *
        extFrontierFun Ωi (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uPlusH w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
    have huP_eq : (fun w : frontier Ωi ↦ uPlusH ⟨w.1, frontier_subset_closure w.2⟩) =
        (fun w : frontier Ωi ↦ uPlus ⟨w.1, frontier_subset_closure w.2⟩) :=
      funext fun w ↦ congrArg (· ⟨w.1, frontier_subset_closure w.2⟩) huPlusH_toClosure
    have hgrad_norm : ∀ z : closure Ωi,
        ‖uPlus.gradHolder z‖ ^ 2 =
          ⟪InnerProductSpace.toDualSymmL (uPlusH.gradHolder z),
           InnerProductSpace.toDualSymmL (uPlusH.gradHolder z)⟫_ℝ := fun z ↦ by
      rw [HarmonicClosureC1Holder.gradHolder_eq, huPlusH_toClosure,
        real_inner_self_eq_norm_sq, InnerProductSpace.toDualSymmL_apply,
        LinearIsometryEquiv.norm_map]
    rw [← huP_eq, ← hgreen_in]
    refine setIntegral_congr_fun hdom.hΩi.isOpen.measurableSet fun x hx ↦ ?_
    dsimp only [g_in]
    classical
    rw [dite_eq_left (subset_closure hx), dite_eq_left hx]
    exact hgrad_norm ⟨x, subset_closure hx⟩
  have hsurf_rel :
      (∫ x, extFrontierFun Ωi (fun w ↦ uMinusSh ⟨w.1, frontier_subset_closure
          ((frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
            hdom.hC1i hcl).symm ▸ Set.mem_union_right _ w.2)⟩) x *
        extFrontierFun Ωi (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩsh uMinusSh
          ⟨w.1, (frontier_sdiff_closure_of_isC1Domain
            (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR) hdom.hC1i hcl).symm ▸
              Set.mem_union_right _ w.2⟩) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) =
      -lam * (∫ x in Ωi, g_in x) := by
    rw [hgreen_in', ← integral_const_mul]
    refine integral_congr_ae ?_
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    let t : frontier Ωi := ⟨x, hx⟩
    have hv := hval t
    rw [BoundaryC1Holder.zero_apply, add_zero] at hv
    have hn_eq := hnd t
    rw [TauCeti.HolderSpace.zero_apply, sub_eq_zero] at hn_eq
    have hnorm_neg : TauCeti.PDE.c1OutwardNormal hdom.hn_pos (Metric.ball 0 R \ closure Ωi) x =
        -TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi x :=
      c1OutwardNormal_sdiff_closure_inner (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
        hdom.hC1i hcl hx
    have hsh_val : uMinusSh ⟨x, frontier_subset_closure
        ((frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
          hdom.hC1i hcl).symm ▸ Set.mem_union_right _ hx)⟩ =
        lam * uPlus ⟨x, frontier_subset_closure hx⟩ := by
      dsimp only [uMinusSh, uShC]
      rw [← HarmonicClosureC1Holder.toClosureC1Holder_apply,
        HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic, uMinus.restrictClosure_apply]
      exact hv
    have hsh_nd : HarmonicClosureC1Holder.normalDerivCLM hΩsh uMinusSh
        ⟨x, (frontier_sdiff_closure_of_isC1Domain
          (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR) hdom.hC1i hcl).symm ▸
            Set.mem_union_right _ hx⟩ =
        -HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uPlusH t := by
      rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq]
      dsimp only [uMinusSh]
      rw [HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic, hnorm_neg, map_neg]
      have hnd_m := ExteriorC1Holder.normalDeriv_eq_shell_gradHolder hdom.hΩi uMinus hcl t
      dsimp only [uShC] at *
      rw [← hnd_m, hn_eq, HarmonicClosureC1Holder.normalDerivCLM_apply,
        HarmonicClosureC1Holder.gradHolder_eq]
      exact congrArg (fun v : ClosureC1Holder α Ωi ℝ ↦
        -(v.gradHolder ⟨t.1, frontier_subset_closure t.2⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1))) huPlusH_toClosure.symm
    rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
      extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, hsh_val, hsh_nd]
    ring
  have hin_nn : 0 ≤ ∫ x in Ωi, g_in x :=
    setIntegral_nonneg hdom.hΩi.isOpen.measurableSet fun x _ ↦ by
      dsimp only [g_in]; split_ifs <;> positivity
  have hout_nn : 0 ≤ ∫ x in (closure Ωi)ᶜ, ‖fderiv ℝ uMinus x‖ ^ 2 :=
    setIntegral_nonneg isClosed_closure.isOpen_compl.measurableSet fun _ _ ↦ sq_nonneg _
  rw [hsurf_rel] at hgreen_out
  have hin_zero : ∫ x in Ωi, g_in x = 0 := by nlinarith
  have hout_zero : ∫ x in (closure Ωi)ᶜ, ‖fderiv ℝ uMinus x‖ ^ 2 = 0 := by nlinarith
  have hae_out := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_out).mp hout_zero
  have hcont_out : ContinuousOn (fun x ↦ ‖fderiv ℝ uMinus x‖ ^ 2) (closure Ωi)ᶜ := fun x hx ↦
    (((huM_harm x hx).1.fderiv_right (m := 1)
      (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
  have hfd_out : ∀ x ∈ (closure Ωi)ᶜ, fderiv ℝ uMinus x = 0 := fun x hx ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (eqOn_zero_of_continuousOn_ae_zero isClosed_closure.isOpen_compl hcont_out hae_out x hx))
  have huM_zero_ext : ∀ x ∈ (closure Ωi)ᶜ, uMinus x = 0 := by
    intro x hx; by_contra hne
    obtain ⟨K, hKc, hK⟩ := hasBasis_cocompact.eventually_iff.mp
      (Metric.tendsto_nhds.mp huM_lim (|uMinus x| / 2) (half_pos (abs_pos.mpr hne)))
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let c : ℝ := max (max M R) 0 + 1
    let p : EuclideanSpace ℝ (Fin n) := c • EuclideanSpace.single ⟨0, hdom.hn_pos⟩ 1
    have hp_norm : ‖p‖ = c := by simp [p, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
    have hp_ext : p ∈ (closure Ωi)ᶜ := fun hm ↦ by
      have := mem_ball_zero_iff.mp (hcl hm)
      linarith [hp_norm, le_max_right M R, le_max_left (max M R) 0]
    have hconst : uMinus x = uMinus p :=
      isClosed_closure.isOpen_compl.is_const_of_fderiv_eq_zero hdom.hΩi_ext_conn
        (fun z hz ↦ ((huM_harm z hz).1.differentiableAt (by norm_num)).differentiableWithinAt)
        hfd_out hx hp_ext
    have hdist := hK (x := p) fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hM hm)
      linarith [hp_norm, le_max_left M R, le_max_left (max M R) 0]
    rw [Real.dist_eq, sub_zero, ← hconst] at hdist
    linarith [abs_pos.mpr hne]
  have huM_zero : uMinus = 0 := by
    apply ExteriorC1Holder.ext; intro x hx
    rw [hdom.hΩi.isOpen.interior_eq] at hx
    rw [ExteriorC1Holder.zero_apply]
    exact eqOn_exterior_of_harmonicOnNhd_tendsto_zero hdom.hn_pos hdom.hΩi.isOpen
      hdom.hΩi.isBounded (uMinus.continuousOn_compl hdom.hΩi) continuousOn_const huM_harm
      (fun _ _ ↦ harmonicAt_const 0) huM_lim tendsto_const_nhds
      (fun y hy ↦ by
        by_contra hne
        have hy_compl : y ∈ Ωiᶜ := fun hm ↦ by
          have h := hy; rw [hdom.hΩi.isOpen.frontier_eq] at h; exact h.2 hm
        obtain ⟨δ', hδ', hb'⟩ := Metric.continuousWithinAt_iff.mp
          (uMinus.continuousOn_compl hdom.hΩi y hy_compl) |uMinus y| (abs_pos.mpr hne)
        have hy_sh := ExteriorC1Holder.frontier_subset_closure_shell hdom.hΩi hcl hy
        obtain ⟨z, hz_sh, hzd⟩ := Metric.mem_closure_iff.mp hy_sh δ' hδ'
        have hz_compl : z ∈ Ωiᶜ := fun hm ↦ hz_sh.2 (subset_closure hm)
        have hd := hb' hz_compl (by rwa [dist_comm])
        rw [huM_zero_ext z hz_sh.2, Real.dist_eq, zero_sub, abs_neg] at hd
        exact lt_irrefl _ hd) hx
  have huP_tr : HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi uPlusH = 0 := by
    ext t
    have hv := hval t
    rw [huM_zero, ExteriorC1Holder.zero_apply, BoundaryC1Holder.zero_apply, add_zero] at hv
    have hu0 : uPlus ⟨t.1, frontier_subset_closure t.2⟩ = 0 :=
      (mul_eq_zero.mp hv.symm).resolve_left hlam.ne'
    exact (HarmonicClosureC1Holder.boundaryTraceCLM_apply hdom.hΩi uPlusH t).trans
      ((congrArg (· ⟨t.1, frontier_subset_closure t.2⟩) huPlusH_toClosure).trans
        (hu0.trans (BoundaryC1Holder.zero_apply t).symm))
  have huP_zero : uPlus = 0 := by
    have hH0 := harmonicClosureC1Holder_eq_zero_of_boundaryTrace_eq_zero hdom.hΩi huP_tr
    exact huPlusH_toClosure.symm.trans
      ((congrArg HarmonicClosureC1Holder.toClosureC1Holder hH0).trans
        HarmonicClosureC1Holder.toClosureC1Holder_zero)
  exact ⟨huM_zero, huP_zero⟩

/-- Uniqueness for the exterior auxiliary transmission problem `\eqref{aux}` (`lam > 0`). -/
theorem exteriorAuxTransmission_unique {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {lam : ℝ} (hlam : 0 < lam) {f₁ : BoundaryC1Holder α Ωi}
    {f₂ : TauCeti.HolderSpace α (frontier Ωi) ℝ}
    {uM₁ uM₂ : ExteriorC1Holder α Ωi} {uP₁ uP₂ : ClosureC1Holder α Ωi ℝ}
    (h₁ : IsExteriorAuxTransmissionSol hdom lam f₁ f₂ uM₁ uP₁)
    (h₂ : IsExteriorAuxTransmissionSol hdom lam f₁ f₂ uM₂ uP₂) :
    uM₁ = uM₂ ∧ uP₁ = uP₂ := by
  have hdiff : IsExteriorAuxTransmissionSol hdom lam 0 0 (uM₁ - uM₂) (uP₁ - uP₂) := by
    rcases h₁ with ⟨hm1, hp1, hv1, hn1, hl1⟩
    rcases h₂ with ⟨hm2, hp2, hv2, hn2, hl2⟩
    refine ⟨fun x hx ↦ (hm1 x hx).sub (hm2 x hx), ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · intro x hx
      have hev : (uP₁ - uP₂).extZero =ᶠ[𝓝 x] uP₁.extZero - uP₂.extZero := by
        filter_upwards [hdom.hΩi.isOpen.mem_nhds hx] with y hy
        simp [ClosureC1Holder.extZero_of_mem _ (subset_closure hy)]
      exact (harmonicAt_congr_nhds hev.symm).mp ((hp1 x hx).sub (hp2 x hx))
    · rw [ExteriorC1Holder.sub_apply, ClosureC1Holder.sub_apply, BoundaryC1Holder.zero_apply,
        hv1 t, hv2 t]
      ring
    · rw [ExteriorC1Holder.normalDeriv_sub, TauCeti.HolderSpace.sub_apply,
        ClosureC1Holder.gradHolder_sub, TauCeti.HolderSpace.sub_apply,
        _root_.sub_apply, TauCeti.HolderSpace.zero_apply]
      linarith [hn1 t, hn2 t]
    · have hsub := hl1.sub hl2
      rw [sub_zero] at hsub
      exact hsub.congr fun x ↦ (ExteriorC1Holder.sub_apply uM₁ uM₂ x).symm
  obtain ⟨hm0, hp0⟩ := exteriorAuxTransmission_eq_zero_of_homogeneous hdom hlam hdiff
  exact ⟨sub_eq_zero.mp hm0, sub_eq_zero.mp hp0⟩

/-- **Lemma 6.1** (`\label{limsyslem}` of `arXiv:2211.12533v1`):
For every `lam > 0`, `f₁ ∈ C^{1,α}(∂Ωi)`, and `f₂ ∈ C^{0,α}(∂Ωi)`, there exists a unique pair
`(u^-, u^+) ∈ C^{1,α}_{loc}(ℝⁿ \ Ωi) × C^{1,α}(\overline{Ωi})` solving `\eqref{aux}`. -/
theorem existsUnique_exteriorAuxTransmission {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {lam : ℝ} (hlam : 0 < lam) (f₁ : BoundaryC1Holder α Ωi)
    (f₂ : TauCeti.HolderSpace α (frontier Ωi) ℝ) :
    ∃! p : ExteriorC1Holder α Ωi × ClosureC1Holder α Ωi ℝ,
      IsExteriorAuxTransmissionSol hdom lam f₁ f₂ p.1 p.2 := by
  let μ : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    (singleLayerBoundaryCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).symm (lam⁻¹ • f₁)
  let τ : ℝ := (lam - 1) / (lam + 1)
  have hlam1_pos : 0 < lam + 1 := by linarith
  have hτ : |τ| < 1 := abs_lt.mpr
    ⟨(lt_div_iff₀ hlam1_pos).mpr (by linarith), (div_lt_iff₀ hlam1_pos).mpr (by linarith)⟩
  let Wstar := adjointDoubleLayerCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
  let rhs : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    (lam + 1)⁻¹ • (f₂ - (-(2 : ℝ)⁻¹ • μ + Wstar μ))
  let φ : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    (adjointDoubleLayer_perturb_cle hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hdom.hΩi_conn hdom.hΩi_ext_conn hτ).symm rhs
  let uMinus : ExteriorC1Holder α Ωi := lam • singleLayerExterior hdom φ
  let uPlusH : HarmonicClosureC1Holder α Ωi :=
    singleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi (φ - μ)
  have hsol : IsExteriorAuxTransmissionSol hdom lam f₁ f₂ uMinus uPlusH.toClosureC1Holder := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hev : (uMinus : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦
          lam * singleLayerPotential Ωi (extFrontierFun Ωi fun w ↦ φ w) y := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        rw [ExteriorC1Holder.smul_apply,
          singleLayerExterior_apply_compl hdom φ (fun ho ↦ hy (subset_closure ho))]
      exact (harmonicAt_congr_nhds hev.symm).mp
        ((singleLayer_harmonicOnNhd hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi φ x
          (fun hf ↦ hx (frontier_subset_closure hf))).const_smul)
    · have h := uPlusH.harmonicOnNhd_extZero
      rwa [hdom.hΩi.isOpen.interior_eq] at h
    · intro t
      rw [ExteriorC1Holder.smul_apply, singleLayerExterior_frontier hdom φ t,
        HarmonicClosureC1Holder.toClosureC1Holder_apply]
      have htr : uPlusH ⟨t.1, frontier_subset_closure t.2⟩ =
          singleLayerBoundaryCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi φ t -
            lam⁻¹ * f₁ t := by
        rw [← HarmonicClosureC1Holder.boundaryTraceCLM_apply hdom.hΩi]
        dsimp only [uPlusH, μ]
        rw [boundaryTrace_singleLayerPlusCLM, map_sub,
          ContinuousLinearEquiv.apply_symm_apply, BoundaryC1Holder.sub_apply,
          BoundaryC1Holder.smul_apply, smul_eq_mul]
      rw [htr, mul_sub, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
      ring
    · intro t
      have hnd_m : uMinus.normalDeriv hdom.hΩi t = lam * ((2 : ℝ)⁻¹ * φ t + Wstar φ t) := by
        dsimp only [uMinus]
        rw [ExteriorC1Holder.normalDeriv_smul, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
          normalDeriv_singleLayerExterior]
      have hnd_p : uPlusH.toClosureC1Holder.gradHolder ⟨t.1, frontier_subset_closure t.2⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) =
          (-(2 : ℝ)⁻¹ * φ t + Wstar φ t) - (-(2 : ℝ)⁻¹ * μ t + Wstar μ t) := by
        rw [← HarmonicClosureC1Holder.gradHolder_eq,
          ← HarmonicClosureC1Holder.normalDerivCLM_apply hdom.hΩi]
        dsimp only [uPlusH]
        rw [map_sub, map_sub, TauCeti.HolderSpace.sub_apply,
          normalDeriv_singleLayerPlusCLM, normalDeriv_singleLayerPlusCLM]
      have hφ_eq := congrArg (fun g : TauCeti.HolderSpace α (frontier Ωi) ℝ ↦ g t)
        ((adjointDoubleLayer_perturb_cle hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
          hdom.hΩi_conn hdom.hΩi_ext_conn hτ).apply_symm_apply rhs)
      rw [adjointDoubleLayer_perturb_cle_apply, ← adjointDoubleLayerCLM_apply hdom.hn hdom.hα₀
        hdom.hα₁ hdom.hΩi] at hφ_eq
      dsimp only [rhs, τ] at hφ_eq
      simp only [TauCeti.HolderSpace.smul_apply, TauCeti.HolderSpace.sub_apply,
        TauCeti.HolderSpace.add_apply, smul_eq_mul] at hφ_eq
      have hmul := congrArg ((lam + 1) * ·) hφ_eq
      have h1 : (lam + 1) * ((2 : ℝ)⁻¹ * φ t + (lam - 1) / (lam + 1) * Wstar φ t) =
          (lam + 1) * (2 : ℝ)⁻¹ * φ t + (lam - 1) * Wstar φ t := by
        field_simp [hlam1_pos.ne']
      have h2 : (lam + 1) * ((lam + 1)⁻¹ * (f₂ t - (-(2 : ℝ)⁻¹ * μ t + Wstar μ t))) =
          f₂ t - (-(2 : ℝ)⁻¹ * μ t + Wstar μ t) :=
        mul_inv_cancel_left₀ hlam1_pos.ne' _
      rw [h1, h2] at hmul
      rw [hnd_m, hnd_p]
      linarith
    · have hlim := (singleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        φ).tendsto_zero hdom.hn
      have hlim' : Tendsto (fun x ↦ lam *
          singleLayerPotential Ωi (extFrontierFun Ωi fun w ↦ φ w) x) (cocompact _) (𝓝 0) := by
        simpa only [mul_zero] using hlim.const_mul lam
      obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      refine hlim'.congr' ?_
      filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
        (eventually_ge_atTop (max R₀ 0 + 1))] with x hx
      have hxc : x ∈ Ωiᶜ := fun hm ↦ by
        have := mem_closedBall_zero_iff.mp (hR₀ hm)
        linarith [le_max_left R₀ 0]
      rw [ExteriorC1Holder.smul_apply, singleLayerExterior_apply_compl hdom φ hxc]
  refine ⟨(uMinus, uPlusH.toClosureC1Holder), hsol, fun ⟨vM, vP⟩ hv ↦ ?_⟩
  obtain ⟨h1, h2⟩ := exteriorAuxTransmission_unique hdom hlam hv hsol
  exact Prod.ext h1 h2

end Lemma6_1

end Papers.arxiv_2211_12533

end
