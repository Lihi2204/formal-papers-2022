module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.Factorization
public import Papers.arxiv_2205_10348.NormInvarMain
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Completing `RS₁⁻`: Soundness and Polynomial-Time Completeness of `RS₁.₁⁻`

This module formalizes Section 7 (`ms.tex:2641-2818`) of Danner and Royer (`arXiv:2205.10348`),
completing the main polynomial-time soundness and completeness results:

- **Lemma `l:2/3`** (`lemma_two_thirds_a`, `lemma_two_thirds_b`, `ms.tex:2645-2660`):
  `deserialize_γ` and the factorization core `f̂` of Theorem `t:dp:byhand` are `RS₁⁻`-computable.
- **Theorem `t:rsmii:sound`** (`theorem_rsmii_sound`, `ms.tex:2703-2713`):
  every closed `RS₁.₁⁻`-function `f : γ₁ → γ₀` with normal domain `γ₁` is DP-poly-cost.
- **Theorem `t:ser:RSmii`** (`serializeRS11`, `serializePolyRS11`, `theorem_ser_RSmii`,
  `ms.tex:2717-2806`): for every inhabited ground type `γ`, `serialize_γ` is `RS₁.₁⁻`-computable.
- **Theorem `t:rsii:comp`** (`theorem_rsii_comp`, `ms.tex:2808-2817`):
  every DP-poly-cost `S₁⁻`-function is `RS₁.₁⁻`-computable.

Concrete non-degenerate joint-hypothesis witnesses on both `tyNat` and branching binary trees
(`tyBinTree`, which is non-sequential) verify non-vacuity of the main theorems.

## Main definitions
- `clockPolyMu`: polynomial clock dominating all intermediate representation sizes during
  `RS₁.₁⁻` serialization of `μP`.
- `serializeRS11`, `serializePolyRS11`: closed `RS₁.₁⁻` VTG serializer for arbitrary ground types.
- `tyBinTree`, `eBinTreeMirror`: non-sequential binary tree type `μt.(1 + t × t)` and mirror
  program for concrete non-vacuity witnesses.

## Main results
- `lemma_two_thirds_a`, `lemma_two_thirds_b` (Lemma `l:2/3`).
- `theorem_rsmii_sound` (Theorem `t:rsmii:sound`).
- `theorem_ser_RSmii` (Theorem `t:ser:RSmii`).
- `theorem_rsii_comp` (Theorem `t:rsii:comp`).
- `nonvacuity_binTree_mirror`: concrete non-degenerate witness instantiating `theorem_dp_byhand`
  and `theorem_rsii_comp` on a non-sequential branching type.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Lemma `l:2/3` and Theorem `t:rsmii:sound` -/

/-- **Lemma `l:2/3`(a)** (`ms.tex:2647-2648`): for every inhabited ground type `γ`,
`deserialize_γ` is `RS₁⁻`-computable (witnessed directly by `deserializeRS1 γ`). -/
theorem lemma_two_thirds_a {γ : NormTy} (hγ : γ.isInhabited = true) :
    ∃ F_des : ValTree → ValTree,
      RS1Computable tyVtg γ F_des ∧
      ∀ (v : Vtg), v.ty = γ → ∀ (L : ValTree), VtgRepresents L v → F_des L = v.unfold := by
  have hty := hasTypeRS1_deserializeRS1 hγ []
  refine ⟨evalFunOfRS1 (deserializeRS1 γ) tyVtg γ hty,
    ⟨deserializeRS1 γ, hty, evalFunOfRS1_computesFun hty⟩, fun v hv L hrep ↦ ?_⟩
  obtain ⟨H, rfl, _, _, _, _, _⟩ := hrep.heap_spec
  exact evalFunOfRS1_eq_of_evalVal hty (hasType_encVtgNodes H.nodes)
    (evalVal_deserializeRS1 hγ hv hrep (EvalVal.var (by simp)))

/-- **Lemma `l:2/3`(b)** (`ms.tex:2649-2654`): for every closed DP-poly-cost `S₁⁻`-function
`f : γ₁ → γ₀` computing `F`, the factor `f̂ : tyVtg → tyVtg` from Theorem `t:dp:byhand` is
`RS₁⁻`-computable. -/
theorem lemma_two_thirds_b {f : Expr} {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hcomp : ComputesFun f γ₁ γ₀ F)
    (hdp : IsPolyCostDP f γ₁) :
    ∃ FHat : ValTree → ValTree,
      RS1Computable tyVtg tyVtg FHat ∧
      ∀ (v : Vtg), v.ty = γ₁ → ∀ (L : ValTree), VtgRepresents L v →
        IsCompressedRepOf (FHat L) (F v.unfold) γ₀ := by
  obtain ⟨fHatRS1, FHat, hty_rs, _, _, _, hcomp_rs, _, hrep, _, _⟩ :=
    theorem_dp_byhand hf hcomp hdp
  exact ⟨FHat, ⟨fHatRS1, hty_rs, hcomp_rs⟩, hrep⟩

/-- **Theorem `t:rsmii:sound` (Polynomial-time soundness for `RS₁.₁⁻`)** (`ms.tex:2703-2713`):
every closed `RS₁.₁⁻`-function `f : γ₁ → γ₀` with normal domain `γ₁` is DP-poly-cost. -/
theorem theorem_rsmii_sound {f : Expr} {γ₁ : NormTy} {γ₀ : RTy}
    (hf : HasTypeRS11 [] f (.arrow (RTy.ofNorm γ₁) γ₀)) :
    IsPolyCostDP f γ₁ :=
  theorem_rsmii_sound_direct hf

/-! ### Theorem `t:ser:RSmii`: `RS₁.₁⁻`-Computability of `serialize_γ` -/

/-- Compressed size is monotone under the `ValTree.subtrees` relation. -/
theorem ValTree.compressedSize_le_of_mem_subtrees {t s : ValTree} (h : s ∈ t.subtrees) :
    s.compressedSize ≤ t.compressedSize :=
  Finset.card_le_card (Finset.filter_subset_filter _ (ValTree.subtrees_subset_of_mem h))

/-- Polynomial clock dominating all intermediate VTG representation sizes and type-code bit-lengths
during `RS₁.₁⁻` serialization of a `μP` value of compressed size `N`. -/
noncomputable def clockPolyMu (P : PolyF) : Polynomial ℕ :=
  let U := tyFinset (.mu P)
  Polynomial.C 2 * U.sum repSizePoly + Polynomial.C (maxTyBits U + 10)

mutual
  /-- Closed `RS₁.₁⁻` serializer `serializeRS11 γ : γ → tyVtg` (Theorem `t:ser:RSmii`,
  `ms.tex:2717-2806`). -/
  noncomputable def serializeRS11 : NormTy → Expr
    | .unit => eVtgUnitRS1
    | .sum γ₁ γ₂ =>
      .lam 0 (.case (.var 0)
        1 (.app (eVtgInjRS1 true γ₁ γ₂) (.app (serializeRS11 γ₁) (.var 1)))
        2 (.app (eVtgInjRS1 false γ₁ γ₂) (.app (serializeRS11 γ₂) (.var 2))))
    | .prod γ₁ γ₂ =>
      .lam 0 (.app (eVtgPairRS1 γ₁ γ₂)
        (.pair (.app (serializeRS11 γ₁) (.proj true (.var 0)))
          (.app (serializeRS11 γ₂) (.proj false (.var 0)))))
    | .mu P =>
      .lam 0 (.app (.lam 1 (.toNorm
        (.fold P tyVtg
          (.lam 2 (.app (eVtgMuStepS P)
            (.pair (.var 1) (serializePolyRS11 P (.mu P) 1 3 (.var 2)))))
          (.var 0))))
        (.app (ePoly (clockPolyMu P)) (.prim (.cs P) (.var 0))))

  /-- Clocked safe `RS₁.₁⁻` polynomial-functor serializer `F(safe(tyVtg)) → safe(tyVtg)` using
  normal clock variable `bVar` and fresh case binders starting at `nextVar`. -/
  noncomputable def serializePolyRS11 : PolyF → NormTy → ℕ → ℕ → Expr → Expr
    | .id, _, _, _, arg => arg
    | .const A, _, _, _, arg => .toSafe (.app (serializeRS11 A) arg)
    | .sum F₁ F₂, xTy, bVar, nextVar, arg =>
      .case arg
        nextVar (.app (eVtgInjStepS true (F₁.applyNorm xTy) (F₂.applyNorm xTy))
          (.pair (.var bVar) (serializePolyRS11 F₁ xTy bVar (nextVar + 1) (.var nextVar))))
        nextVar (.app (eVtgInjStepS false (F₁.applyNorm xTy) (F₂.applyNorm xTy))
          (.pair (.var bVar) (serializePolyRS11 F₂ xTy bVar (nextVar + 1) (.var nextVar))))
    | .prod F₁ F₂, xTy, bVar, nextVar, arg =>
      .app (eVtgPairStepS (F₁.applyNorm xTy) (F₂.applyNorm xTy))
        (.pair (.var bVar)
          (.pair (serializePolyRS11 F₁ xTy bVar nextVar (.proj true arg))
            (serializePolyRS11 F₂ xTy bVar nextVar (.proj false arg))))
end

private theorem hasTypeRS11_fv_mem {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS11 Γ e τ) : ∀ x ∈ e.fv, ∃ σ, Γ.lookup x = some σ := by
  induction h with
  | var hlu _ =>
    intro y hy; simp only [Expr.fv_var,
      Finset.mem_singleton] at hy; subst hy; exact ⟨_, hlu⟩
  | unit => intro y hy; simp at hy
  | inj _ _ _ ih => exact ih
  | case _ _ _ _ ih0 ih1 ih2 =>
    intro y hy
    simp only [
      Expr.fv_case,
      Finset.mem_union,
      Finset.mem_erase] at hy
    rcases hy with (hy0 | ⟨hne1, hy1⟩) | ⟨hne2, hy2⟩
    · exact ih0 y hy0
    · obtain ⟨σ, hσ⟩ := ih1 y hy1; simp only [Ctx.lookup_extend,
      hne1,
                                     ↓reduceIte] at hσ
      exact ⟨σ, hσ⟩
    · obtain ⟨σ, hσ⟩ := ih2 y hy2; simp only [Ctx.lookup_extend,
      hne2,
                                     ↓reduceIte] at hσ
      exact ⟨σ, hσ⟩
  | pair _ _ ih1 ih2 =>
    intro y hy; simp only [Expr.fv_pair,
      Finset.mem_union] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  | proj _ ih => exact ih
  | constr _ _ ih => exact ih
  | constrS _ _ ih => exact ih
  | destr _ ih => exact ih
  | destrS _ ih => exact ih
  | lam _ _ ih =>
    intro y hy; simp only [Expr.fv_lam,
      Finset.mem_erase] at hy
    obtain ⟨σ, hσ⟩ := ih y hy.2; simp only [Ctx.lookup_extend,
      hy.1,
                                   ↓reduceIte] at hσ
    exact ⟨σ, hσ⟩
  | app _ _ ih1 ih2 =>
    intro y hy; simp only [Expr.fv_app,
      Finset.mem_union] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  | fold _ _ _ ih1 ih2 =>
    intro y hy; simp only [Expr.fv_lam,
      Expr.fv_fold,
                  Finset.mem_union] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  | toSafe _ ih => exact ih
  | toNorm _ _ ih => exact ih
  | prim _ _ _ ih => exact ih

private theorem hasTypeRS11_weaken_closed {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS11 [] e τ) (Γ : Ctx RTy) : HasTypeRS11 Γ e τ :=
  h.ctx_congr fun x hx ↦ by
    obtain ⟨_, hlu⟩ := hasTypeRS11_fv_mem h x hx; simp at hlu

private theorem evalVal_app_closed_of_var0_RS11 {f e : Expr} {γ₁ γ₀ : RTy} {ρ : ValEnv}
    {v w : ValTree}
    (hf : HasTypeRS11 [] f (.arrow γ₁ γ₀))
    (he : EvalVal e ρ v)
    (hfv : EvalVal (.app f (.var 0)) [(0, v)] w) :
    EvalVal (.app f e) ρ w := by
  obtain ⟨z, body, rfl, hbody⟩ := hf.arrow_eq_lam
  cases hfv with
  | app hvar hb =>
    cases hvar with
    | var hlu =>
      simp only [ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
      subst hlu
      refine .app he (hb.env_congr fun y hy ↦ ?_)
      obtain ⟨_, hl⟩ := hasTypeRS11_fv_mem hbody y hy
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hl
      split_ifs at hl with hyz
      subst hyz; simp [ValEnv.extend_eq_cons]

private theorem hasTypeRS11_serialize_mutual :
    (∀ γ : NormTy, γ.isInhabited = true →
      HasTypeRS11 [] (serializeRS11 γ) (.arrow (RTy.ofNorm γ) (RTy.ofNorm tyVtg))) ∧
    (∀ P : PolyF, P.constsInhabited = true →
      ∀ (xTy : NormTy) (bVar nextVar : ℕ) (Γ : Ctx RTy) (arg : Expr),
        bVar < nextVar →
        Γ.lookup bVar = some (.normMu polyNat) →
        HasTypeRS11 Γ arg (.ground (P.applyRTy (safeTy tyVtg))) →
        HasTypeRS11 Γ (serializePolyRS11 P xTy bVar nextVar arg) (.ground (safeTy tyVtg))) := by
  let M1 : NormTy → Prop := fun γ ↦ γ.isInhabited = true →
    HasTypeRS11 [] (serializeRS11 γ) (.arrow (RTy.ofNorm γ) (RTy.ofNorm tyVtg))
  let M2 : PolyF → Prop := fun P ↦ P.constsInhabited = true →
    ∀ (xTy : NormTy) (bVar nextVar : ℕ) (Γ : Ctx RTy) (arg : Expr),
      bVar < nextVar →
      Γ.lookup bVar = some (.normMu polyNat) →
      HasTypeRS11 Γ arg (.ground (P.applyRTy (safeTy tyVtg))) →
      HasTypeRS11 Γ (serializePolyRS11 P xTy bVar nextVar arg) (.ground (safeTy tyVtg))
  have hunit : M1 .unit := fun _ ↦ (hasTypeRS1_eVtgUnitRS1 []).toRS11
  have hmu : ∀ P : PolyF, M2 P → M1 (.mu P) := by
    intro P ihP hinh
    have hc : P.constsInhabited = true := by
      simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh; exact hinh.2
    have hstep_dom : (P.applyRTy (safeTy tyVtg)).isInhabited = true := by
      simp only [RTy.isInhabited_eq_toNorm, PolyF.toNorm_applyRTy, RTy.toNorm_toSafe,
        RTy.toNorm_ofNorm]
      exact PolyF.isInhabited_applyNorm hc isInhabited_tyVtg
    have hinner : ∀ Γ' : Ctx RTy,
        Γ'.lookup 0 = some (.normMu P) →
        Γ'.lookup 1 = some (.normMu polyNat) →
        HasTypeRS11 Γ'
          (.fold P tyVtg
            (.lam 2 (.app (eVtgMuStepS P)
              (.pair (.var 1) (serializePolyRS11 P (.mu P) 1 3 (.var 2)))))
            (.var 0))
          (.ground (safeTy tyVtg)) := fun Γ' h0 h1 ↦ by
      have hfold_step : HasTypeRS11 Γ'
          (.lam 2 (.app (eVtgMuStepS P)
            (.pair (.var 1) (serializePolyRS11 P (.mu P) 1 3 (.var 2)))))
          (.arrow (P.applyRTy (safeTy tyVtg)) (safeTy tyVtg)) := by
        refine .lam hstep_dom ?_
        let Γ₂ := Γ'.extend 2 (P.applyRTy (safeTy tyVtg))
        change HasTypeRS11 Γ₂ _ _
        have h1_2 : Γ₂.lookup 1 = some (.normMu polyNat) := by
          simp [Γ₂, h1]
        have hv1 : HasTypeRS11 Γ₂ (.var 1) (.ground (.normMu polyNat)) :=
          .var h1_2 isInhabited_tyNat
        have hv2 : HasTypeRS11 Γ₂ (.var 2) (.ground (P.applyRTy (safeTy tyVtg))) :=
          .var (by simp [Γ₂]) hstep_dom
        exact .app (hasTypeRS1_eVtgMuStepS P Γ₂).toRS11
          (.pair hv1 (ihP hc (.mu P) 1 3 Γ₂ (.var 2) (by omega) h1_2 hv2))
      have hfold := HasTypeRSExt.fold (I := primCS) (P := P) (γ := RTy.ofNorm tyVtg)
        hinh hfold_step (.var h0 (by simpa using hinh))
      simpa [RTy.toNorm_ofNorm] using hfold
    refine .lam (by simpa using hinh) ?_
    let Γ₀ := Ctx.extend [] 0 (RTy.ofNorm (.mu P))
    change HasTypeRS11 Γ₀ _ _
    have hcs : HasTypeRS11 Γ₀ (.prim (.cs P) (.var 0)) (.ground (.normMu polyNat)) :=
      HasTypeRSExt.prim (op := .cs P) ⟨P, rfl⟩ hinh
        (.var (by simp [Γ₀])
          (by simpa using hinh))
    have hbE : HasTypeRS11 Γ₀ (.app (ePoly (clockPolyMu P)) (.prim (.cs P) (.var 0)))
        (.ground (.normMu polyNat)) :=
      .app (hasTypeRS1_ePoly Γ₀ (clockPolyMu P)).toRS11 hcs
    refine .app (.lam (show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat) ?_) hbE
    let Γ₁ := Γ₀.extend 1 (.normMu polyNat)
    change HasTypeRS11 Γ₁ _ _
    have htn : (safeTy tyVtg).toNormRTy = RTy.ofNorm tyVtg := by simp
    rw [← htn]
    refine .toNorm ?_ (hinner Γ₁ (by simp [Γ₁, Γ₀]) (by simp [Γ₁]))
    intro x hfv
    obtain ⟨_, hlu⟩ := hasTypeRS11_fv_mem
      (hinner [(0, .normMu P), (1, .normMu polyNat)] (by simp)
        (by simp)) x hfv
    simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
    split_ifs at hlu with hx0 hx1
    · subst hx0; exact ⟨RTy.ofNorm (.mu P), by simp [Γ₁, Γ₀], by simp⟩
    · subst hx1; exact ⟨.normMu polyNat, by simp [Γ₁], by simp⟩
  have hsum : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.sum γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    refine .lam (by simp [hinh]) ?_
    let Γ₀ := Ctx.extend [] 0 (RTy.ofNorm (.sum γ₁ γ₂))
    change HasTypeRS11 Γ₀ _ _
    refine .case (Or.inl (by simp))
      (.var (γ := .sum (RTy.ofNorm γ₁) (RTy.ofNorm γ₂)) (by simp [Γ₀])
        (by simp [hinh])) ?_ ?_
    · exact .app (hasTypeRS1_eVtgInjRS1 true γ₁ γ₂ _).toRS11
        (.app (hasTypeRS11_weaken_closed (ih₁ hinh.1) _)
          (.var (by simp) (by simp [hinh.1])))
    · exact .app (hasTypeRS1_eVtgInjRS1 false γ₁ γ₂ _).toRS11
        (.app (hasTypeRS11_weaken_closed (ih₂ hinh.2) _)
          (.var (by simp) (by simp [hinh.2])))
  have hprod : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.prod γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    refine .lam (by simp [hinh]) ?_
    let Γ₀ := Ctx.extend [] 0 (RTy.ofNorm (.prod γ₁ γ₂))
    change HasTypeRS11 Γ₀ _ _
    have hv0 : HasTypeRS11 Γ₀ (.var 0) (.ground (.prod (RTy.ofNorm γ₁) (RTy.ofNorm γ₂))) :=
      .var (by simp [Γ₀])
        (by simp [hinh])
    exact .app (hasTypeRS1_eVtgPairRS1 γ₁ γ₂ Γ₀).toRS11
      (.pair (.app (hasTypeRS11_weaken_closed (ih₁ hinh.1) Γ₀) (.proj (b := true) hv0))
        (.app (hasTypeRS11_weaken_closed (ih₂ hinh.2) Γ₀) (.proj (b := false) hv0)))
  have hpid : M2 .id := fun _ _ _ _ _ _ _ _ harg ↦ harg
  have hpconst : ∀ A : NormTy, M1 A → M2 (.const A) := by
    intro A ihA hinh _ _ _ Γ arg _ _ harg
    exact .toSafe (.app (hasTypeRS11_weaken_closed (ihA hinh) Γ) harg)
  have hpsum : ∀ F₁ F₂ : PolyF, M2 F₁ → M2 F₂ → M2 (.sum F₁ F₂) := by
    intro F₁ F₂ ih₁ ih₂ hc xTy bVar nextVar Γ arg hlt hb harg
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    have hinh1 : (F₁.applyRTy (safeTy tyVtg)).isInhabited = true := by
      simp only [RTy.isInhabited_eq_toNorm, PolyF.toNorm_applyRTy, RTy.toNorm_toSafe,
        RTy.toNorm_ofNorm]
      exact PolyF.isInhabited_applyNorm hc.1 isInhabited_tyVtg
    have hinh2 : (F₂.applyRTy (safeTy tyVtg)).isInhabited = true := by
      simp only [RTy.isInhabited_eq_toNorm, PolyF.toNorm_applyRTy, RTy.toNorm_toSafe,
        RTy.toNorm_ofNorm]
      exact PolyF.isInhabited_applyNorm hc.2 isInhabited_tyVtg
    have hne : bVar ≠ nextVar := Nat.ne_of_lt hlt
    refine .case (Or.inr (by simp)) harg ?_ ?_
    · have hb' : (Γ.extend nextVar (F₁.applyRTy (safeTy tyVtg))).lookup bVar =
          some (.normMu polyNat) := by simp [hne, hb]
      exact .app (hasTypeRS1_eVtgInjStepS true (F₁.applyNorm xTy) (F₂.applyNorm xTy) _).toRS11
        (.pair (.var hb' isInhabited_tyNat)
          (ih₁ hc.1 xTy bVar (nextVar + 1) _ (.var nextVar) (by omega) hb'
            (.var (by simp) hinh1)))
    · have hb' : (Γ.extend nextVar (F₂.applyRTy (safeTy tyVtg))).lookup bVar =
          some (.normMu polyNat) := by simp [hne, hb]
      exact .app (hasTypeRS1_eVtgInjStepS false (F₁.applyNorm xTy) (F₂.applyNorm xTy) _).toRS11
        (.pair (.var hb' isInhabited_tyNat)
          (ih₂ hc.2 xTy bVar (nextVar + 1) _ (.var nextVar) (by omega) hb'
            (.var (by simp) hinh2)))
  have hpprod : ∀ F₁ F₂ : PolyF, M2 F₁ → M2 F₂ → M2 (.prod F₁ F₂) := by
    intro F₁ F₂ ih₁ ih₂ hc xTy bVar nextVar Γ arg hlt hb harg
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    exact .app (hasTypeRS1_eVtgPairStepS (F₁.applyNorm xTy) (F₂.applyNorm xTy) Γ).toRS11
      (.pair (.var hb isInhabited_tyNat)
        (.pair (ih₁ hc.1 xTy bVar nextVar Γ (.proj true arg) hlt hb (.proj (b := true) harg))
          (ih₂ hc.2 xTy bVar nextVar Γ (.proj false arg) hlt hb (.proj (b := false) harg))))
  exact ⟨fun γ ↦ @NormTy.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod γ,
    fun P ↦ @PolyF.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod P⟩

private theorem cSize_le_sum_repSizePoly {U : Finset NormTy} {σ : NormTy} {t L : ValTree} {N : ℕ}
    (hσ : σ ∈ U) (htN : t.compressedSize ≤ N) (hrep : IsCompressedRepOf L t σ) :
    L.cSize ≤ (U.sum repSizePoly).eval N := by
  obtain ⟨H, rfl, hpos, hunf, hty, hms, hall⟩ := hrep
  let v : Vtg := ⟨H, H.len - 1, σ, hty⟩
  have hrep_v : VtgRepresents (encVtgNodes H.nodes) v :=
    vtgRepresents_self_of_all_reach H σ hpos hty hall
  have hsz_v : v.size = t.compressedSize := by
    have hv_lt : v.root < H.len := by dsimp [v]; omega
    have hcomp : v.IsCompressed := fun u₁ hu₁ u₂ hu₂ heq ↦
      hms u₁ (H.reach_lt_len hv_lt hu₁) u₂ (H.reach_lt_len hv_lt hu₂) heq
    have h1 := v.size_eq_cs_of_isCompressed hcomp
    rw [Vtg.cs_eq_compressedSize] at h1
    change v.size = (H.unfold (H.len - 1)).compressedSize at h1
    rwa [hunf] at h1
  have hbnd := ((lemma_rep_size_bnd σ).2 v rfl (encVtgNodes H.nodes) hrep_v).1
  rw [hsz_v] at hbnd
  have hmono : (repSizePoly σ).eval t.compressedSize ≤ (repSizePoly σ).eval N :=
    Polynomial.eval_mono_nat (repSizePoly σ) htN
  have hsum : (repSizePoly σ).eval N ≤ (U.sum repSizePoly).eval N := by
    change (Polynomial.evalRingHom N) (repSizePoly σ) ≤
      (Polynomial.evalRingHom N) (U.sum repSizePoly)
    rw [map_sum]
    exact Finset.single_le_sum (f := fun x ↦ (Polynomial.evalRingHom N) (repSizePoly x))
      (fun _ _ ↦ Nat.zero_le _) hσ
  exact le_trans hbnd (le_trans hmono hsum)

private theorem evalVal_serializeRS11_mutual :
    (∀ γ : NormTy, γ.isInhabited = true →
      ∀ t : ValTree, t.HasType γ →
        ∃ L : ValTree, EvalVal (.app (serializeRS11 γ) (.var 0)) [(0, t)] L ∧
          IsCompressedRepOf L t γ) ∧
    (∀ F : PolyF, F.constsInhabited = true →
      ∀ (xTy : NormTy) (U : Finset NormTy) (N b bVar nextVar : ℕ)
        (arg : Expr) (ρ : ValEnv) (t_vtg t_orig : ValTree),
        bVar < nextVar →
        polyFinset F xTy ⊆ U →
        2 * (U.sum repSizePoly).eval N + maxTyBits U + 10 ≤ b →
        ρ.lookup bVar = some (ValTree.ofNat b) →
        EvalVal arg ρ t_vtg →
        PolyMatchesRep F xTy t_vtg t_orig →
        t_orig.compressedSize ≤ N →
        ∃ L : ValTree,
          EvalVal (serializePolyRS11 F xTy bVar nextVar arg) ρ L ∧
          IsCompressedRepOf L t_orig (F.applyNorm xTy)) := by
  let M1 : NormTy → Prop := fun γ ↦ γ.isInhabited = true →
    ∀ t : ValTree, t.HasType γ →
      ∃ L : ValTree, EvalVal (.app (serializeRS11 γ) (.var 0)) [(0, t)] L ∧
        IsCompressedRepOf L t γ
  let M2 : PolyF → Prop := fun F ↦ F.constsInhabited = true →
    ∀ (xTy : NormTy) (U : Finset NormTy) (N b bVar nextVar : ℕ)
      (arg : Expr) (ρ : ValEnv) (t_vtg t_orig : ValTree),
      bVar < nextVar →
      polyFinset F xTy ⊆ U →
      2 * (U.sum repSizePoly).eval N + maxTyBits U + 10 ≤ b →
      ρ.lookup bVar = some (ValTree.ofNat b) →
      EvalVal arg ρ t_vtg →
      PolyMatchesRep F xTy t_vtg t_orig →
      t_orig.compressedSize ≤ N →
      ∃ L : ValTree,
        EvalVal (serializePolyRS11 F xTy bVar nextVar arg) ρ L ∧
        IsCompressedRepOf L t_orig (F.applyNorm xTy)
  have hunit : M1 .unit := by
    intro _ t ht
    cases ht with
    | unit =>
      let w := Vtg.ofValTree .unit .unit .unit
      have hunf_w : w.unfold = .unit := (Heap.allocTree_spec Heap.empty .unit).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_unit (v := w) rfl)
      rw [hunf_w] at hrep
      exact ⟨encVtgNodes [.unit],
        evalVal_eVtgUnitRS1 (EvalVal.var (x := 0) (v := .unit) (by simp)), hrep⟩
  have hmu : ∀ P : PolyF, M2 P → M1 (.mu P) := by
    intro P ihP hinh t ht
    have hc : P.constsInhabited = true := by
      simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh; exact hinh.2
    let U := tyFinset (.mu P)
    let N := t.compressedSize
    let b := (clockPolyMu P).eval N
    have hb_eq : b = 2 * (U.sum repSizePoly).eval N + maxTyBits U + 10 := by
      simp [b, clockPolyMu, U, add_assoc]
    have hPsub : polyFinset P (.mu P) ⊆ U := by
      intro σ hσ; simp [U, tyFinset, hσ]
    let stepBody := Expr.app (eVtgMuStepS P)
      (.pair (.var 1) (serializePolyRS11 P (.mu P) 1 3 (.var 2)))
    let ρ1 : ValEnv := ValEnv.extend (ValEnv.extend [(0, t)] 0 t) 1 (ValTree.ofNat b)
    have hfold_strong : ∀ (k : ℕ) (w : ValTree), w.cSize = k → w.HasType (.mu P) →
        w.compressedSize ≤ N →
        ∃ L : ValTree, EvalValFold P tyVtg 2 stepBody ρ1 w L ∧ IsCompressedRepOf L w (.mu P) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro w hwk hty hwN
        cases hty with
        | @constr _ u hu_ty =>
          have happ : ∀ (F : PolyF) (v : ValTree),
              v.HasType (F.applyNorm (.mu P)) → v.compressedSize ≤ N →
              v.cSize < k →
              ∃ v_vtg, EvalValApplyP P F tyVtg 2 stepBody ρ1 v v_vtg ∧
                PolyMatchesRep F (.mu P) v_vtg v := by
            intro F
            induction F using PolyF.recOn' with
            | id =>
              intro v hv hvN hvk
              obtain ⟨L, hf_ev, hrep_L⟩ := ihk v.cSize hvk v rfl hv hvN
              exact ⟨L, .id hf_ev, hrep_L⟩
            | const A =>
              intro v hv _ _
              exact ⟨v, .const, rfl, hv⟩
            | sum F₁ F₂ ih₁ ih₂ =>
              intro v hv hvN hvk
              cases hv with
              | @inj_left _ _ c hc =>
                have hc_sub : c ∈ (ValTree.inj true (F₁.applyNorm (.mu P))
                    (F₂.applyNorm (.mu P)) c).subtrees := by
                  simp [ValTree.mem_subtrees_self]
                have hcN : c.compressedSize ≤ N :=
                  le_trans (ValTree.compressedSize_le_of_mem_subtrees hc_sub) hvN
                obtain ⟨c_vtg, hc_ev, hc_pm⟩ := ih₁ c hc hcN (by simpa using hvk)
                exact ⟨.inj true (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) c_vtg,
                  .sum hc_ev, Or.inl ⟨c_vtg, c, rfl, rfl, hc_pm⟩⟩
              | @inj_right _ _ c hc =>
                have hc_sub : c ∈ (ValTree.inj false (F₁.applyNorm (.mu P))
                    (F₂.applyNorm (.mu P)) c).subtrees := by
                  simp [ValTree.mem_subtrees_self]
                have hcN : c.compressedSize ≤ N :=
                  le_trans (ValTree.compressedSize_le_of_mem_subtrees hc_sub) hvN
                obtain ⟨c_vtg, hc_ev, hc_pm⟩ := ih₂ c hc hcN (by simpa using hvk)
                exact ⟨.inj false (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) c_vtg,
                  .sum hc_ev, Or.inr ⟨c_vtg, c, rfl, rfl, hc_pm⟩⟩
            | prod F₁ F₂ ih₁ ih₂ =>
              intro v hv hvN hvk
              cases hv with
              | @pair _ _ v₁ v₂ hv₁ hv₂ =>
                have h1_sub : v₁ ∈ (ValTree.pair (F₁.applyNorm (.mu P))
                    (F₂.applyNorm (.mu P)) v₁ v₂).subtrees := by
                  simp [ValTree.mem_subtrees_self]
                have h2_sub : v₂ ∈ (ValTree.pair (F₁.applyNorm (.mu P))
                    (F₂.applyNorm (.mu P)) v₁ v₂).subtrees := by
                  simp [ValTree.mem_subtrees_self]
                simp only [ValTree.cSize_pair] at hvk
                obtain ⟨r₁, hev₁, hpm₁⟩ := ih₁ v₁ hv₁
                  (le_trans (ValTree.compressedSize_le_of_mem_subtrees h1_sub) hvN) (by omega)
                obtain ⟨r₂, hev₂, hpm₂⟩ := ih₂ v₂ hv₂
                  (le_trans (ValTree.compressedSize_le_of_mem_subtrees h2_sub) hvN) (by omega)
                exact ⟨.pair (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) r₁ r₂,
                  .prod hev₁ hev₂, ⟨r₁, r₂, v₁, v₂, rfl, rfl, hpm₁, hpm₂⟩⟩
          have hu_sub : u ∈ (ValTree.constr P u).subtrees := by
            simp [ValTree.mem_subtrees_self]
          have huN : u.compressedSize ≤ N :=
            le_trans (ValTree.compressedSize_le_of_mem_subtrees hu_sub) hwN
          have huk : u.cSize < k := by simp only [
                                         ValTree.cSize_constr] at hwk; omega
          obtain ⟨u_vtg, happ_u, hpm_u⟩ := happ P u hu_ty huN huk
          let ρ2 := ρ1.extend 2 u_vtg
          obtain ⟨L_u, hev_poly, hrep_u⟩ := ihP hc (.mu P) U N b 1 3 (.var 2) ρ2 u_vtg u
            (by omega) hPsub (by omega) (by simp [ρ2, ρ1]) (EvalVal.var (by simp [ρ2])) hpm_u huN
          have hL_bd := cSize_le_sum_repSizePoly (hPsub (applyNorm_mem_polyFinset P (.mu P)))
            huN hrep_u
          obtain ⟨H_u, rfl, hpos_u, hunf_u, hty_u, hms_u, hall_u⟩ := hrep_u
          have hlen_le : H_u.nodes.length ≤ b := by
            have := cSize_encVtgNodes_ge_two_mul H_u.nodes; omega
          have hev_step : EvalVal stepBody ρ2
              (encVtgNodes (H_u.nodes ++ [.constr P (H_u.nodes.length - 1)])) :=
            evalVal_eVtgMuStepS P hlen_le
              (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H_u.nodes)
                (EvalVal.var (by simp [ρ2, ρ1])) hev_poly)
          let vw := Vtg.ofValTree (.constr P u) (.mu P) (.constr hu_ty)
          have hunf_vw : vw.unfold = .constr P u := (Heap.allocTree_spec Heap.empty _).1
          have hrep_w := isCompressedRepOf_iff_vtgCompressedRep.mpr
            (vtgCompressedRep_push_constr (w := vw) hpos_u hms_u hall_u hty_u rfl
              (by rw [hunf_vw, hunf_u]))
          rw [hunf_vw] at hrep_w
          exact ⟨_, .constr happ_u hev_step, hrep_w⟩
    obtain ⟨L_res, hfold_ev, hrep_res⟩ := hfold_strong t.cSize t rfl ht (le_refl N)
    refine ⟨L_res, ?_, hrep_res⟩
    refine .app (EvalVal.var (x := 0) (v := t) (by simp)) ?_
    let ρ0 := ValEnv.extend [(0, t)] 0 t
    change EvalVal _ ρ0 _
    have hcs_ev : EvalVal (.prim (.cs P) (.var 0)) ρ0 (ValTree.ofNat N) :=
      .prim (EvalVal.var (x := 0) (v := t) (by simp [ρ0]))
    have hb_ev : EvalVal (.app (ePoly (clockPolyMu P)) (.prim (.cs P) (.var 0))) ρ0
        (ValTree.ofNat b) := evalVal_ePoly (clockPolyMu P) hcs_ev
    refine .app hb_ev ?_
    exact .toNorm (.fold (EvalVal.var (x := 0) (v := t) (by simp [ρ0])) hfold_ev)
  have hsum : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.sum γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh t ht
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    cases ht with
    | @inj_left _ _ u hu =>
      obtain ⟨L₁, hev₁, H₁, rfl, hpos₁, hunf₁, hty₁, hms₁, hall₁⟩ := ih₁ hinh.1 u hu
      let w := Vtg.ofValTree (.inj true γ₁ γ₂ u) (.sum γ₁ γ₂) (.inj_left hu)
      have hunf_w : w.unfold = .inj true γ₁ γ₂ u := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := true) hpos₁ hms₁ hall₁ hty₁ rfl
          (by rw [hunf_w, hunf₁]))
      rw [hunf_w] at hrep
      have hev_app := evalVal_app_closed_of_var0_RS11 (hasTypeRS11_serialize_mutual.1 γ₁ hinh.1)
        (EvalVal.var (x := 1) (ρ := (ValEnv.extend [(0, .inj true γ₁ γ₂ u)] 0
          (.inj true γ₁ γ₂ u)).extend 1 u) (v := u) (by simp)) hev₁
      exact ⟨_, .app (EvalVal.var (x := 0) (v := .inj true γ₁ γ₂ u) (by simp))
        (evalVal_case_true (EvalVal.var (x := 0) (v := .inj true γ₁ γ₂ u) (by simp))
          (evalVal_eVtgInjRS1 true γ₁ γ₂ hev_app)), hrep⟩
    | @inj_right _ _ u hu =>
      obtain ⟨L₂, hev₂, H₂, rfl, hpos₂, hunf₂, hty₂, hms₂, hall₂⟩ := ih₂ hinh.2 u hu
      let w := Vtg.ofValTree (.inj false γ₁ γ₂ u) (.sum γ₁ γ₂) (.inj_right hu)
      have hunf_w : w.unfold = .inj false γ₁ γ₂ u := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := false) hpos₂ hms₂ hall₂ hty₂ rfl
          (by rw [hunf_w, hunf₂]))
      rw [hunf_w] at hrep
      have hev_app := evalVal_app_closed_of_var0_RS11 (hasTypeRS11_serialize_mutual.1 γ₂ hinh.2)
        (EvalVal.var (x := 2) (ρ := (ValEnv.extend [(0, .inj false γ₁ γ₂ u)] 0
          (.inj false γ₁ γ₂ u)).extend 2 u) (v := u) (by simp)) hev₂
      exact ⟨_, .app (EvalVal.var (x := 0) (v := .inj false γ₁ γ₂ u) (by simp))
        (evalVal_case_false (EvalVal.var (x := 0) (v := .inj false γ₁ γ₂ u) (by simp))
          (evalVal_eVtgInjRS1 false γ₁ γ₂ hev_app)), hrep⟩
  have hprod : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.prod γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh t ht
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    cases ht with
    | @pair _ _ u₁ u₂ hu₁ hu₂ =>
      obtain ⟨L₁, hev₁, H₁, rfl, hpos₁, hunf₁, hty₁, _, _⟩ := ih₁ hinh.1 u₁ hu₁
      obtain ⟨L₂, hev₂, H₂, rfl, hpos₂, hunf₂, hty₂, _, _⟩ := ih₂ hinh.2 u₂ hu₂
      let ρ0 := ValEnv.extend [(0, .pair γ₁ γ₂ u₁ u₂)] 0 (.pair γ₁ γ₂ u₁ u₂)
      have hp1 := evalVal_app_closed_of_var0_RS11 (hasTypeRS11_serialize_mutual.1 γ₁ hinh.1)
        (evalVal_proj_true (EvalVal.var (x := 0) (ρ := ρ0) (v := .pair γ₁ γ₂ u₁ u₂) (by simp [ρ0])))
        hev₁
      have hp2 := evalVal_app_closed_of_var0_RS11 (hasTypeRS11_serialize_mutual.1 γ₂ hinh.2)
        (evalVal_proj_false
          (EvalVal.var (x := 0) (ρ := ρ0) (v := .pair γ₁ γ₂ u₁ u₂) (by simp [ρ0])))
        hev₂
      let w := Vtg.ofValTree (.pair γ₁ γ₂ u₁ u₂) (.prod γ₁ γ₂) (.pair hu₁ hu₂)
      have hunf_w : w.unfold = .pair γ₁ γ₂ u₁ u₂ := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_merge_pair (w := w) hpos₁ hpos₂ hty₁ hty₂ rfl
          (by rw [hunf_w, hunf₁, hunf₂]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (EvalVal.var (by simp))
        (evalVal_eVtgPairRS1 γ₁ γ₂ hpos₁ hpos₂
          (evalVal_pair' (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes) hp1 hp2)),
        hrep⟩
  have hpid : M2 .id := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ harg hpm _
    exact ⟨_, harg, hpm⟩
  have hpconst : ∀ A : NormTy, M1 A → M2 (.const A) := by
    intro A ihA hinh _ _ _ _ _ _ arg ρ t_vtg t_orig _ _ _ _ harg hpm _
    obtain ⟨rfl, htA⟩ := hpm
    obtain ⟨L, hev, hrep⟩ := ihA hinh t_vtg htA
    exact ⟨L, .toSafe (evalVal_app_closed_of_var0_RS11
      (hasTypeRS11_serialize_mutual.1 A hinh) harg hev), hrep⟩
  have hpsum : ∀ F₁ F₂ : PolyF, M2 F₁ → M2 F₂ → M2 (.sum F₁ F₂) := by
    intro F₁ F₂ ih₁ ih₂ hc xTy U N b bVar nextVar arg ρ t_vtg t_orig
      hlt hsub hb hρb harg hpm htN
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    have hsub1 : polyFinset F₁ xTy ⊆ U := fun σ hσ ↦ hsub (by simp [polyFinset, hσ])
    have hsub2 : polyFinset F₂ xTy ⊆ U := fun σ hσ ↦ hsub (by simp [polyFinset, hσ])
    have hne : bVar ≠ nextVar := Nat.ne_of_lt hlt
    rcases hpm with ⟨u₁, u₂, rfl, rfl, hpm₁⟩ | ⟨u₁, u₂, rfl, rfl, hpm₂⟩
    · have hu2N : u₂.compressedSize ≤ N :=
        le_trans (ValTree.compressedSize_le_of_mem_subtrees
          (by simp [ValTree.mem_subtrees_self])) htN
      let ρ' := ρ.extend nextVar u₁
      obtain ⟨L₁, hev₁, hrep₁⟩ := ih₁ hc.1 xTy U N b bVar (nextVar + 1) (.var nextVar) ρ' u₁ u₂
        (by omega) hsub1 hb (by simp [ρ', hne, hρb]) (EvalVal.var (by simp [ρ'])) hpm₁ hu2N
      have hL_bd := cSize_le_sum_repSizePoly (hsub1 (applyNorm_mem_polyFinset F₁ xTy)) hu2N hrep₁
      obtain ⟨H₁, rfl, hpos₁, hunf₁, hty₁, hms₁, hall₁⟩ := hrep₁
      have hlen_le : H₁.nodes.length ≤ b := by
        have := cSize_encVtgNodes_ge_two_mul H₁.nodes; omega
      have hu2_ty : u₂.HasType (F₁.applyNorm xTy) := by rw [← hunf₁]; exact H₁.hasType_unfold hty₁
      let w := Vtg.ofValTree (.inj true (F₁.applyNorm xTy) (F₂.applyNorm xTy) u₂)
        (.sum (F₁.applyNorm xTy) (F₂.applyNorm xTy)) (.inj_left hu2_ty)
      have hunf_w : w.unfold = .inj true (F₁.applyNorm xTy) (F₂.applyNorm xTy) u₂ :=
        (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := true) hpos₁ hms₁ hall₁ hty₁ rfl
          (by rw [hunf_w, hunf₁]))
      rw [hunf_w] at hrep
      exact ⟨_, evalVal_case_true harg
        (evalVal_eVtgInjStepS true (F₁.applyNorm xTy) (F₂.applyNorm xTy) hlen_le
          (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H₁.nodes)
            (EvalVal.var (by simp [hne, hρb])) hev₁)), hrep⟩
    · have hu2N : u₂.compressedSize ≤ N :=
        le_trans (ValTree.compressedSize_le_of_mem_subtrees
          (by simp [ValTree.mem_subtrees_self])) htN
      let ρ' := ρ.extend nextVar u₁
      obtain ⟨L₂, hev₂, hrep₂⟩ := ih₂ hc.2 xTy U N b bVar (nextVar + 1) (.var nextVar) ρ' u₁ u₂
        (by omega) hsub2 hb (by simp [ρ', hne, hρb]) (EvalVal.var (by simp [ρ'])) hpm₂ hu2N
      have hL_bd := cSize_le_sum_repSizePoly (hsub2 (applyNorm_mem_polyFinset F₂ xTy)) hu2N hrep₂
      obtain ⟨H₂, rfl, hpos₂, hunf₂, hty₂, hms₂, hall₂⟩ := hrep₂
      have hlen_le : H₂.nodes.length ≤ b := by
        have := cSize_encVtgNodes_ge_two_mul H₂.nodes; omega
      have hu2_ty : u₂.HasType (F₂.applyNorm xTy) := by rw [← hunf₂]; exact H₂.hasType_unfold hty₂
      let w := Vtg.ofValTree (.inj false (F₁.applyNorm xTy) (F₂.applyNorm xTy) u₂)
        (.sum (F₁.applyNorm xTy) (F₂.applyNorm xTy)) (.inj_right hu2_ty)
      have hunf_w : w.unfold = .inj false (F₁.applyNorm xTy) (F₂.applyNorm xTy) u₂ :=
        (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := false) hpos₂ hms₂ hall₂ hty₂ rfl
          (by rw [hunf_w, hunf₂]))
      rw [hunf_w] at hrep
      exact ⟨_, evalVal_case_false harg
        (evalVal_eVtgInjStepS false (F₁.applyNorm xTy) (F₂.applyNorm xTy) hlen_le
          (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H₂.nodes)
            (EvalVal.var (by simp [hne, hρb])) hev₂)), hrep⟩
  have hpprod : ∀ F₁ F₂ : PolyF, M2 F₁ → M2 F₂ → M2 (.prod F₁ F₂) := by
    intro F₁ F₂ ih₁ ih₂ hc xTy U N b bVar nextVar arg ρ t_vtg t_orig
      hlt hsub hb hρb harg hpm htN
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    have hsub1 : polyFinset F₁ xTy ⊆ U := fun σ hσ ↦ hsub (by simp [polyFinset, hσ])
    have hsub2 : polyFinset F₂ xTy ⊆ U := fun σ hσ ↦ hsub (by simp [polyFinset, hσ])
    obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, hpm₁, hpm₂⟩ := hpm
    have hb1N : b₁.compressedSize ≤ N :=
      le_trans (ValTree.compressedSize_le_of_mem_subtrees
        (by simp [ValTree.mem_subtrees_self])) htN
    have hb2N : b₂.compressedSize ≤ N :=
      le_trans (ValTree.compressedSize_le_of_mem_subtrees
        (by simp [ValTree.mem_subtrees_self])) htN
    obtain ⟨L₁, hev₁, hrep₁⟩ := ih₁ hc.1 xTy U N b bVar nextVar (.proj true arg) ρ a₁ b₁
      hlt hsub1 hb hρb (evalVal_proj_true harg) hpm₁ hb1N
    obtain ⟨L₂, hev₂, hrep₂⟩ := ih₂ hc.2 xTy U N b bVar nextVar (.proj false arg) ρ a₂ b₂
      hlt hsub2 hb hρb (evalVal_proj_false harg) hpm₂ hb2N
    have hbd1 := cSize_le_sum_repSizePoly (hsub1 (applyNorm_mem_polyFinset F₁ xTy)) hb1N hrep₁
    have hbd2 := cSize_le_sum_repSizePoly (hsub2 (applyNorm_mem_polyFinset F₂ xTy)) hb2N hrep₂
    have hbits_le : (NormTy.prod (F₁.applyNorm xTy) (F₂.applyNorm xTy)).encodeBits.length ≤
        maxTyBits U :=
      encodeBits_length_le_maxTyBits (hsub (by simp [polyFinset]))
    obtain ⟨H₁, rfl, hpos₁, hunf₁, hty₁, _, _⟩ := hrep₁
    obtain ⟨H₂, rfl, hpos₂, hunf₂, hty₂, _, _⟩ := hrep₂
    have hb1_ty : b₁.HasType (F₁.applyNorm xTy) := by rw [← hunf₁]; exact H₁.hasType_unfold hty₁
    have hb2_ty : b₂.HasType (F₂.applyNorm xTy) := by rw [← hunf₂]; exact H₂.hasType_unfold hty₂
    let w := Vtg.ofValTree (.pair (F₁.applyNorm xTy) (F₂.applyNorm xTy) b₁ b₂)
      (.prod (F₁.applyNorm xTy) (F₂.applyNorm xTy)) (.pair hb1_ty hb2_ty)
    have hunf_w : w.unfold = .pair (F₁.applyNorm xTy) (F₂.applyNorm xTy) b₁ b₂ :=
      (Heap.allocTree_spec Heap.empty _).1
    have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
      (vtgCompressedRep_merge_pair (w := w) hpos₁ hpos₂ hty₁ hty₂ rfl
        (by rw [hunf_w, hunf₁, hunf₂]))
    rw [hunf_w] at hrep
    exact ⟨_, evalVal_eVtgPairStepS (F₁.applyNorm xTy) (F₂.applyNorm xTy) hpos₁ hpos₂ (by omega)
      (evalVal_pair' (ValTree.hasType_ofNat b)
        (.pair (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes))
        (EvalVal.var hρb)
        (evalVal_pair' (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes) hev₁ hev₂)),
      hrep⟩
  exact ⟨fun γ ↦ @NormTy.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod γ,
    fun F ↦ @PolyF.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod F⟩

/-- **Theorem `t:ser:RSmii`** (`ms.tex:2717-2806`): for every inhabited ground type `γ`,
`serialize_γ` is `RS₁.₁⁻`-computable (witnessed by `serializeRS11 γ : γ → tyVtg`, producing a
compressed `tyVtg` representation for every type-`γ` value). -/
theorem theorem_ser_RSmii {γ : NormTy} (hγ : γ.isInhabited = true) :
    HasTypeRS11 [] (serializeRS11 γ) (.arrow (RTy.ofNorm γ) (RTy.ofNorm tyVtg)) ∧
    ∃ F_ser : ValTree → ValTree,
      RS11Computable γ tyVtg F_ser ∧
      ComputesFun (serializeRS11 γ) γ tyVtg F_ser ∧
      ∀ (t : ValTree), t.HasType γ → IsCompressedRepOf (F_ser t) t γ := by
  have hty := hasTypeRS11_serialize_mutual.1 γ hγ
  have hev_all := evalVal_serializeRS11_mutual.1 γ hγ
  classical
  let F_ser : ValTree → ValTree := fun t ↦
    if ht : t.HasType γ then Classical.choose (hev_all t ht) else .unit
  have hcomp : ComputesFun (serializeRS11 γ) γ tyVtg F_ser := by
    obtain ⟨z, body, hlam, hbody⟩ := hty.arrow_eq_lam
    rw [hlam] at hty ⊢
    refine computesFun_of_evalVal_RS hty fun t ht ↦ ?_
    have hspec := Classical.choose_spec (hev_all t ht)
    have hL_eq : F_ser t = Classical.choose (hev_all t ht) := by simp [F_ser, ht]
    rw [hL_eq]
    generalize Classical.choose (hev_all t ht) = L at hspec
    have hspec_ev : EvalVal (.app (.lam z body) (.var 0)) [(0, t)] L := by
      rw [← hlam]; exact hspec.1
    cases hspec_ev with
    | app hvar hb =>
      cases hvar with
      | var hlu =>
        simp only [ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        exact hb.env_congr fun y hy ↦ by
          obtain ⟨_, hl⟩ := hasTypeRS11_fv_mem hbody y hy
          simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hl
          split_ifs at hl with hyz
          subst hyz; simp [ValEnv.extend_eq_cons]
  refine ⟨hty, F_ser, ⟨serializeRS11 γ, hty, hcomp⟩, hcomp, fun t ht ↦ ?_⟩
  simpa [F_ser, ht] using (Classical.choose_spec (hev_all t ht)).2

/-! ### Theorem `t:rsii:comp` (`RS₁.₁⁻` Completeness) -/

/-- **Theorem `t:rsii:comp` (`RS₁.₁⁻` Completeness)** (`ms.tex:2808-2817`):
every DP-poly-cost `S₁⁻`-function `f : γ₁ → γ₀` computing `F : ValTree → ValTree` is
`RS₁.₁⁻`-computable. -/
theorem theorem_rsii_comp {f : Expr} {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hcomp : ComputesFun f γ₁ γ₀ F)
    (hdp : IsPolyCostDP f γ₁) :
    RS11Computable γ₁ γ₀ F := by
  have hγ₁ : γ₁.isInhabited = true := hf.inhabited.1
  have hγ₀ : γ₀.isInhabited = true := hf.inhabited.2
  obtain ⟨fHatRS1, FHat, hty_hat_rs, _, _, _, hcomp_hat, _, hFHat_rep, _, _⟩ :=
    theorem_dp_byhand hf hcomp hdp
  have hty_ser := hasTypeRS11_serialize_mutual.1 γ₁ hγ₁
  have hty_hat : HasTypeRS11 [] fHatRS1 (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) :=
    hty_hat_rs.toRS11
  have hty_des : HasTypeRS11 [] (deserializeRS1 γ₀) (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm γ₀)) :=
    (hasTypeRS1_deserializeRS1 hγ₀ []).toRS11
  let fComp : Expr := .lam 0 (.app (deserializeRS1 γ₀)
    (.app fHatRS1 (.app (serializeRS11 γ₁) (.var 0))))
  have hty_comp : HasTypeRS11 [] fComp (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)) :=
    .lam (by simp [hγ₁])
      (.app (hasTypeRS11_weaken_closed hty_des _)
        (.app (hasTypeRS11_weaken_closed hty_hat _)
          (.app (hasTypeRS11_weaken_closed hty_ser _)
            (.var (by simp) (by simp [hγ₁])))))
  refine ⟨fComp, hty_comp, computesFun_of_evalVal_RS hty_comp fun t ht ↦ ?_⟩
  obtain ⟨L_ser, hser_ev, hrep_ser⟩ := evalVal_serializeRS11_mutual.1 γ₁ hγ₁ t ht
  obtain ⟨H_s, rfl, hpos_s, hunf_s, hty_s, _, hall_s⟩ := hrep_ser
  let v_s : Vtg := ⟨H_s, H_s.len - 1, γ₁, hty_s⟩
  have hrep_vs : VtgRepresents (encVtgNodes H_s.nodes) v_s :=
    vtgRepresents_self_of_all_reach H_s γ₁ hpos_s hty_s hall_s
  have hFHat_vs : IsCompressedRepOf (FHat (encVtgNodes H_s.nodes)) (F t) γ₀ := by
    have h1 := hFHat_rep v_s rfl (encVtgNodes H_s.nodes) hrep_vs
    rwa [show v_s.unfold = t from hunf_s] at h1
  obtain ⟨w, _, hw_ev⟩ := exists_evalVal_of_hasTypeRS1 hty_hat_rs (hasType_encVtgNodes H_s.nodes)
  have hcomp_eq : FHat (encVtgNodes H_s.nodes) =
      evalFunOfRS1 fHatRS1 tyVtg tyVtg hty_hat_rs (encVtgNodes H_s.nodes) := by
    let v_in := Vtg.ofValTree (encVtgNodes H_s.nodes) tyVtg (hasType_encVtgNodes H_s.nodes)
    have hunf_in : v_in.unfold = encVtgNodes H_s.nodes := (Heap.allocTree_spec Heap.empty _).1
    obtain ⟨r₁, H₁, c₁, he₁, _, hu₁⟩ := hcomp_hat v_in.heap 0 v_in.root v_in.well_typed
    obtain ⟨r₂, H₂, c₂, he₂, _, hu₂⟩ :=
      evalFunOfRS1_computesFun hty_hat_rs v_in.heap 0 v_in.root v_in.well_typed
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he₁ he₂
    rw [← hunf_in]; exact hu₁.symm.trans hu₂
  have hw_eq : FHat (encVtgNodes H_s.nodes) = w :=
    hcomp_eq.trans (evalFunOfRS1_eq_of_evalVal hty_hat_rs (hasType_encVtgNodes H_s.nodes) hw_ev)
  have hhat_ev : EvalVal (.app fHatRS1 (.app (serializeRS11 γ₁) (.var 0))) [(0, t)]
      (FHat (encVtgNodes H_s.nodes)) := by
    rw [hw_eq]
    exact evalVal_app_closed_of_var0_RS11 hty_hat hser_ev hw_ev
  obtain ⟨H_o, hFHat_eq, hpos_o, hunf_o, hty_o, _, hall_o⟩ := hFHat_vs
  let v_o : Vtg := ⟨H_o, H_o.len - 1, γ₀, hty_o⟩
  have hrep_vo : VtgRepresents (FHat (encVtgNodes H_s.nodes)) v_o := by
    rw [hFHat_eq]
    exact vtgRepresents_self_of_all_reach H_o γ₀ hpos_o hty_o hall_o
  have hdes_ev := evalVal_deserializeRS1 hγ₀ (v := v_o) rfl hrep_vo hhat_ev
  change EvalVal _ _ (H_o.unfold (H_o.len - 1)) at hdes_ev
  rwa [hunf_o] at hdes_ev

/-! ### Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-sequential branching binary tree functor `P(t) = 1 + t × t` (`degree = 2`). -/
@[expose] def polyBinTree : PolyF := .sum (.const .unit) (.prod .id .id)

/-- Non-sequential binary tree ground type `tyBinTree = μt.(1 + t × t)`. -/
@[expose] def tyBinTree : NormTy := .mu polyBinTree

/-- `tyBinTree` is inhabited and strictly non-sequential (`degree = 2 > 1`). -/
theorem tyBinTree_inhabited_and_nonHSeq :
    tyBinTree.isInhabited = true ∧ tyBinTree.isHSeq = false := by
  decide

/-- Pure mirror function on `tyBinTree` value trees swapping left and right subtrees. -/
@[expose] def binTreeMirrorVal : ValTree → ValTree
  | .constr P (.inj false t₁ t₂ (.pair a b l r)) =>
    .constr P (.inj false t₁ t₂ (.pair a b (binTreeMirrorVal r) (binTreeMirrorVal l)))
  | t => t

/-- Closed `S₁⁻` program `eBinTreeMirror : tyBinTree → tyBinTree` mirroring a binary tree by a
branching `fold_{tyBinTree}` recursion. -/
@[expose] def eBinTreeMirror : Expr :=
  .lam 0 (.fold polyBinTree tyBinTree
    (.lam 1 (.constr polyBinTree (.case (.var 1)
      2 (.inj true .unit (.prod tyBinTree tyBinTree) .unit)
      3 (.inj false .unit (.prod tyBinTree tyBinTree)
          (.pair (.proj false (.var 3)) (.proj true (.var 3)))))))
    (.var 0))

/-- Non-degenerate joint-hypothesis witness: `eBinTreeMirror` is a closed DP-poly-cost `S₁⁻`
function over the non-sequential branching type `tyBinTree`, satisfying all hypotheses of
Theorem `t:dp:byhand` and Theorem `t:rsii:comp` (hence `binTreeMirrorVal` is `RS₁.₁⁻`-computable).
-/
theorem nonvacuity_binTree_mirror :
    HasTypeS1 [] eBinTreeMirror (.arrow tyBinTree tyBinTree) ∧
    IsPolyCostDP eBinTreeMirror tyBinTree ∧
    ComputesFun eBinTreeMirror tyBinTree tyBinTree binTreeMirrorVal ∧
    RS11Computable tyBinTree tyBinTree binTreeMirrorVal := by
  have hinh : tyBinTree.isInhabited = true := tyBinTree_inhabited_and_nonHSeq.1
  have hpair_inh : (NormTy.prod tyBinTree tyBinTree).isInhabited = true := by
    simp [NormTy.isInhabited, hinh]
  have hsum_inh : (NormTy.sum .unit (.prod tyBinTree tyBinTree)).isInhabited = true := by
    simp [NormTy.isInhabited, hinh]
  have hty : HasTypeS1 [] eBinTreeMirror (.arrow tyBinTree tyBinTree) := by
    refine .lam hinh (.fold hinh ?_ (.var (by simp [tyBinTree]) hinh))
    refine .lam hsum_inh (.constr hinh (.case (.var (by simp [polyBinTree])
        hsum_inh)
      (.inj rfl hpair_inh .unit)
      (.inj rfl hpair_inh (.pair (.proj (b := false) (.var (by simp [tyBinTree]) hpair_inh))
        (.proj (b := true) (.var (by simp [tyBinTree]) hpair_inh))))))
  let eRS : Expr := .lam 0 (.toNorm (.fold polyBinTree tyBinTree
    (.lam 1 (.constrS polyBinTree (.case (.var 1)
      2 (.inj true .unit (.prod tyBinTree tyBinTree) (.toSafe .unit))
      3 (.inj false .unit (.prod tyBinTree tyBinTree)
          (.pair (.proj false (.var 3)) (.proj true (.var 3)))))))
    (.var 0)))
  have hrs : HasTypeRS1 [] eRS (.arrow (RTy.ofNorm tyBinTree) (RTy.ofNorm tyBinTree)) := by
    refine .lam (by simp [hinh]) ?_
    let Γ₀ := Ctx.extend [] 0 (RTy.ofNorm tyBinTree)
    change HasTypeRS1 Γ₀ _ _
    have htn : (safeTy tyBinTree).toNormRTy = RTy.ofNorm tyBinTree := by
      simp
    rw [← htn]
    have hfold : HasTypeRS1 Γ₀
        (.fold polyBinTree tyBinTree
          (.lam 1 (.constrS polyBinTree (.case (.var 1)
            2 (.inj true .unit (.prod tyBinTree tyBinTree) (.toSafe .unit))
            3 (.inj false .unit (.prod tyBinTree tyBinTree)
                (.pair (.proj false (.var 3)) (.proj true (.var 3)))))))
          (.var 0))
        (.ground (safeTy tyBinTree)) := by
      have hsd : (polyBinTree.applyRTy (safeTy tyBinTree)).isInhabited = true := by
        simp [polyBinTree, hinh]
      have hsafe_inh : (safeTy tyBinTree).isInhabited = true := by
        simp [hinh]
      have hspair_inh : (RTy.prod (safeTy tyBinTree) (safeTy tyBinTree)).isInhabited = true := by
        simp [hinh]
      have hstep : HasTypeRS1 Γ₀
          (.lam 1 (.constrS polyBinTree (.case (.var 1)
            2 (.inj true .unit (.prod tyBinTree tyBinTree) (.toSafe .unit))
            3 (.inj false .unit (.prod tyBinTree tyBinTree)
                (.pair (.proj false (.var 3)) (.proj true (.var 3)))))))
          (.arrow (polyBinTree.applyRTy (safeTy tyBinTree)) (safeTy tyBinTree)) := by
        refine .lam hsd (.constrS hinh ?_)
        refine .case (Or.inr (by simp))
          (.var (γ := .sum .normUnit (.prod (safeTy tyBinTree) (safeTy tyBinTree)))
            (by simp [polyBinTree]) hsd)
          (hasTypeRS1_injS (b := true) rfl hpair_inh (.toSafe .unit))
          (hasTypeRS1_injS (b := false) rfl hpair_inh
            (.pair (.proj (b := false)
                (.var (γ := .prod (safeTy tyBinTree) (safeTy tyBinTree)) (by simp) hspair_inh))
              (.proj (b := true)
                (.var (γ := .prod (safeTy tyBinTree) (safeTy tyBinTree)) (by simp) hspair_inh))))
      have hv0 : HasTypeRS1 Γ₀ (.var 0) (.ground (.normMu polyBinTree)) :=
        .var (by simp [Γ₀, tyBinTree])
          (by simp [show (NormTy.mu polyBinTree).isInhabited = true
            from hinh])
      have hf1 := HasTypeRSExt.fold (I := primNone) (P := polyBinTree) (γ := RTy.ofNorm tyBinTree)
        hinh hstep hv0
      simpa [RTy.toNorm_ofNorm] using hf1
    refine .toNorm ?_ hfold
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact ⟨RTy.ofNorm tyBinTree, by simp [Γ₀], by simp⟩
  have hdp : IsPolyCostDP eBinTreeMirror tyBinTree := by
    obtain ⟨q, hq⟩ := theorem_rsmi_sound_1 hrs
    refine ⟨q, fun H x₁ r₁ hr₁ r₀ H' c hdp_ev ↦ ?_⟩
    have hwtR : Env.WellTypedR H (Ctx.extend [] x₁ (RTy.ofNorm tyBinTree)) [(x₁, r₁)] := by
      intro y τ hlu
      rw [Ctx.lookup_toNorm] at hlu
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hlu
      split_ifs at hlu with hy
      · subst hy; injection hlu with hτ; subst hτ
        exact ⟨r₁, by simp, by simpa [RTy.toNorm_ofNorm] using hr₁⟩
      · simp at hlu
    have happ_rs : HasTypeRS1 (Ctx.extend [] x₁ (RTy.ofNorm tyBinTree))
        (.app eRS (.var x₁))
        (.ground (RTy.ofNorm tyBinTree)) :=
      .app (hrs.ctx_congr fun x hx ↦ by
          obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem hrs x hx; simp at hlu)
        (.var (by simp) (by simp [hinh]))
    obtain ⟨r₀', H'', c', hdp_rs, _⟩ := EvalDP.totality_and_hasType_RS happ_rs hwtR
    have her : (Expr.app eRS (.var x₁)).eraseRS1 = Expr.app eBinTreeMirror (.var x₁) := rfl
    have hdp_er := hdp_rs.eraseRS1
    rw [her] at hdp_er
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det hdp_ev hdp_er
    exact hq H x₁ r₁ hr₁ r₀ H' c hdp_rs
  have hcomp : ComputesFun eBinTreeMirror tyBinTree tyBinTree binTreeMirrorVal := by
    refine computesFun_of_evalVal_S1 hty fun t ht ↦ ?_
    refine .fold (EvalVal.var (x := 0) (v := t) (by simp)) ?_
    let stepBody := Expr.constr polyBinTree (.case (.var 1)
      2 (.inj true .unit (.prod tyBinTree tyBinTree) .unit)
      3 (.inj false .unit (.prod tyBinTree tyBinTree)
          (.pair (.proj false (.var 3)) (.proj true (.var 3)))))
    have hfold : ∀ (k : ℕ) (w : ValTree), w.cSize = k → w.HasType tyBinTree →
        EvalValFold polyBinTree tyBinTree 1 stepBody [(0, t)] w (binTreeMirrorVal w) ∧
        (binTreeMirrorVal w).HasType tyBinTree := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro w hwk hw
        cases hw with
        | @constr _ u hu =>
          cases hu with
          | @inj_left _ _ u0 hu0 =>
            cases hu0 with
            | unit =>
              refine ⟨.constr (.sum (b := true) .const)
                (.constr (evalVal_case_true
                  (EvalVal.var (x := 1)
                    (v := .inj true .unit (.prod tyBinTree tyBinTree) .unit)
                    (by simp))
                  (.inj .unit))),
                .constr (.inj_left .unit)⟩
          | @inj_right _ _ p hp =>
            cases hp with
            | @pair _ _ l r hl hr =>
              simp only [ValTree.cSize_inj, ValTree.cSize_pair,
                ValTree.cSize_constr] at hwk
              obtain ⟨hl_ev, hl_ty⟩ := ihk l.cSize (by omega) l rfl hl
              obtain ⟨hr_ev, hr_ty⟩ := ihk r.cSize (by omega) r rfl hr
              let pm := ValTree.pair tyBinTree tyBinTree (binTreeMirrorVal l) (binTreeMirrorVal r)
              refine ⟨.constr (.sum (b := false) (.prod (.id hl_ev) (.id hr_ev)))
                (.constr (evalVal_case_false
                  (EvalVal.var (x := 1)
                    (v := .inj false .unit (.prod tyBinTree tyBinTree) pm)
                    (by simp [pm]))
                  (.inj (evalVal_pair' hr_ty hl_ty
                    (evalVal_proj_false (EvalVal.var (x := 3) (v := pm) (by simp)))
                    (evalVal_proj_true (EvalVal.var (x := 3) (v := pm) (by simp))))))),
                .constr (.inj_right (.pair hr_ty hl_ty))⟩
    exact (hfold t.cSize t rfl ht).1
  exact ⟨hty, hdp, hcomp, theorem_rsii_comp hty hcomp hdp⟩

/-- Non-triviality check for `binTreeMirrorVal`: mirroring an asymmetric binary tree changes it. -/
theorem binTreeMirrorVal_nontrivial :
    let leaf : ValTree := .constr polyBinTree (.inj true .unit (.prod tyBinTree tyBinTree) .unit)
    let fork : ValTree → ValTree → ValTree := fun l r ↦
      .constr polyBinTree (.inj false .unit (.prod tyBinTree tyBinTree)
        (.pair tyBinTree tyBinTree l r))
    let sample := fork leaf (fork leaf leaf)
    sample.HasType tyBinTree ∧ binTreeMirrorVal sample ≠ sample := by
  refine ⟨.constr (.inj_right (.pair (.constr (.inj_left .unit))
    (.constr (.inj_right (.pair (.constr (.inj_left .unit)) (.constr (.inj_left .unit))))))), ?_⟩
  intro h
  simp only [binTreeMirrorVal] at h
  injection h with _ h1
  injection h1 with _ _ _ h2
  injection h2 with _ _ h3 _
  injection h3 with _ h4
  injection h4 with hfalse
  exact Bool.false_ne_true hfalse

end Papers.arxiv_2205_10348
