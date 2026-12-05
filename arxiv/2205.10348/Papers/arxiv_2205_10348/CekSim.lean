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

public import Papers.arxiv_2205_10348.CekStep

/-!
# Clocked CEK Evaluation: Lemma `l:hs:mod` and Theorem `t:hs`

This module wraps the compiled safe-tier CEK step function `eCekStep` (`CekStep.lean`) in a
polynomially clocked `fold_{tyNat}` (`eCekMod`, Figure `fig:f0'`, `ms.tex:2263-2324`), proving
**Lemma `l:hs:mod`** (`ms.tex:2724-2733`) and **Theorem `t:hs`** (`ms.tex:1825-1832`).

## Main definitions

- `eCekMod`: closed clocked `RS₁⁻` CEK evaluator `f* : tyNat × safe(γ₁) → safe(γ₀)`.

## Main results

- `hasTypeRS1_eCekMod`, `evalVal_eCekMod`: typing and exact `EvalVal` semantics of `eCekMod`.
- `lemma_hs_mod_evalVal`, `lemma_hs_mod`: **Lemma `l:hs:mod`** (`ms.tex:2724-2733`).
- `theorem_hs`: **Theorem `t:hs`** (`ms.tex:1825-1832`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Clocked CEK Evaluator `eCekMod`, Lemma `l:hs:mod`, and Theorem `t:hs` -/

/-- If `cekStepTotal s = s`, then `cekRun d s = s` for every `d`. -/
private theorem cekRun_of_step_eq_self {s : CekState} (h : cekStepTotal s = s) :
    ∀ d : ℕ, cekRun d s = s
  | 0 => rfl
  | d + 1 => by rw [cekRun_succ, h]; exact cekRun_of_step_eq_self h d

/-- Along any terminating CEK run `cekRun n s₀ = ⟨.val v₀, ρ₀, []⟩`, every step `t : ℕ` is either
an active `cekStep (cekRun t s₀) = some (cekRun (t + 1) s₀)` (with `t < n`) or already at the final
state `⟨.val v₀, ρ₀, []⟩`. -/
theorem cekRun_step_or_final {s₀ : CekState} {n : ℕ} {v₀ : ValTree} {ρ₀ : ValEnv}
    (hrun : cekRun n s₀ = ⟨.val v₀, ρ₀, []⟩) (t : ℕ) :
    (t < n ∧ cekStep (cekRun t s₀) = some (cekRun (t + 1) s₀)) ∨
    cekRun t s₀ = ⟨.val v₀, ρ₀, []⟩ := by
  by_cases htn : t < n
  · cases hs : cekStep (cekRun t s₀) with
    | some s' =>
      left
      refine ⟨htn, ?_⟩
      have hsucc : cekRun (t + 1) s₀ = cekStepTotal (cekRun t s₀) := by
        rw [cekRun_add]; rfl
      rw [hsucc, cekStepTotal_eq_getD, hs]; rfl
    | none =>
      right
      have hfix : cekStepTotal (cekRun t s₀) = cekRun t s₀ := by
        simp [cekStepTotal_eq_getD, hs]
      have hreach := cekRun_of_step_eq_self hfix (n - t)
      rw [← cekRun_add, show t + (n - t) = n by omega, hrun] at hreach
      exact hreach.symm
  · right
    have hsplit : t = n + (t - n) := by omega
    rw [hsplit, cekRun_add, hrun, cekRun_final]

/-- Closed clocked `RS₁⁻` CEK evaluator `f* : tyNat × safe(γ₁) → safe(γ₀)`
(Figure `fig:f0'` with Lemma `l:hs:mod` modifications, `ms.tex:2263-2324`, `2736-2750`).
Expects `tys[0] = γ₀` and `tys[i₁] = γ₁`. -/
@[expose] noncomputable def eCekMod (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (q₀ : Polynomial ℕ) (i₁ : ℕ) (h0 : 0 < tys.length) : Expr :=
  let E := exprs.length - 1
  let V := vars.length - 1
  let Grd := tySumList tys
  let qStep : Polynomial ℕ := Polynomial.C 3 * q₀ + Polynomial.C 1
  let initCtrl : Expr := .inj true (tyFin E) Grd (eValFinS E 0)
  let initEnv : Expr := eConsS (tyAlistEntry V Grd)
    (.pair (eValFinS V 0) (eInjSumListS tys i₁ (.proj false (.var 0))))
    (eNilS (tyAlistEntry V Grd))
  let initState : Expr := .pair initCtrl (.pair initEnv (eNilS (tyRecord E Grd)))
  let finalState : Expr := .fold polyNat (tyState E V Grd)
    (.lam 2 (.case (.var 2)
      3 initState
      4 (.app (eCekStep exprs vars tys) (.pair (.var 1) (.var 4)))))
    (.var 1)
  .lam 0
    (.app (.lam 1
      (.case (.proj true finalState)
        5 (eDefaultS (tys[0]'h0))
        6 (.app (eExtractSumListS tys 0 h0) (.var 6))))
      (.app (ePoly qStep) (.proj true (.var 0))))

/-- Typing of `eCekMod`. -/
theorem hasTypeRS1_eCekMod (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (q₀ : Polynomial ℕ) (i₁ : ℕ) (hi₁ : i₁ < tys.length) (h0 : 0 < tys.length)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eCekMod exprs vars tys q₀ i₁ h0)
      (.arrow (.prod (.normMu polyNat) (safeTy (tys[i₁]'hi₁))) (safeTy (tys[0]'h0))) := by
  have hne : tys ≠ [] := by intro h; subst h; simp at h0
  set E := exprs.length - 1
  set V := vars.length - 1
  set Grd := tySumList tys
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  have hγ₀ : (tys[0]'h0).isInhabited = true := hinh _ (List.getElem_mem h0)
  have hγ₁ : (tys[i₁]'hi₁).isInhabited = true := hinh _ (List.getElem_mem hi₁)
  obtain ⟨hR, hK, hC, hA, hS⟩ := isInhabited_tyState (E := E) (V := V) hG
  have hE_ent : (tyAlistEntry V Grd).isInhabited = true := by
    simp [tyAlistEntry_eq, NormTy.isInhabited, hG]
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tys[i₁]'hi₁))).isInhabited = true := by
    simp [hγ₁, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom (.app (.lam (γ₁ := .normMu polyNat) isInhabited_tyNat ?_)
    (.app (hasTypeRS1_ePoly _ _) (.proj (b := true) (.var (by simp) hDom))))
  let Γ₁ : Ctx RTy := (Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tys[i₁]'hi₁)))).extend 1
    (.normMu polyNat)
  change HasTypeRS1 Γ₁ _ _
  have hfold : HasTypeRS1 Γ₁
      (.fold polyNat (tyState E V Grd)
        (.lam 2 (.case (.var 2)
          3 (.pair (.inj true (tyFin E) Grd (eValFinS E 0))
            (.pair (eConsS (tyAlistEntry V Grd)
              (.pair (eValFinS V 0) (eInjSumListS tys i₁ (.proj false (.var 0))))
              (eNilS (tyAlistEntry V Grd))) (eNilS (tyRecord E Grd))))
          4 (.app (eCekStep exprs vars tys) (.pair (.var 1) (.var 4)))))
        (.var 1))
      (.ground (.prod (safeTy (tyCtrl E Grd))
        (.prod (safeTy (tyAlist V Grd)) (safeTy (tyKont E Grd))))) := by
    have hst_eq : RTy.prod (safeTy (tyCtrl E Grd))
        (.prod (safeTy (tyAlist V Grd)) (safeTy (tyKont E Grd))) =
        (RTy.ofNorm (tyState E V Grd)).toSafe := rfl
    rw [hst_eq]
    conv => arg 2; arg 2; rw [← RTy.toNorm_ofNorm (tyState E V Grd)]
    refine HasTypeRSExt.fold (I := primNone) (P := polyNat) (γ := RTy.ofNorm (tyState E V Grd))
      isInhabited_tyNat ?_ (.var (by simp [Γ₁]) isInhabited_tyNat)
    have hSD : (polyNat.applyRTy (safeTy (tyState E V Grd))).isInhabited = true := by
      simp [polyNat_applyRTy, hS]
    refine .lam hSD (.case (Or.inr (by simp))
      (.var (γ := .sum .normUnit (safeTy (tyState E V Grd)))
        (by simp [polyNat_applyRTy]) hSD) ?_ ?_)
    · exact .pair (hasTypeRS1_injS (b := true) (isInhabited_tyFin E) hG
        (hasTypeRS1_eValFinS E 0 _))
        (.pair (hasTypeRS1_eConsS hE_ent (.pair (hasTypeRS1_eValFinS V 0 _)
          (hasTypeRS1_eInjSumListS tys i₁ hi₁ hinh (.proj (b := false)
            (.var (by simp [Γ₁]) hDom))))
          (hasTypeRS1_eNilS hE_ent _)) (hasTypeRS1_eNilS hR _))
    · exact .app (hasTypeRS1_eCekStep exprs vars tys hne hinh _)
        (.pair (.var (by simp [Γ₁]) isInhabited_tyNat)
          (.var (by simp [E, V, Grd]) (by simp [E, V, Grd, hS])))
  have hctrl : HasTypeRS1 Γ₁ (.proj true _) (.ground (.sum (safeTy (tyFin E)) (safeTy Grd))) :=
    .proj (b := true) hfold
  refine .case (Or.inr (by simp)) hctrl (hasTypeRS1_eDefaultS hγ₀ _) ?_
  exact .app (hasTypeRS1_eExtractSumListS tys 0 h0 hinh _)
    (.var (by simp [Grd]) (by simp [Grd, hG]))

/-- Exact `EvalVal` semantics of `eCekMod`: if CEK starting from `(e₀, [(x₁, v₁)], [])` terminates
at `(v₀, [(x₁, v₁)], [])` in `n ≤ 3 · q₀(m)` steps while staying in `InTable`, then `eCekMod` on
`(m, v₁)` evaluates to `v₀`. -/
theorem evalVal_eCekMod {exprs : List Expr} {vars : List ℕ} {U : Finset NormTy}
    {tys : List NormTy} {q₀ : Polynomial ℕ} {i₁ : ℕ}
    (hi₁ : i₁ < tys.length) (h0 : 0 < tys.length)
    (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (hsub : ∀ t ∈ U, t ∈ tys)
    (hsub_fin : ∀ t ∈ U, ∀ s ∈ tyFinset t, s ∈ tys)
    (hvars : ∀ e ∈ exprs, ∀ x ∈ exprVars e, x ∈ vars)
    {e₀ : Expr} {x₁ : ℕ} (he₀_head : exprs.head? = some e₀) (hx₁_head : vars.head? = some x₁)
    {m n : ℕ} {v₁ v₀ : ValTree} {e : Expr} {ρ : ValEnv}
    (hv₁ : v₁.HasType (tys[i₁]'hi₁))
    (hv₁_idx : idxOfTy tys (tys[i₁]'hi₁) = i₁)
    (hv₀ : v₀.HasType (tys[0]'h0))
    (hn : n ≤ 3 * q₀.eval m)
    (hrun : cekRun n ⟨.expr e₀, [(x₁, v₁)], []⟩ = ⟨.val v₀, [(x₁, v₁)], []⟩)
    (hinv : ∀ t ≤ n, (cekRun t ⟨.expr e₀, [(x₁, v₁)], []⟩).InTable exprs vars U)
    (he : EvalVal e ρ (.pair tyNat (tys[i₁]'hi₁) (ValTree.ofNat m) v₁)) :
    EvalVal (.app (eCekMod exprs vars tys q₀ i₁ h0) e) ρ v₀ := by
  have hne : tys ≠ [] := by intro h; subst h; simp at h0
  set E := exprs.length - 1
  set V := vars.length - 1
  set Grd := tySumList tys
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  have hidx_e₀ : idxOfExpr exprs e₀ = 0 := by
    cases exprs with | nil => simp at he₀_head | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at he₀_head; subst he₀_head
      simp [idxOfExpr_eq, List.idxOf?_cons]
  have hidx_x₁ : idxOfVar vars x₁ = 0 := by
    cases vars with | nil => simp at hx₁_head | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hx₁_head; subst hx₁_head
      simp [idxOfVar_eq, List.idxOf?_cons]
  have hidx_γ₀ : idxOfTy tys (tys[0]'h0) = 0 := by
    cases tys with | nil => simp at h0 | cons a rest =>
      simp [idxOfTy_eq, List.idxOf?_cons]
  let b0 : ℕ := (Polynomial.C 3 * q₀ + Polynomial.C 1).eval m
  have hb0_val : b0 = 3 * q₀.eval m + 1 := by
    simp [b0, Polynomial.eval_add, Polynomial.eval_mul]
  let s0 : CekState := ⟨.expr e₀, [(x₁, v₁)], []⟩
  let ρ₁ := (ρ.extend 0 (.pair tyNat (tys[i₁]'hi₁) (ValTree.ofNat m) v₁)).extend 1
    (ValTree.ofNat b0)
  have hfold_inv : ∀ t ≤ b0,
      EvalValFold polyNat (tyState E V Grd) 2
        (.case (.var 2)
          3 (.pair (.inj true (tyFin E) Grd (eValFinS E 0))
            (.pair (eConsS (tyAlistEntry V Grd)
              (.pair (eValFinS V 0) (eInjSumListS tys i₁ (.proj false (.var 0))))
              (eNilS (tyAlistEntry V Grd))) (eNilS (tyRecord E Grd))))
          4 (.app (eCekStep exprs vars tys) (.pair (.var 1) (.var 4))))
        ρ₁ (ValTree.ofNat t) (encState exprs vars tys (cekRun t s0)) := by
    intro t ht
    induction t with
    | zero =>
      refine .constr (.sum (b := true) .const) ?_
      refine .case (b := true) (EvalVal.var (v := .inj true
        ((PolyF.const .unit).applyNorm (tyState E V Grd))
        (PolyF.id.applyNorm (tyState E V Grd)) .unit) (by simp)) ?_
      let ρ₂ := (ρ₁.extend 2 (.inj true
        ((PolyF.const .unit).applyNorm (tyState E V Grd))
        (PolyF.id.applyNorm (tyState E V Grd)) .unit)).extend 3 .unit
      change EvalVal _ ρ₂ _
      have h0in := hinv 0 (Nat.zero_le _)
      simp only [cekRun_zero] at h0in
      have hv₁_enc : encVal tys v₁ = valSumList tys i₁ v₁ := by
        simp [encVal_eq, ValTree.tyOf_eq_of_hasType hv₁, hv₁_idx]
      have hv₁_ty : (encVal tys v₁).HasType Grd :=
        hasType_encVal hsub (h0in.2.1 _ List.mem_cons_self).2
      have hinit_env : EvalVal (eConsS (tyAlistEntry V Grd)
            (.pair (eValFinS V 0) (eInjSumListS tys i₁ (.proj false (.var 0))))
            (eNilS (tyAlistEntry V Grd))) ρ₂ (encEnv vars tys [(x₁, v₁)]) := by
        have hinj := evalVal_eInjSumListS tys i₁ hi₁
          (.proj (b := false) (EvalVal.var (x := 0) (ρ := ρ₂)
            (v := .pair tyNat (tys[i₁]'hi₁) (ValTree.ofNat m) v₁) (by simp [ρ₂, ρ₁])))
        simp only [Bool.false_eq_true, ↓reduceIte] at hinj
        rw [← hv₁_enc] at hinj
        have hp := EvalVal.pair (evalVal_eValFinS V 0 ρ₂) hinj
        rw [ValTree.tyOf_eq_of_hasType (hasType_valFin V 0),
          ValTree.tyOf_eq_of_hasType hv₁_ty] at hp
        simpa [encEnv_eq, encAlist_eq, encEnvPairs_eq, hidx_x₁] using
          evalVal_eConsS (α := tyAlistEntry V Grd) (.pair (hasType_valFin V 0) hv₁_ty)
            (by simp) hp (evalVal_eNilS (tyAlistEntry V Grd) ρ₂)
      have hinit_ctrl : EvalVal (.inj true (tyFin E) Grd (eValFinS E 0)) ρ₂
          (encCtrl exprs tys (.expr e₀)) := by
        simpa [encCtrl_expr, encCtrl_val, hidx_e₀] using EvalVal.inj (evalVal_eValFinS E 0 ρ₂)
      have hinit_kont : EvalVal (eNilS (tyRecord E Grd)) ρ₂ (encKont exprs tys []) :=
        evalVal_eNilS (tyRecord E Grd) ρ₂
      have hp1 := EvalVal.pair hinit_env hinit_kont
      rw [ValTree.tyOf_eq_of_hasType (hasType_encEnv hsub h0in.2.1),
        ValTree.tyOf_eq_of_hasType (hasType_encKont hsub h0in.2.2)] at hp1
      have hp2 := EvalVal.pair hinit_ctrl hp1
      have hct : (encCtrl exprs tys (.expr e₀)).HasType (tyCtrl E Grd) :=
        .inj_left (hasType_valFin E _)
      rw [ValTree.tyOf_eq_of_hasType hct] at hp2
      simp only [ValTree.tyOf_pair] at hp2
      simpa [cekRun_zero, s0, encState_eq] using hp2
    | succ t iht =>
      have hfold_t := iht (by omega)
      refine .constr (.sum (b := false) (.id hfold_t)) ?_
      refine .case (b := false) (EvalVal.var (v := .inj false
        ((PolyF.const .unit).applyNorm (tyState E V Grd))
        (PolyF.id.applyNorm (tyState E V Grd))
        (encState exprs vars tys (cekRun t s0))) (by simp)) ?_
      let ρ₂ := (ρ₁.extend 2 (.inj false
        ((PolyF.const .unit).applyNorm (tyState E V Grd))
        (PolyF.id.applyNorm (tyState E V Grd))
        (encState exprs vars tys (cekRun t s0)))).extend 4
        (encState exprs vars tys (cekRun t s0))
      change EvalVal _ ρ₂ _
      have hst_ty : (encState exprs vars tys (cekRun t s0)).tyOf = tyState E V Grd := rfl
      have harg_step : EvalVal (.pair (.var 1) (.var 4)) ρ₂
          (.pair tyNat (tyState E V Grd) (ValTree.ofNat b0)
            (encState exprs vars tys (cekRun t s0))) := by
        have hp := EvalVal.pair (EvalVal.var (x := 1) (ρ := ρ₂) (v := ValTree.ofNat b0)
            (by simp [ρ₂, ρ₁]))
          (EvalVal.var (x := 4) (ρ := ρ₂) (v := encState exprs vars tys (cekRun t s0))
            (by simp [ρ₂]))
        rw [ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat b0), hst_ty] at hp
        exact hp
      rcases cekRun_step_or_final hrun t with ⟨htn, hstep⟩ | hfin
      · have hlen : (cekRun t s0).env.length ≤ b0 := by
          have h1 : (cekRun t s0).env.length ≤ 1 + t := by
            simpa [s0, List.length_singleton] using cekRun_env_length_le t s0
          rw [hb0_val]
          omega
        exact evalVal_eCekStep_some hne hinh hsub hsub_fin hvars
          (hinv t (by omega)) (hinv (t + 1) (by omega)) hlen hstep harg_step
      · have hnext : cekRun (t + 1) s0 = ⟨.val v₀, [(x₁, v₁)], []⟩ := by
          rw [cekRun_add, hfin]; rfl
        rw [hnext]
        rw [hfin] at harg_step
        exact evalVal_eCekStep_final exprs vars tys harg_step
  have hfin_b0 : cekRun b0 s0 = ⟨.val v₀, [(x₁, v₁)], []⟩ := by
    have hsplit : b0 = n + (b0 - n) := by omega
    rw [hsplit, cekRun_add, hrun, cekRun_final]
  refine .app he ?_
  have hb0_ev : EvalVal (.app (ePoly (Polynomial.C 3 * q₀ + Polynomial.C 1)) (.proj true (.var 0)))
      (ρ.extend 0 (.pair tyNat (tys[i₁]'hi₁) (ValTree.ofNat m) v₁)) (ValTree.ofNat b0) :=
    evalVal_ePoly _ (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyNat (tys[i₁]'hi₁) (ValTree.ofNat m) v₁) (by simp)))
  refine .app hb0_ev ?_
  have hfold_b0 := hfold_inv b0 (le_refl _)
  rw [hfin_b0] at hfold_b0
  have hctrl_ev : EvalVal (.proj true _) ρ₁ (.inj false (tyFin E) Grd (encVal tys v₀)) :=
    .proj (b := true) (.fold (EvalVal.var (x := 1) (v := ValTree.ofNat b0) (by simp [ρ₁])) hfold_b0)
  refine .case (b := false) hctrl_ev ?_
  have hv₀_enc : encVal tys v₀ = valSumList tys 0 v₀ := by
    simp [encVal_eq, ValTree.tyOf_eq_of_hasType hv₀, hidx_γ₀]
  exact evalVal_eExtractSumListS tys 0 h0 hinh
    (EvalVal.var (v := valSumList tys 0 v₀) (by simp [← hv₀_enc]))

/-- Pure `EvalVal` version of **Lemma `l:hs:mod`** (`ms.tex:2724-2733`), valid for *any* inhabited
normal ground type `γ₁` (not only hereditarily sequential ones): if `f : γ₁ → γ₀` is a closed
TD-poly-cost `S₁⁻`-function, then there is a closed `RS₁⁻`-function
`f* : tyNat × safe(γ₁) → safe(γ₀)` that agrees with `f` on every `(m, v₁)` with
`v₁.compressedSize ≤ m`. -/
theorem lemma_hs_mod_evalVal {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) (htd : IsPolyCostTD f γ₁) :
    ∃ fStar : Expr,
      HasTypeRS1 [] fStar (.arrow (.prod (.normMu polyNat) (safeTy γ₁)) (safeTy γ₀)) ∧
      ∀ (m : ℕ) (v₁ v₀ : ValTree) (e : Expr) (ρ : ValEnv),
        v₁.HasType γ₁ → v₁.compressedSize ≤ m →
        EvalVal (.app f (.var 0)) [(0, v₁)] v₀ →
        EvalVal e ρ (.pair tyNat γ₁ (ValTree.ofNat m) v₁) →
        EvalVal (.app fStar e) ρ v₀ := by
  obtain ⟨x₁, e₀, rfl, he₀⟩ := hf.arrow_eq_lam
  have hγ₁ : γ₁.isInhabited = true := hf.inhabited.1
  have hγ₀ : γ₀.isInhabited = true := hf.inhabited.2
  obtain ⟨q₀, hq₀⟩ := htd
  obtain ⟨U, hU_inh, he₀_in⟩ := he₀.exists_type_universe
  let exprs : List Expr := exprClosure e₀
  let vars : List ℕ := varClosure x₁ exprs
  let Uext : Finset NormTy := insert γ₀ (insert γ₁ U)
  have hUext_inh : ∀ u ∈ Uext, u.isInhabited = true := by
    intro u hu
    simp only [Uext, Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact hγ₀
    · exact hγ₁
    · exact hU_inh u hu
  let Uclosed : Finset NormTy := Uext.biUnion tyFinset
  let tys : List NormTy := γ₀ :: γ₁ :: Uclosed.toList
  have hinh : ∀ t ∈ tys, t.isInhabited = true := by
    intro t ht
    simp only [tys, List.mem_cons, Finset.mem_toList, Uclosed, Finset.mem_biUnion] at ht
    rcases ht with rfl | rfl | ⟨u, hu, htu⟩
    · exact hγ₀
    · exact hγ₁
    · exact isInhabited_of_mem_subTypes.1 u (hUext_inh u hu) t htu
  have hsub_fin_ext : ∀ t ∈ insert γ₁ U, ∀ s ∈ tyFinset t, s ∈ tys := by
    intro t ht s hs
    simp only [tys, List.mem_cons, Finset.mem_toList, Uclosed, Finset.mem_biUnion]
    exact Or.inr (Or.inr ⟨t, Finset.mem_insert_of_mem ht, hs⟩)
  have hsub_ext : ∀ t ∈ insert γ₁ U, t ∈ tys :=
    fun t ht ↦ hsub_fin_ext t ht t (mem_tyFinset_self t)
  have h0_lt : 0 < tys.length := by simp [tys]
  have hγ₁_mem : γ₁ ∈ tys := by simp [tys]
  obtain ⟨hi₁, heq_i₁⟩ := idxOfTy_spec hγ₁_mem
  have hidx_i₁ : idxOfTy tys (tys[idxOfTy tys γ₁]'hi₁) = idxOfTy tys γ₁ := by rw [heq_i₁]
  refine ⟨eCekMod exprs vars tys q₀ (idxOfTy tys γ₁) h0_lt, ?_, ?_⟩
  · have ht := hasTypeRS1_eCekMod exprs vars tys q₀ (idxOfTy tys γ₁) hi₁ h0_lt hinh []
    simpa [tys, heq_i₁] using ht
  · intro m v₁ v₀ e ρ hv₁ hcm hev_f he_arg
    let vtg₀ := Vtg.ofValTree v₁ γ₁ hv₁
    let vtg₁ := Vtg.compress vtg₀
    obtain ⟨hvtg_bis, _, hvtg_sz⟩ := vtg_compress_spec vtg₀
    have hvtg₀_unf : vtg₀.unfold = v₁ := (Heap.allocTree_spec Heap.empty v₁).1
    have hvtg_val : vtg₁.heap.unfold vtg₁.root = v₁ := by
      change vtg₁.unfold = v₁
      rw [← hvtg_bis.2, hvtg₀_unf]
    have hvtg_ty : vtg₁.heap.HasType vtg₁.root γ₁ := vtg₁.well_typed
    have hvtg_size : vtg₁.heap.size vtg₁.root = v₁.compressedSize := by
      change vtg₁.size = v₁.compressedSize
      rw [hvtg_sz]; rw [Vtg.cs_eq_compressedSize]; rw [hvtg₀_unf]
    have hwt : Env.WellTyped vtg₁.heap (Ctx.extend [] x₁ γ₁) [(x₁, vtg₁.root)] := by
      intro y τ hlu
      by_cases hyx : y = x₁
      · subst hyx; simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu
        subst hlu; exact ⟨vtg₁.root, by simp, hvtg_ty⟩
      · simp [Ctx.lookup_extend_ne _ hyx] at hlu
    obtain ⟨r₀, H', c, he_td, hr₀_ty⟩ := EvalTD.totality_and_hasType_S1 he₀ hwt
    have he_td_ext : EvalTD e₀ (Env.extend [(x₁, vtg₁.root)] x₁ vtg₁.root)
        vtg₁.heap r₀ H' c := by
      have hcongr : ∀ {e' : Expr} {θ₁ θ₂ : Env} {H₁ H₂ : Heap} {r₁ c₁ : ℕ},
          EvalTD e' θ₁ H₁ r₁ H₂ c₁ → (∀ y ∈ e'.fv, θ₁.lookup y = θ₂.lookup y) →
          EvalTD e' θ₂ H₁ r₁ H₂ c₁ := by
        intro e' θ₁ θ₂ H₁ H₂ r₁ c₁ hd
        induction hd generalizing θ₂ with
        | var hlu hlt =>
          intro hq; rw [hq _ (by simp)] at hlu; exact .var hlu hlt
        | @app x _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
          intro hq
          refine .app (ih₁ fun y hy ↦ hq y (by simp [hy])) (ih₂ fun y hy ↦ ?_)
          by_cases hyx : y = x
          · subst hyx; simp
          · simp only [Env.lookup_extend_ne _ hyx]; exact hq y (by simp [hyx, hy])
        | unit => intro _; exact .unit
        | pair _ _ h₁ h₂ ih₁ ih₂ =>
          intro hq; exact .pair (ih₁ fun y hy ↦ hq y (by simp [hy]))
            (ih₂ fun y hy ↦ hq y (by simp [hy])) h₁ h₂
        | proj _ hnd ih =>
          intro hq; exact .proj (ih fun y hy ↦ hq y (by simpa using hy)) hnd
        | inj _ h₁ ih =>
          intro hq; exact .inj (ih fun y hy ↦ hq y (by simpa using hy)) h₁
        | @case _ x₁' _ x₂' _ _ _ _ _ _ b _ _ _ _ _ _ _ hnd _ ih₀ ih₁ =>
          intro hq
          refine .case (ih₀ fun y hy ↦ hq y (by simp [hy])) hnd (ih₁ fun y hy ↦ ?_)
          by_cases hyx : y = if b then x₁' else x₂'
          · subst hyx; simp
          · simp only [Env.lookup_extend_ne _ hyx]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy hyx
              exact hq y (by simp [hyx, hy])
            · simp only [↓reduceIte] at hy hyx
              exact hq y (by simp [hyx, hy])
        | constr _ h₁ ih =>
          intro hq; exact .constr (ih fun y hy ↦ hq y (by simpa using hy)) h₁
        | destr _ hnd ih =>
          intro hq; exact .destr (ih fun y hy ↦ hq y (by simpa using hy)) hnd
        | fold _ ih =>
          intro hq
          refine .fold (ih fun y hy ↦ hq y ?_)
          simp only [Expr.fv_lam, Expr.fv_app,
            Expr.fv_destr, Expr.fv_fold,
            Finset.mem_union] at hy ⊢
          rcases hy with hy | (hy | hy)
          · exact Or.inl hy
          · exact Or.inl (fv_liftPTyped_subset _ _ _ _ _ hy)
          · exact Or.inr hy
        | constrS _ h₁ ih =>
          intro hq; exact .constrS (ih fun y hy ↦ hq y (by simpa using hy)) h₁
        | destrS _ hnd ih =>
          intro hq; exact .destrS (ih fun y hy ↦ hq y (by simpa using hy)) hnd
        | toSafe _ ih =>
          intro hq; exact .toSafe (ih fun y hy ↦ hq y (by simpa using hy))
        | toNorm _ ih =>
          intro hq; exact .toNorm (ih fun y hy ↦ hq y (by simpa using hy))
        | prim _ ih =>
          intro hq; exact .prim (ih fun y hy ↦ hq y (by simpa using hy))
      exact hcongr he_td fun y _ ↦ by
        by_cases hyx : y = x₁
        · subst hyx; simp [Env.extend_eq_cons]
        · simp [Env.extend_eq_cons, hyx]
    have he_app : EvalTD (.app (.lam x₁ e₀) (.var x₁))
        [(x₁, vtg₁.root)] vtg₁.heap r₀ H' (1 + 1 + c) :=
      .app (.var (by simp) hvtg_ty.lt_len) he_td_ext
    have hc_le : 1 + 1 + c ≤ q₀.eval (vtg₁.heap.size vtg₁.root) :=
      hq₀ vtg₁.heap x₁ vtg₁.root hvtg_ty r₀ H' (1 + 1 + c) he_app
    have hq_mono : q₀.eval (vtg₁.heap.size vtg₁.root) ≤ q₀.eval m :=
      Polynomial.eval_mono_nat q₀ (by omega)
    obtain ⟨r_dp, H_dp, c_dp, he_dp, _⟩ := EvalDP.totality_and_hasType_S1 he₀ hwt
    have hbis_td_dp := (EvalTD.bisim_and_cost_evalDP he₀ hwt he_td he_dp).1
    have hev_dp : EvalVal e₀ [(x₁, v₁)] (H'.unfold r₀) := by
      have h1 := EvalDP.toEvalVal_S1 he₀ hwt he_dp
      rw [← hbis_td_dp] at h1
      simpa [hvtg_val] using h1
    have hv₀_eq : H'.unfold r₀ = v₀ := by
      cases hev_f with
      | app hvar hb =>
        cases hvar with
        | var hlu =>
          simp only [ValEnv.lookup_cons, ↓reduceIte,
            Option.some.injEq] at hlu; subst hlu
          have hb' : EvalVal e₀ [(x₁, v₁)] v₀ := hb.env_congr fun y hy ↦ by
            obtain ⟨σ, hσ⟩ := hasTypeS1_fv_mem he₀ y hy
            by_cases hyx : y = x₁
            · subst hyx; simp [ValEnv.extend_eq_cons]
            · simp [Ctx.lookup_extend_ne _ hyx] at hσ
          exact EvalVal.det hev_dp hb'
    have hcl : ExprTableClosed exprs := exprClosure_closed he₀.isS1
    have hvars_ok : ∀ ex ∈ exprs, ∀ x ∈ exprVars ex, x ∈ vars := fun ex hex x hx ↦
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ex, hex, hx⟩)
    obtain ⟨n, hn, hrun, _, _, hinv⟩ := evalTD_to_cekRun (kont := []) hcl hvars_ok he_td
      (he₀_in.mono (Finset.subset_insert γ₁ U)) hwt
      (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact hvtg_ty.lt_len)
      (mem_exprClosure_self e₀)
      (fun p hp ↦ by
        simp only [Env.unfold_nil, Env.unfold_cons,
          List.mem_singleton] at hp
        subst hp
        exact ⟨List.mem_cons_self, ValTree.hasType_tyOf (by rw [hvtg_val]; exact hv₁),
          by rw [hvtg_val, ValTree.tyOf_eq_of_hasType hv₁]; exact Finset.mem_insert_self _ _⟩)
      (fun _ h ↦ nomatch h)
    simp only [Env.unfold_nil, Env.unfold_cons,
      hvtg_val, hv₀_eq] at hrun hinv
    have hv₁' : v₁.HasType (tys[idxOfTy tys γ₁]'hi₁) := by rw [heq_i₁]; exact hv₁
    have hv₀' : v₀.HasType (tys[0]'h0_lt) := by
      rw [← hv₀_eq]; exact Heap.hasType_unfold hr₀_ty
    have he_arg' : EvalVal e ρ (.pair tyNat (tys[idxOfTy tys γ₁]'hi₁) (ValTree.ofNat m) v₁) := by
      rw [heq_i₁]; exact he_arg
    have hhead_e : exprs.head? = some e₀ := by
      cases e₀ with
      | fold P γ fn a => cases fn <;> rfl
      | _ => rfl
    have hhead_v : vars.head? = some x₁ := rfl
    exact evalVal_eCekMod hi₁ h0_lt hinh hsub_ext hsub_fin_ext hvars_ok hhead_e hhead_v
      hv₁' hidx_i₁ hv₀' (by omega) hrun hinv he_arg'

/-- **Lemma `l:hs:mod`** (`ms.tex:2724-2733`): for every TD-poly-cost `S₁⁻`-function `f : γ₁ → γ₀`
with normal hereditarily sequential `γ₁`, there is a closed `RS₁⁻`-function
`f* : tyNat × safe(γ₁) → safe(γ₀)` such that for all heaps `H`, roots `r₁` of type `γ₁`, and
`m ≥ H.size r₁`, `toNorm (f* (m̄, toSafe x₁))` evaluates to the exact same value as `f x₁`. -/
theorem lemma_hs_mod {f : Expr} {γ₁ γ₀ : NormTy}
    (_ : γ₁.isHSeq = true)
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) (htd : IsPolyCostTD f γ₁) :
    ∃ fStar : Expr,
      HasTypeRS1 [] fStar (.arrow (.prod (.normMu polyNat) (safeTy γ₁)) (safeTy γ₀)) ∧
      ∀ (H : Heap) (x₁ r₁ m : ℕ), H.HasType r₁ γ₁ → H.size r₁ ≤ m →
        ∀ {r₀ H' c}, EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c →
          ∃ r₀' H'' c',
            EvalDP (.toNorm (.app fStar (.pair (eNumeral m) (.toSafe (.var x₁)))))
              [(x₁, r₁)] H r₀' H'' c' ∧
            H''.HasType r₀' γ₀ ∧ H''.unfold r₀' = H'.unfold r₀ := by
  obtain ⟨fStar, hfStar, hevStar⟩ := lemma_hs_mod_evalVal hf htd
  have hγ₁ : γ₁.isInhabited = true := hf.inhabited.1
  refine ⟨fStar, hfStar, fun H x₁ r₁ m hr₁ hm {r₀ H' c} hdp ↦ ?_⟩
  let Γ : Ctx RTy := Ctx.extend [] x₁ (RTy.ofNorm γ₁)
  have hwtR : Env.WellTypedR H Γ [(x₁, r₁)] := by
    intro y τ hlu
    rw [Ctx.lookup_toNorm] at hlu
    by_cases hyx : y = x₁
    · subst hyx
      simp only [Γ, Ctx.lookup_extend_self, Option.map_some, Option.some.injEq,
        RTy.toNorm_ofNorm] at hlu
      subst hlu; exact ⟨r₁, by simp, hr₁⟩
    · simp [Γ, Ctx.lookup_extend_ne _ hyx] at hlu
  have hfv_fStar : fStar.fv = ∅ := fv_empty_of_hasTypeRS1_nil hfStar
  have hfv_num : (eNumeral m).fv = ∅ := fv_empty_of_hasTypeRS1_nil (hasTypeRS1_eNumeral [] m)
  have hcall_ty : HasTypeRS1 Γ (.toNorm (.app fStar (.pair (eNumeral m) (.toSafe (.var x₁)))))
      (.ground (RTy.ofNorm γ₀)) := by
    have hinner : HasTypeRS1 Γ (.app fStar (.pair (eNumeral m) (.toSafe (.var x₁))))
        (.ground (safeTy γ₀)) :=
      .app (hfStar.ctx_congr fun x hx ↦ by rw [hfv_fStar] at hx; simp at hx)
        (.pair (hasTypeRS1_eNumeral Γ m)
          (.toSafe (.var (by simp [Γ]) (by simp [hγ₁]))))
    have htn := HasTypeRSExt.toNorm (I := primNone) (fun x hx ↦ by
      simp only [Expr.fv_var, Expr.fv_app, Expr.fv_pair,
        Expr.fv_toSafe, hfv_fStar, hfv_num,
        Finset.empty_union, Finset.mem_singleton] at hx
      subst hx
      exact ⟨RTy.ofNorm γ₁, by simp [Γ], RTy.isNormal_ofNorm γ₁⟩) hinner
    simpa using htn
  obtain ⟨r₀', H'', c', hdp', hr₀'_ty⟩ := EvalDP.totality_and_hasType_RS hcall_ty hwtR
  have hev_dp' := EvalDP.toEvalVal_RS hcall_ty hwtR hdp'
  have hwtS : Env.WellTyped H (Ctx.extend [] x₁ γ₁) [(x₁, r₁)] := by
    intro y τ hlu
    by_cases hyx : y = x₁
    · subst hyx; simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu
      subst hlu; exact ⟨r₁, by simp, hr₁⟩
    · simp [Ctx.lookup_extend_ne _ hyx] at hlu
  have hfv_f : f.fv = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    obtain ⟨σ, hσ⟩ := hasTypeS1_fv_mem hf x hx; simp at hσ
  have happ_ty : HasTypeS1 (Ctx.extend [] x₁ γ₁) (.app f (.var x₁)) (.ground γ₀) :=
    .app (hf.ctx_congr fun x hx ↦ by rw [hfv_f] at hx; simp at hx) (.var (by simp) hγ₁)
  have hev_dp := EvalDP.toEvalVal_S1 happ_ty hwtS hdp
  have hev_f0 : EvalVal (.app f (.var 0)) [(0, H.unfold r₁)] (H'.unfold r₀) := by
    obtain ⟨z', body', rfl, he'⟩ := hf.arrow_eq_lam
    cases hev_dp with
    | app harg hb =>
      cases harg with
      | var hlu =>
        simp only [Env.unfold_nil, Env.unfold_cons,
          ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        refine .app (EvalVal.var (x := 0) (v := H.unfold r₁) (by simp))
          (hb.env_congr fun y hy ↦ ?_)
        obtain ⟨σ, hσ⟩ := hasTypeS1_fv_mem he' y hy
        by_cases hyz : y = z'
        · subst hyz; simp [ValEnv.extend_eq_cons]
        · simp [Ctx.lookup_extend_ne _ hyz] at hσ
  have hcm : (H.unfold r₁).compressedSize ≤ m :=
    le_trans (Heap.unfold_compressedSize_le_size hr₁.lt_len) hm
  have hpair_ev : EvalVal (.pair (eNumeral m) (.toSafe (.var x₁))) (Env.unfold H [(x₁, r₁)])
      (.pair tyNat γ₁ (ValTree.ofNat m) (H.unfold r₁)) := by
    have hp := EvalVal.pair (evalVal_eNumeral (Env.unfold H [(x₁, r₁)]) m)
      (.toSafe (EvalVal.var (x := x₁) (v := H.unfold r₁) (by simp)))
    rw [ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat m),
      ValTree.tyOf_eq_of_hasType (Heap.hasType_unfold hr₁)] at hp
    exact hp
  have hev_spec : EvalVal (.toNorm (.app fStar (.pair (eNumeral m) (.toSafe (.var x₁)))))
      (Env.unfold H [(x₁, r₁)]) (H'.unfold r₀) :=
    .toNorm (hevStar m (H.unfold r₁) (H'.unfold r₀) _ _
      (Heap.hasType_unfold hr₁) hcm hev_f0 hpair_ev)
  exact ⟨r₀', H'', c', hdp', by simpa [RTy.toNorm_ofNorm] using hr₀'_ty,
    EvalVal.det hev_dp' hev_spec⟩

/-- **Theorem `t:hs`** (`ms.tex:1825-1832`): every TD-poly-cost `S₁⁻`-function `f : γ₁ → γ₀` over
a normal, hereditarily sequential ground type `γ₁` is `RS₁⁻`-computable. -/
theorem theorem_hs {f : Expr} {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hh : γ₁.isHSeq = true) (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hcomp : ComputesFun f γ₁ γ₀ F) (htd : IsPolyCostTD f γ₁) :
    RS1Computable γ₁ γ₀ F := by
  have hγ₁ : γ₁.isInhabited = true := hf.inhabited.1
  obtain ⟨fStar, hfStar, hevStar⟩ := lemma_hs_mod_evalVal hf htd
  let f' : Expr := .lam 0 (.toNorm (.app fStar
    (.pair (.app (treeSizeExpr γ₁) (.var 0)) (.toSafe (.var 0)))))
  have hfv_fStar : fStar.fv = ∅ := fv_empty_of_hasTypeRS1_nil hfStar
  have hfv_ts : (treeSizeExpr γ₁).fv = ∅ :=
    fv_empty_of_hasTypeRS1_nil (hasTypeRS1_treeSizeExpr γ₁ [] hh hγ₁)
  have hf'_ty : HasTypeRS1 [] f' (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)) := by
    refine .lam (by simp [hγ₁]) ?_
    have hinner : HasTypeRS1 (Ctx.extend [] 0 (RTy.ofNorm γ₁))
        (.app fStar (.pair (.app (treeSizeExpr γ₁) (.var 0)) (.toSafe (.var 0))))
        (.ground (safeTy γ₀)) :=
      .app (hfStar.ctx_congr fun x hx ↦ by rw [hfv_fStar] at hx; simp at hx)
        (.pair (.app (hasTypeRS1_treeSizeExpr γ₁ _ hh hγ₁)
            (.var (by simp) (by simp [hγ₁])))
          (.toSafe (.var (by simp) (by simp [hγ₁]))))
    have htn := HasTypeRSExt.toNorm (I := primNone) (fun x hx ↦ by
      simp only [Expr.fv_var, Expr.fv_app, Expr.fv_pair,
        Expr.fv_toSafe, hfv_fStar, hfv_ts,
        Finset.empty_union, Finset.union_idempotent, Finset.mem_singleton] at hx
      subst hx
      exact ⟨RTy.ofNorm γ₁, by simp, RTy.isNormal_ofNorm γ₁⟩) hinner
    simpa using htn
  refine ⟨f', hf'_ty, computesFun_of_evalVal_RS hf'_ty fun t ht ↦ ?_⟩
  let vtg := Vtg.ofValTree t γ₁ ht
  have hvtg_unf : vtg.heap.unfold vtg.root = t := (Heap.allocTree_spec Heap.empty t).1
  have hvtg_ty : vtg.heap.HasType vtg.root γ₁ := vtg.well_typed
  obtain ⟨r₀, H', c, hdp, _, hunf⟩ := hcomp vtg.heap 0 vtg.root hvtg_ty
  have hwtS : Env.WellTyped vtg.heap (Ctx.extend [] 0 γ₁) [(0, vtg.root)] := by
    intro y τ hlu
    by_cases hy0 : y = 0
    · subst hy0; simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu
      subst hlu; exact ⟨vtg.root, by simp, hvtg_ty⟩
    · simp [Ctx.lookup_extend_ne _ hy0] at hlu
  have hfv_f : f.fv = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    obtain ⟨σ, hσ⟩ := hasTypeS1_fv_mem hf x hx; simp at hσ
  have happ_ty : HasTypeS1 (Ctx.extend [] 0 γ₁) (.app f (.var 0)) (.ground γ₀) :=
    .app (hf.ctx_congr fun x hx ↦ by rw [hfv_f] at hx; simp at hx) (.var (by simp) hγ₁)
  have hev_f : EvalVal (.app f (.var 0)) [(0, t)] (F t) := by
    have h1 := EvalDP.toEvalVal_S1 happ_ty hwtS hdp
    simpa [hvtg_unf, hunf] using h1
  have hcm : t.compressedSize ≤ t.cSize := by
    have h1 := Heap.unfold_compressedSize_le_size (H := vtg.heap) vtg.well_typed.lt_len
    have h2 := Heap.size_le_unfold_cSize (H := vtg.heap) vtg.root
    rw [hvtg_unf] at h1 h2; omega
  have hpair_ev : EvalVal (.pair (.app (treeSizeExpr γ₁) (.var 0)) (.toSafe (.var 0))) [(0, t)]
      (.pair tyNat γ₁ (ValTree.ofNat t.cSize) t) := by
    have hts := evalVal_treeSizeExpr γ₁ hh ht (e := .var 0) (ρ := [(0, t)])
      (.var (by simp))
    have hp := EvalVal.pair hts (.toSafe (EvalVal.var (x := 0) (v := t) (by simp)))
    rw [ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat t.cSize),
      ValTree.tyOf_eq_of_hasType ht] at hp
    exact hp
  exact .toNorm (hevStar t.cSize t (F t) _ [(0, t)] ht hcm hev_f hpair_ev)

end Papers.arxiv_2205_10348

