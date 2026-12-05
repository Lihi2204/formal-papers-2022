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

public import Papers.arxiv_2205_10348.CekUniverse

/-!
# Safe `RS₁⁻` Data-Structure Gadgets for CEK Simulation

Safe-tier `RS₁⁻` combinators for Section 5.2 (`ms.tex:2159-2255`): finite enumerations `tyFin`,
tagged ground-type unions `tySumList` (`Grd`), safe list ops, and clocked `eLookup` (`fig:lookup`).

## Main definitions
- `safeTy`, `tyFin`, `valFin`, `eValFinS`, `eCaseFinS`, `eEqFinS`, `tySumList`, `valSumList`,
  `eDefaultS`, `eInjSumListS`, `eExtractSumListS`, `eCaseSumListS`, `eGrdPair`, `eGrdProj`,
  `eGrdInj`, `eGrdSplitSum`, `eGrdConstr`, `eGrdDestr`, `eNilS`, `eConsS`, `eTailS`, `eLookup`.

## Main results
- `hasTypeRS1_eEqFinS`, `evalVal_eEqFinS`, `hasTypeRS1_eLookup`, `evalVal_eLookup`, and typing
  plus exact `EvalVal` specifications for every `Grd` constructor and destructor.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Safe-Tier Normal Type Wrapper (`safeTy`) -/

/-- The purely safe ramified version `safe(γ)` of a normal ground type `γ`. -/
abbrev safeTy (γ : NormTy) : RTy := (RTy.ofNorm γ).toSafe

/-- `safeTy γ` is always safe. -/
theorem isSafe_safeTy (γ : NormTy) : (safeTy γ).isSafe = true := by simp [safeTy]

/-- Erasing `safeTy γ` recovers `γ`. -/
theorem toNorm_safeTy (γ : NormTy) : (safeTy γ).toNorm = γ := by simp [safeTy]

/-- Inhabitedness of `safeTy γ` equals inhabitedness of `γ`. -/
theorem isInhabited_safeTy (γ : NormTy) : (safeTy γ).isInhabited = γ.isInhabited := by
  simp [safeTy]

/-- `safeTy` is idempotent under `RTy.toSafe`. -/
theorem toSafe_safeTy (γ : NormTy) : (safeTy γ).toSafe = safeTy γ := by simp [safeTy]

/-- `safeTy` distributes over `.prod`. -/
theorem safeTy_prod (a b : NormTy) : safeTy (.prod a b) = .prod (safeTy a) (safeTy b) := rfl

/-- `safeTy` distributes over `.sum`. -/
theorem safeTy_sum (a b : NormTy) : safeTy (.sum a b) = .sum (safeTy a) (safeTy b) := rfl

/-- `safeTy` on `.mu P`. -/
theorem safeTy_mu (P : PolyF) : safeTy (.mu P) = .safeMu P := rfl

/-- Typing helper for `.inj` into `safeTy (.sum t₁ t₂)`. -/
theorem hasTypeRS1_injS {Γ : Ctx RTy} {b : Bool} {t₁ t₂ : NormTy} {e : Expr}
    (h₁ : t₁.isInhabited = true) (h₂ : t₂.isInhabited = true)
    (he : HasTypeRS1 Γ e (.ground (safeTy (if b then t₁ else t₂)))) :
    HasTypeRS1 Γ (.inj b t₁ t₂ e) (.ground (safeTy (.sum t₁ t₂))) := by
  have h := HasTypeRSExt.inj (I := primNone) (b := b) (γ₁ := safeTy t₁) (γ₂ := safeTy t₂)
    (by simp [h₁]) (by simp [h₂]) (by cases b <;> exact he)
  simp only [toNorm_safeTy] at h
  exact h

/-- `ValTree.ofList α vs` has type `tyList α` when every element has type `α`. -/
theorem hasType_ofList {α : NormTy} : ∀ {vs : List ValTree},
    (∀ u ∈ vs, u.HasType α) → (ValTree.ofList α vs).HasType (tyList α)
  | [], _ => .constr (.inj_left .unit)
  | v :: _, h =>
    .constr (.inj_right (.pair (h v List.mem_cons_self)
      (hasType_ofList fun u hu ↦ h u (List.mem_cons_of_mem _ hu))))

/-- Safe unit expression `toSafe ()`. -/
@[expose] def eUnitS : Expr := .toSafe .unit

/-- Typing of `eUnitS`. -/
theorem hasTypeRS1_eUnitS (Γ : Ctx RTy) : HasTypeRS1 Γ eUnitS (.ground (safeTy .unit)) :=
  .toSafe .unit

/-- Semantics of `eUnitS`. -/
theorem evalVal_eUnitS (ρ : ValEnv) : EvalVal eUnitS ρ .unit := .toSafe .unit

/-- Free variables of `eUnitS`. -/
@[simp] theorem fv_eUnitS : eUnitS.fv = ∅ := rfl

/-! ### Safe Default Inhabitants (`eDefaultS`) -/

mutual
  /-- Closed safe `RS₁⁻` expression inhabiting any inhabited normal ground type `γ`. -/
  @[expose] def eDefaultS : NormTy → Expr
    | .unit => eUnitS
    | .prod t₁ t₂ => .pair (eDefaultS t₁) (eDefaultS t₂)
    | .sum t₁ t₂ => .inj true t₁ t₂ (eDefaultS t₁)
    | .mu P => .constrS P (eDefaultPolyS P (.mu P))

  /-- Closed safe `RS₁⁻` expression inhabiting `P.applyNorm x` when `P.inhabitedStep = true`. -/
  @[expose] def eDefaultPolyS : PolyF → NormTy → Expr
    | .id, _ => eUnitS
    | .const c, _ => eDefaultS c
    | .prod P₁ P₂, x => .pair (eDefaultPolyS P₁ x) (eDefaultPolyS P₂ x)
    | .sum P₁ P₂, x =>
      if P₁.inhabitedStep then .inj true (P₁.applyNorm x) (P₂.applyNorm x) (eDefaultPolyS P₁ x)
      else .inj false (P₁.applyNorm x) (P₂.applyNorm x) (eDefaultPolyS P₂ x)
end

mutual
  /-- The `ValTree` produced by `eDefaultS γ`. -/
  @[expose] def defaultValS : NormTy → ValTree
    | .unit => .unit
    | .prod t₁ t₂ => .pair t₁ t₂ (defaultValS t₁) (defaultValS t₂)
    | .sum t₁ t₂ => .inj true t₁ t₂ (defaultValS t₁)
    | .mu P => .constr P (defaultValPolyS P (.mu P))

  /-- The `ValTree` produced by `eDefaultPolyS P x`. -/
  @[expose] def defaultValPolyS : PolyF → NormTy → ValTree
    | .id, _ => .unit
    | .const c, _ => defaultValS c
    | .prod P₁ P₂, x => .pair (P₁.applyNorm x) (P₂.applyNorm x)
        (defaultValPolyS P₁ x) (defaultValPolyS P₂ x)
    | .sum P₁ P₂, x =>
      if P₁.inhabitedStep then
        .inj true (P₁.applyNorm x) (P₂.applyNorm x) (defaultValPolyS P₁ x)
      else
        .inj false (P₁.applyNorm x) (P₂.applyNorm x) (defaultValPolyS P₂ x)
end

/-- `eDefaultS γ` is closed, well-typed at `safeTy γ`, and evaluates to `defaultValS γ`
(which has type `γ`) whenever `γ.isInhabited = true`. -/
theorem eDefaultS_spec :
    ∀ γ : NormTy, γ.isInhabited = true →
      (eDefaultS γ).fv = ∅ ∧
      (∀ Γ, HasTypeRS1 Γ (eDefaultS γ) (.ground (safeTy γ))) ∧
      (∀ ρ, EvalVal (eDefaultS γ) ρ (defaultValS γ)) ∧
      (defaultValS γ).HasType γ := by
  intro γ
  refine @NormTy.rec
      (motive_1 := fun γ ↦ γ.isInhabited = true →
        (eDefaultS γ).fv = ∅ ∧
        (∀ Γ, HasTypeRS1 Γ (eDefaultS γ) (.ground (safeTy γ))) ∧
        (∀ ρ, EvalVal (eDefaultS γ) ρ (defaultValS γ)) ∧
        (defaultValS γ).HasType γ)
      (motive_2 := fun P ↦ P.inhabitedStep = true → P.constsInhabited = true →
        ∀ x : NormTy, x.isInhabited = true →
        (eDefaultPolyS P x).fv = ∅ ∧
        (∀ Γ, HasTypeRS1 Γ (eDefaultPolyS P x) (.ground (safeTy (P.applyNorm x)))) ∧
        (∀ ρ, EvalVal (eDefaultPolyS P x) ρ (defaultValPolyS P x)) ∧
        (defaultValPolyS P x).HasType (P.applyNorm x))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ
  · intro _
    exact ⟨rfl, hasTypeRS1_eUnitS, evalVal_eUnitS, .unit⟩
  · intro P ihP h
    have h' := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at h'
    obtain ⟨hfv, hty, hev, hvt⟩ := ihP h'.1 h'.2 (.mu P) h
    exact ⟨by simpa [eDefaultS] using hfv,
      fun Γ ↦ .constrS h (hty Γ),
      fun ρ ↦ .constrS (hev ρ),
      .constr hvt⟩
  · intro t₁ t₂ ih₁ _ h
    simp only [NormTy.isInhabited, Bool.and_eq_true] at h
    obtain ⟨hfv, hty, hev, hvt⟩ := ih₁ h.1
    refine ⟨by simpa [eDefaultS] using hfv, fun Γ ↦ ?_,
      fun ρ ↦ .inj (hev ρ), .inj_left hvt⟩
    exact hasTypeRS1_injS (b := true) h.1 h.2 (hty Γ)
  · intro t₁ t₂ ih₁ ih₂ h
    simp only [NormTy.isInhabited, Bool.and_eq_true] at h
    obtain ⟨hfv₁, hty₁, hev₁, hvt₁⟩ := ih₁ h.1
    obtain ⟨hfv₂, hty₂, hev₂, hvt₂⟩ := ih₂ h.2
    exact ⟨by simp [eDefaultS, hfv₁, hfv₂],
      fun Γ ↦ .pair (hty₁ Γ) (hty₂ Γ),
      fun ρ ↦ by
        have := EvalVal.pair (hev₁ ρ) (hev₂ ρ)
        rwa [ValTree.tyOf_eq_of_hasType hvt₁, ValTree.tyOf_eq_of_hasType hvt₂] at this,
      .pair hvt₁ hvt₂⟩
  · intro hs; simp at hs
  · intro c ihc _ hc x _
    exact ihc hc
  · intro P₁ P₂ ih₁ ih₂ hs hc x hx
    simp only [PolyF.inhabitedStep_sum,
      Bool.or_eq_true] at hs
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    have hi₁ := PolyF.isInhabited_applyNorm hc.1 hx
    have hi₂ := PolyF.isInhabited_applyNorm hc.2 hx
    by_cases h1 : P₁.inhabitedStep = true
    · obtain ⟨hfv, hty, hev, hvt⟩ := ih₁ h1 hc.1 x hx
      refine ⟨by simp [eDefaultPolyS, h1, hfv], fun Γ ↦ ?_,
        fun ρ ↦ by simpa [eDefaultPolyS, defaultValPolyS, h1] using EvalVal.inj (hev ρ),
        by simpa [defaultValPolyS, h1] using ValTree.HasType.inj_left hvt⟩
      simpa [eDefaultPolyS, h1] using
        hasTypeRS1_injS (b := true) hi₁ hi₂ (hty Γ)
    · have h2 : P₂.inhabitedStep = true := hs.resolve_left h1
      obtain ⟨hfv, hty, hev, hvt⟩ := ih₂ h2 hc.2 x hx
      refine ⟨by simp [eDefaultPolyS, h1, hfv], fun Γ ↦ ?_,
        fun ρ ↦ by simpa [eDefaultPolyS, defaultValPolyS, h1] using EvalVal.inj (hev ρ),
        by simpa [defaultValPolyS, h1] using ValTree.HasType.inj_right hvt⟩
      simpa [eDefaultPolyS, h1] using
        hasTypeRS1_injS (b := false) hi₁ hi₂ (hty Γ)
  · intro P₁ P₂ ih₁ ih₂ hs hc x hx
    simp only [
      PolyF.inhabitedStep_prod, Bool.and_eq_true] at hs
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    obtain ⟨hfv₁, hty₁, hev₁, hvt₁⟩ := ih₁ hs.1 hc.1 x hx
    obtain ⟨hfv₂, hty₂, hev₂, hvt₂⟩ := ih₂ hs.2 hc.2 x hx
    exact ⟨by simp [eDefaultPolyS, hfv₁, hfv₂],
      fun Γ ↦ .pair (hty₁ Γ) (hty₂ Γ),
      fun ρ ↦ by
        have := EvalVal.pair (hev₁ ρ) (hev₂ ρ)
        rwa [ValTree.tyOf_eq_of_hasType hvt₁, ValTree.tyOf_eq_of_hasType hvt₂] at this,
      .pair hvt₁ hvt₂⟩

/-- `eDefaultS γ` has no free variables when `γ.isInhabited = true`. -/
theorem fv_eDefaultS {γ : NormTy} (h : γ.isInhabited = true) : (eDefaultS γ).fv = ∅ :=
(eDefaultS_spec γ h).1

/-- `eDefaultS γ` has type `safeTy γ` in any context when `γ.isInhabited = true`. -/
theorem hasTypeRS1_eDefaultS {γ : NormTy} (h : γ.isInhabited = true) (Γ : Ctx RTy) :
  HasTypeRS1 Γ (eDefaultS γ) (.ground (safeTy γ)) :=
(eDefaultS_spec γ h).2.1 Γ

/-- `eDefaultS γ` evaluates to `defaultValS γ` in any environment when `γ.isInhabited = true`. -/
theorem evalVal_eDefaultS {γ : NormTy} (h : γ.isInhabited = true) (ρ : ValEnv) :
    EvalVal (eDefaultS γ) ρ (defaultValS γ) :=
  (eDefaultS_spec γ h).2.2.1 ρ

/-- `defaultValS γ` has type `γ` when `γ.isInhabited = true`. -/
theorem hasType_defaultValS {γ : NormTy} (h : γ.isInhabited = true) :
    (defaultValS γ).HasType γ :=
  (eDefaultS_spec γ h).2.2.2

/-! ### Safe Finite Enumerations (`tyFin`) -/

/-- Ground type with `n + 1` elements: `tyFin 0 = unit`, `tyFin (k+1) = unit + tyFin k`. -/
@[expose] def tyFin : ℕ → NormTy
  | 0 => .unit
  | n + 1 => .sum .unit (tyFin n)

/-- `tyFin` is inhabited for all `n`. -/
@[simp] theorem isInhabited_tyFin (n : ℕ) : (tyFin n).isInhabited = true := by
  induction n with | zero => rfl | succ n ih => simp [tyFin, NormTy.isInhabited, ih]

/-- Canonical `ValTree` encoding of `k ≤ n` in `tyFin n`. -/
@[expose] def valFin : ℕ → ℕ → ValTree
  | 0, _ => .unit
  | n + 1, 0 => .inj true .unit (tyFin n) .unit
  | n + 1, k + 1 => .inj false .unit (tyFin n) (valFin n k)

/-- `valFin n k` has type `tyFin n`. -/
theorem hasType_valFin (n k : ℕ) : (valFin n k).HasType (tyFin n) := by
  induction n generalizing k with
  | zero => exact .unit
  | succ n ih => cases k with | zero => exact .inj_left .unit | succ k => exact .inj_right (ih k)

/-- Closed safe `RS₁⁻` literal `eValFinS n k : safeTy (tyFin n)`. -/
@[expose] def eValFinS : ℕ → ℕ → Expr
  | 0, _ => eUnitS
  | n + 1, 0 => .inj true .unit (tyFin n) eUnitS
  | n + 1, k + 1 => .inj false .unit (tyFin n) (eValFinS n k)

/-- `eValFinS n k` has no free variables. -/
@[simp] theorem fv_eValFinS (n k : ℕ) : (eValFinS n k).fv = ∅ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => cases k with | zero => rfl | succ k => simpa [eValFinS] using ih k

/-- Typing of `eValFinS n k`. -/
theorem hasTypeRS1_eValFinS (n k : ℕ) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eValFinS n k) (.ground (safeTy (tyFin n))) := by
  induction n generalizing k with
  | zero => exact hasTypeRS1_eUnitS Γ
  | succ n ih =>
    cases k with
    | zero => exact hasTypeRS1_injS (b := true) rfl (isInhabited_tyFin n) (hasTypeRS1_eUnitS Γ)
    | succ k => exact hasTypeRS1_injS (b := false) rfl (isInhabited_tyFin n) (ih k)

/-- Semantics of `eValFinS n k`. -/
theorem evalVal_eValFinS (n k : ℕ) (ρ : ValEnv) : EvalVal (eValFinS n k) ρ (valFin n k) := by
  induction n generalizing k with
  | zero => exact evalVal_eUnitS ρ
  | succ n ih =>
    cases k with | zero => exact .inj (evalVal_eUnitS ρ) | succ k => exact .inj (ih k)

/-- Safe `n + 1`-way case dispatch on `scrut : safeTy (tyFin n)` using dummy binder `z`. -/
@[expose] def eCaseFinS : (n : ℕ) → ℕ → Expr → (Fin (n + 1) → Expr) → Expr
  | 0, _, _, branches => branches 0
  | n + 1, z, scrut, branches =>
    .case scrut z (branches 0) z (eCaseFinS n z (.var z) (fun i ↦ branches i.succ))

/-- Freshness of a variable `y` for `eCaseFinS n z scrut branches`. -/
theorem not_mem_fv_eCaseFinS : ∀ (n z : ℕ) (scrut : Expr) (branches : Fin (n + 1) → Expr) (y : ℕ),
    y ∉ scrut.fv → (∀ i, y ∉ (branches i).fv) → y ∉ (eCaseFinS n z scrut branches).fv
  | 0, _, _, branches, y, _, hb => hb 0
  | n + 1, z, scrut, branches, y, hs, hb => by
    simp only [eCaseFinS, Expr.fv, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    refine ⟨⟨hs, fun _ ↦ hb 0⟩, fun hyz ↦ ?_⟩
    exact not_mem_fv_eCaseFinS n z (.var z) (fun i ↦ branches i.succ) y
      (by simp [Expr.fv, hyz]) (fun i ↦ hb i.succ)

/-- Typing of `eCaseFinS` whenever `z` is fresh for all branches and the result type is safe. -/
theorem hasTypeRS1_eCaseFinS : ∀ (n z : ℕ) {Γ : Ctx RTy} {scrut : Expr} {γ : RTy}
    {branches : Fin (n + 1) → Expr},
    γ.isSafe = true →
    (∀ i, z ∉ (branches i).fv) →
    HasTypeRS1 Γ scrut (.ground (safeTy (tyFin n))) →
    (∀ i, HasTypeRS1 Γ (branches i) (.ground γ)) →
    HasTypeRS1 Γ (eCaseFinS n z scrut branches) (.ground γ)
  | 0, _, _, _, _, _, _, _, _, hb => hb 0
  | n + 1, z, Γ, scrut, γ, branches, hγs, hz, hs, hb => by
    refine .case (Or.inr hγs) hs ?_ ?_
    · exact (hb 0).ctx_congr fun x hx ↦ by
        have hne : x ≠ z := fun h ↦ hz 0 (h ▸ hx)
        simp [Ctx.lookup_extend_ne _ hne]
    · refine hasTypeRS1_eCaseFinS n z hγs (fun i ↦ hz i.succ)
        (.var (by simp) (by simp)) (fun i ↦ ?_)
      exact (hb i.succ).ctx_congr fun x hx ↦ by
        have hne : x ≠ z := fun h ↦ hz i.succ (h ▸ hx)
        simp [Ctx.lookup_extend_ne _ hne]

/-- Exact `EvalVal` semantics of `eCaseFinS`: dispatching on `valFin n k` (`k ≤ n`) selects
`branches ⟨k, _⟩`. -/
theorem evalVal_eCaseFinS : ∀ (n z : ℕ) {scrut : Expr} {branches : Fin (n + 1) → Expr}
    {ρ : ValEnv} {k : ℕ} {res : ValTree},
    (hk : k ≤ n) →
    (∀ i, z ∉ (branches i).fv) →
    EvalVal scrut ρ (valFin n k) →
    EvalVal (branches ⟨k, Nat.lt_succ_of_le hk⟩) ρ res →
    EvalVal (eCaseFinS n z scrut branches) ρ res
  | 0, _, _, _, _, k, _, hk, _, _, hbr => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; exact hbr
  | n + 1, z, scrut, branches, ρ, k, res, hk, hz, hs, hbr => by
    cases k with
    | zero =>
      refine .case (b := true) hs ?_
      exact hbr.env_congr fun x hx ↦ by
        have hne : x ≠ z := fun h ↦ hz 0 (h ▸ hx)
        simp [ValEnv.lookup_extend_ne _ _ hne]
    | succ k' =>
      refine .case (b := false) hs ?_
      refine evalVal_eCaseFinS n z (Nat.le_of_succ_le_succ hk) (fun i ↦ hz i.succ)
        (.var (by simp)) ?_
      exact hbr.env_congr fun x hx ↦ by
        have hne : x ≠ z := fun h ↦ hz ⟨k' + 1, Nat.lt_succ_of_le hk⟩ (h ▸ hx)
        simp [ValEnv.lookup_extend_ne _ _ hne]

/-- Closed safe `RS₁⁻` boolean literal `true` (`inj₁ ()`) / `false` (`inj₂ ()`) in `tyBool`. -/
@[expose] def eBoolS (b : Bool) : Expr :=
  .inj b .unit .unit eUnitS

/-- `eBoolS b` has no free variables. -/
@[simp] theorem fv_eBoolS (b : Bool) : (eBoolS b).fv = ∅ := rfl

/-- Typing of `eBoolS b`. -/
theorem hasTypeRS1_eBoolS (b : Bool) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eBoolS b) (.ground (safeTy tyBool)) :=
  hasTypeRS1_injS (b := b) rfl rfl (by cases b <;> exact hasTypeRS1_eUnitS Γ)

/-- Semantics of `eBoolS b`. -/
theorem evalVal_eBoolS (b : Bool) (ρ : ValEnv) :
    EvalVal (eBoolS b) ρ (ValTree.ofBool b) := by
  cases b <;> exact .inj (evalVal_eUnitS ρ)

/-- Closed safe O(1) equality `eEqFinS n : safeTy (tyFin n × tyFin n) → safeTy tyBool`. -/
@[expose] def eEqFinS (n : ℕ) : Expr :=
  .lam 0 (eCaseFinS n 1 (.proj true (.var 0)) fun i ↦
    eCaseFinS n 2 (.proj false (.var 0)) fun j ↦ eBoolS (decide (i = j)))

/-- Typing of `eEqFinS n`. -/
theorem hasTypeRS1_eEqFinS (n : ℕ) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eEqFinS n)
      (.arrow (safeTy (.prod (tyFin n) (tyFin n))) (safeTy tyBool)) := by
  refine .lam (by simp) ?_
  have hvar0 : HasTypeRS1 (Γ.extend 0 (safeTy (.prod (tyFin n) (tyFin n)))) (.var 0)
      (.ground (.prod (safeTy (tyFin n)) (safeTy (tyFin n)))) :=
    .var (by simp [safeTy_prod]) (by simp)
  refine hasTypeRS1_eCaseFinS n 1 (by simp) ?_ (.proj (b := true) hvar0) ?_
  · intro _
    exact not_mem_fv_eCaseFinS n 2 (.proj false (.var 0)) _ 1
      (by simp) (fun _ ↦ by simp)
  · intro _
    exact hasTypeRS1_eCaseFinS n 2 (by simp) (fun _ ↦ by simp)
      (.proj (b := false) hvar0) (fun _ ↦ hasTypeRS1_eBoolS _ _)

/-- Exact `EvalVal` semantics of `eEqFinS n` on `valFin n i` and `valFin n j` (`i, j ≤ n`). -/
theorem evalVal_eEqFinS (n : ℕ) {e : Expr} {ρ : ValEnv} {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n)
    (he : EvalVal e ρ (.pair (tyFin n) (tyFin n) (valFin n i) (valFin n j))) :
    EvalVal (.app (eEqFinS n) e) ρ (ValTree.ofBool (decide (i = j))) := by
  refine .app he ?_
  refine evalVal_eCaseFinS n 1 hi (fun _ ↦ not_mem_fv_eCaseFinS n 2 (.proj false (.var 0)) _ 1
    (by simp) (fun _ ↦ by simp))
    (.proj (b := true) (EvalVal.var (v := .pair (tyFin n) (tyFin n) (valFin n i) (valFin n j))
      (by simp))) ?_
  refine evalVal_eCaseFinS n 2 hj (fun _ ↦ by simp)
    (.proj (b := false) (EvalVal.var (v := .pair (tyFin n) (tyFin n) (valFin n i) (valFin n j))
      (by simp))) ?_
  have hdec : decide (⟨i, Nat.lt_succ_of_le hi⟩ = (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1))) =
      decide (i = j) := by
    by_cases h : i = j <;> simp [h]
  rw [hdec]
  exact evalVal_eBoolS _ _

/-! ### Tagged Ground-Type Universe (`tySumList` / `Grd`) -/

/-- Right-associated sum `γ₀ + (γ₁ + ... + γ_{ℓ-1})` of a non-empty list of ground types. -/
@[expose] def tySumList : List NormTy → NormTy
  | [] => .unit
  | [t] => t
  | t :: t' :: rest => .sum t (tySumList (t' :: rest))

/-- `tySumList tys` is inhabited whenever every type in `tys` is inhabited. -/
theorem isInhabited_tySumList : ∀ (tys : List NormTy),
    (∀ t ∈ tys, t.isInhabited = true) → (tySumList tys).isInhabited = true
  | [], _ => rfl
  | [t], h => h t List.mem_cons_self
  | t :: t' :: rest, h => by
    simp only [tySumList, NormTy.isInhabited, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self,
      isInhabited_tySumList (t' :: rest) (fun s hs ↦ h s (List.mem_cons_of_mem _ hs))⟩

/-- Canonical `ValTree` injection of `v` into summand `k` of `tySumList tys`. -/
@[expose] def valSumList : List NormTy → ℕ → ValTree → ValTree
  | [], _, _ => .unit
  | [_], _, v => v
  | t :: t' :: rest, 0, v => .inj true t (tySumList (t' :: rest)) v
  | t :: t' :: rest, k + 1, v => .inj false t (tySumList (t' :: rest))
      (valSumList (t' :: rest) k v)

/-- `valSumList tys k v` has type `tySumList tys` when `k < tys.length` and `v : tys[k]`. -/
theorem hasType_valSumList : ∀ (tys : List NormTy) (k : ℕ) (hk : k < tys.length) {v : ValTree},
    v.HasType (tys[k]'hk) → (valSumList tys k v).HasType (tySumList tys)
  | [], _, hk, _, _ => absurd hk (by simp)
  | [_], k, hk, _, hv => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hv
  | t :: t' :: rest, 0, _, _, hv => .inj_left hv
  | t :: t' :: rest, k + 1, hk, _, hv =>
    .inj_right (hasType_valSumList (t' :: rest) k (Nat.lt_of_succ_lt_succ hk) hv)

/-- Safe `RS₁⁻` injection of expression `e` into summand `k` of `safeTy (tySumList tys)`. -/
@[expose] def eInjSumListS : List NormTy → ℕ → Expr → Expr
  | [], _, _ => eUnitS
  | [_], _, e => e
  | t :: t' :: rest, 0, e => .inj true t (tySumList (t' :: rest)) e
  | t :: t' :: rest, k + 1, e => .inj false t (tySumList (t' :: rest))
      (eInjSumListS (t' :: rest) k e)

/-- Free variables of `eInjSumListS tys k e` are contained in `e.fv`. -/
theorem not_mem_fv_eInjSumListS : ∀ (tys : List NormTy) (k : ℕ) (e : Expr) (y : ℕ),
    y ∉ e.fv → y ∉ (eInjSumListS tys k e).fv
  | [], _, _, _, _ => by simp [eInjSumListS, fv_eUnitS]
  | [_], _, _, _, hy => hy
  | _ :: _ :: _, 0, _, _, hy => by simpa [eInjSumListS, Expr.fv] using hy
  | _ :: t' :: rest, k + 1, e, y, hy => by
    simpa [eInjSumListS, Expr.fv] using not_mem_fv_eInjSumListS (t' :: rest) k e y hy

/-- Typing of `eInjSumListS tys k e`. -/
theorem hasTypeRS1_eInjSumListS : ∀ (tys : List NormTy) (k : ℕ) (hk : k < tys.length)
    (_ : ∀ t ∈ tys, t.isInhabited = true) {Γ : Ctx RTy} {e : Expr},
    HasTypeRS1 Γ e (.ground (safeTy (tys[k]'hk))) →
    HasTypeRS1 Γ (eInjSumListS tys k e) (.ground (safeTy (tySumList tys)))
  | [], _, hk, _, _, _, _ => absurd hk (by simp)
  | [_], k, hk, _, _, _, he => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact he
  | t :: t' :: rest, 0, _, hinh, _, _, he => by
    have ht := hinh t List.mem_cons_self
    have hrest := isInhabited_tySumList (t' :: rest)
      (fun s hs ↦ hinh s (List.mem_cons_of_mem _ hs))
    exact hasTypeRS1_injS (b := true) ht hrest he
  | t :: t' :: rest, k + 1, hk, hinh, _, _, he => by
    have ht := hinh t List.mem_cons_self
    have hrest := isInhabited_tySumList (t' :: rest)
      (fun s hs ↦ hinh s (List.mem_cons_of_mem _ hs))
    have ih := hasTypeRS1_eInjSumListS (t' :: rest) k (Nat.lt_of_succ_lt_succ hk)
      (fun s hs ↦ hinh s (List.mem_cons_of_mem _ hs)) he
    exact hasTypeRS1_injS (b := false) ht hrest ih

/-- Semantics of `eInjSumListS tys k e`. -/
theorem evalVal_eInjSumListS : ∀ (tys : List NormTy) (k : ℕ) (_ : k < tys.length)
    {e : Expr} {ρ : ValEnv} {v : ValTree},
    EvalVal e ρ v → EvalVal (eInjSumListS tys k e) ρ (valSumList tys k v)
  | [], _, hk, _, _, _, _ => absurd hk (by simp)
  | [_], k, hk, _, _, _, he => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact he
  | _ :: _ :: _, 0, _, _, _, _, he => .inj he
  | _ :: t' :: rest, k + 1, hk, _, _, _, he =>
    .inj (evalVal_eInjSumListS (t' :: rest) k (Nat.lt_of_succ_lt_succ hk) he)

/-- Safe case dispatch over `scrut : safeTy (tySumList tys)`, binding summand `i`'s payload to `x`
and using `z ≠ x` as the internal tail variable. -/
@[expose] def eCaseSumListS : (tys : List NormTy) → (z x : ℕ) → Expr →
    (Fin tys.length → Expr) → Expr
  | [], _, _, _, _ => eUnitS
  | [_], _, x, scrut, branches => .app (.lam x (branches 0)) scrut
  | _ :: t' :: rest, z, x, scrut, branches =>
    .case scrut x (branches 0) z
      (eCaseSumListS (t' :: rest) z x (.var z) (fun i ↦ branches i.succ))

/-- Free-variable freshness for `eCaseSumListS`. -/
theorem not_mem_fv_eCaseSumListS : ∀ (tys : List NormTy) (z x : ℕ) (scrut : Expr)
    (branches : Fin tys.length → Expr) (y : ℕ),
    y ∉ scrut.fv → (∀ i, y ∉ (branches i).fv) →
    y ∉ (eCaseSumListS tys z x scrut branches).fv
  | [], _, _, _, _, _, _, _ => by simp [eCaseSumListS, fv_eUnitS]
  | [_], _, x, scrut, branches, y, hs, hb => by
    simp only [eCaseSumListS, Expr.fv, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    exact ⟨fun _ ↦ hb 0, hs⟩
  | _ :: t' :: rest, z, x, scrut, branches, y, hs, hb => by
    simp only [eCaseSumListS, Expr.fv, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    refine ⟨⟨hs, fun _ ↦ hb 0⟩, fun hyz ↦ ?_⟩
    exact not_mem_fv_eCaseSumListS (t' :: rest) z x (.var z) (fun i ↦ branches i.succ) y
      (by simp [Expr.fv, hyz]) (fun i ↦ hb i.succ)

/-- Typing of `eCaseSumListS` when `z` is fresh for all branches and `z ≠ x`. -/
theorem hasTypeRS1_eCaseSumListS : ∀ (tys : List NormTy) (_ : tys ≠ [])
    (_ : ∀ t ∈ tys, t.isInhabited = true) (z x : ℕ) (_ : z ≠ x)
    {Γ : Ctx RTy} {scrut : Expr} {γ : RTy} {branches : Fin tys.length → Expr},
    γ.isSafe = true →
    (∀ i, z ∉ (branches i).fv) →
    HasTypeRS1 Γ scrut (.ground (safeTy (tySumList tys))) →
    (∀ i : Fin tys.length, HasTypeRS1 (Γ.extend x (safeTy (tys[i.1]'i.2)))
      (branches i) (.ground γ)) →
    HasTypeRS1 Γ (eCaseSumListS tys z x scrut branches) (.ground γ)
  | [], hne, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [t], _, hinh, _, x, _, _, scrut, _, branches, _, _, hs, hb =>
    .app (.lam (by simp [hinh t List.mem_cons_self]) (hb 0)) hs
  | t :: t' :: rest, _, hinh, z, x, hzx, Γ, scrut, γ, branches, hγs, hz, hs, hb => by
    have hrest_inh : ∀ s ∈ t' :: rest, s.isInhabited = true :=
      fun s hs' ↦ hinh s (List.mem_cons_of_mem _ hs')
    refine .case (Or.inr hγs) hs (hb 0) ?_
    refine hasTypeRS1_eCaseSumListS (t' :: rest) (List.cons_ne_nil _ _) hrest_inh z x hzx hγs
      (fun i ↦ hz i.succ)
      (.var (by simp) (by simp [isInhabited_tySumList _ hrest_inh])) (fun i ↦ ?_)
    exact (hb i.succ).ctx_congr fun w hw ↦ by
      by_cases hwx : w = x
      · subst hwx; simp
      · have hwz : w ≠ z := fun h ↦ hz i.succ (h ▸ hw)
        simp [hwx, hwz]

/-- Exact `EvalVal` semantics of `eCaseSumListS` on `valSumList tys k v`. -/
theorem evalVal_eCaseSumListS : ∀ (tys : List NormTy) (k : ℕ) (hk : k < tys.length)
    (z x : ℕ) (_ : z ≠ x) {scrut : Expr} {branches : Fin tys.length → Expr}
    {ρ : ValEnv} {v res : ValTree},
    (∀ i, z ∉ (branches i).fv) →
    EvalVal scrut ρ (valSumList tys k v) →
    EvalVal (branches ⟨k, hk⟩) (ρ.extend x v) res →
    EvalVal (eCaseSumListS tys z x scrut branches) ρ res
  | [], _, hk, _, _, _, _, _, _, _, _, _, _, _ => absurd hk (by simp)
  | [_], k, hk, _, _, _, _, _, _, _, _, _, hs, hbr => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact .app hs hbr
  | _ :: t' :: rest, 0, _, _, _, _, _, _, _, _, _, _, hs, hbr =>
    .case (b := true) hs hbr
  | _ :: t' :: rest, k + 1, hk, z, x, hzx, scrut, branches, ρ, v, res, hz, hs, hbr => by
    refine .case (b := false) hs ?_
    refine evalVal_eCaseSumListS (t' :: rest) k (Nat.lt_of_succ_lt_succ hk) z x hzx
      (fun i ↦ hz i.succ)
        (EvalVal.var (v := valSumList (t' :: rest) k v) (by simp)) ?_
    exact hbr.env_congr fun w hw ↦ by
      by_cases hwx : w = x
      · subst hwx; simp [ValEnv.extend_eq_cons]
      · have hwz : w ≠ z := fun h ↦ hz ⟨k + 1, hk⟩ (h ▸ hw)
        simp [ValEnv.extend_eq_cons, hwx, hwz]

/-- Safe extraction `extract_k : safeTy (tySumList tys) → safeTy tys[k]` (`ms.tex:2174-2179`). -/
@[expose] def eExtractSumListS (tys : List NormTy) (k : ℕ) (hk : k < tys.length) : Expr :=
  .lam 0 (eCaseSumListS tys 1 2 (.var 0) fun i ↦
    if _ : i.1 = k then .var 2 else eDefaultS (tys[k]'hk))

/-- Typing of `eExtractSumListS`. -/
theorem hasTypeRS1_eExtractSumListS (tys : List NormTy) (k : ℕ) (hk : k < tys.length)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eExtractSumListS tys k hk)
      (.arrow (safeTy (tySumList tys)) (safeTy (tys[k]'hk))) := by
  have hne : tys ≠ [] := by rintro rfl; simp at hk
  have hki : (tys[k]'hk).isInhabited = true := hinh _ (List.getElem_mem hk)
  refine .lam (by simp [isInhabited_tySumList tys hinh]) ?_
  refine hasTypeRS1_eCaseSumListS tys hne hinh 1 2 (by omega) (by simp)
    (fun i ↦ by split_ifs <;> simp [fv_eDefaultS hki])
    (.var (by simp) (by simp [isInhabited_tySumList tys hinh])) (fun i ↦ ?_)
  split_ifs with h
  · subst h; exact .var (by simp) (by simp [hki])
  · exact hasTypeRS1_eDefaultS hki _

/-- Exact semantics of `eExtractSumListS` on `valSumList tys k v`. -/
theorem evalVal_eExtractSumListS (tys : List NormTy) (k : ℕ) (hk : k < tys.length)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) {e : Expr} {ρ : ValEnv} {v : ValTree}
    (he : EvalVal e ρ (valSumList tys k v)) :
    EvalVal (.app (eExtractSumListS tys k hk) e) ρ v := by
  have hki : (tys[k]'hk).isInhabited = true := hinh _ (List.getElem_mem hk)
  refine .app he ?_
  refine evalVal_eCaseSumListS tys k hk 1 2 (by omega)
    (fun i ↦ by split_ifs <;> simp [fv_eDefaultS hki])
    (EvalVal.var (v := valSumList tys k v) (by simp)) ?_
  simp only [↓reduceDIte]
  exact .var (by simp)

/-! ### Safe Ground-Type Operations on `Grd = tySumList tys` -/

/-- Canonical index of `t` in `tys` (first occurrence, or `0` if absent). -/
@[expose] def idxOfTy (tys : List NormTy) (t : NormTy) : ℕ :=
  (tys.idxOf? t).getD 0

/-- If `t ∈ tys`, then `idxOfTy tys t < tys.length` and `tys[idxOfTy tys t] = t`. -/
theorem idxOfTy_spec {tys : List NormTy} {t : NormTy} (ht : t ∈ tys) :
    ∃ hlt : idxOfTy tys t < tys.length, tys[idxOfTy tys t]'hlt = t := by
  induction tys with
  | nil => simp at ht
  | cons a rest ih =>
    by_cases hta : a = t
    · subst hta
      have : idxOfTy (a :: rest) a = 0 := by simp [idxOfTy, List.idxOf?_cons]
      exact ⟨by simp [this], by simp [this]⟩
    · have ht' : t ∈ rest := (List.mem_cons.mp ht).resolve_left (fun h ↦ hta h.symm)
      obtain ⟨hlt, heq⟩ := ih ht'
      have hbeq : (a == t) = false := beq_false_of_ne hta
      have hidx : idxOfTy (a :: rest) t = idxOfTy rest t + 1 := by
        simp only [idxOfTy, List.idxOf?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases h : rest.idxOf? t with
        | none =>
          have : t ∉ rest := by simpa [List.idxOf?_eq_none_iff] using h
          exact absurd ht' this
        | some j => simp
      exact ⟨by simp [hidx, hlt], by simp [hidx, heq]⟩

/-- Canonical `Grd` encoding of a value `v` relative to type list `tys`. -/
@[expose] def encVal (tys : List NormTy) (v : ValTree) : ValTree :=
  valSumList tys (idxOfTy tys v.tyOf) v

/-- Safe pairing `eGrdPair tys : safeTy (Grd × Grd) → safeTy Grd` (`ms.tex:2182-2195`). -/
@[expose] def eGrdPair (tys : List NormTy) : Expr :=
  .lam 0 (eCaseSumListS tys 1 2 (.proj true (.var 0)) fun i ↦
    eCaseSumListS tys 3 4 (.proj false (.var 0)) fun j ↦
      let pTy := NormTy.prod (tys[i.1]'i.2) (tys[j.1]'j.2)
      if _ : pTy ∈ tys then
        eInjSumListS tys (idxOfTy tys pTy) (.pair (.var 2) (.var 4))
      else eDefaultS (tySumList tys))

/-- Typing of `eGrdPair tys`. -/
theorem hasTypeRS1_eGrdPair (tys : List NormTy) (hne : tys ≠ [])
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdPair tys)
      (.arrow (safeTy (.prod (tySumList tys) (tySumList tys))) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  refine .lam (by simp [hgi]) ?_
  refine hasTypeRS1_eCaseSumListS tys hne hinh 1 2 (by omega) (by simp)
    (fun i ↦ not_mem_fv_eCaseSumListS tys 3 4 (.proj false (.var 0)) _ 1
      (by simp) (fun j ↦ by
        dsimp only; split_ifs with hm
        · exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
        · simp [fv_eDefaultS hgi]))
    (.proj (b := true) (.var (γ := .prod (safeTy (tySumList tys)) (safeTy (tySumList tys)))
      (by simp [safeTy_prod]) (by simp [hgi]))) (fun i ↦ ?_)
  refine hasTypeRS1_eCaseSumListS tys hne hinh 3 4 (by omega) (by simp)
    (fun j ↦ by
      dsimp only; split_ifs with hm
      · exact not_mem_fv_eInjSumListS _ _ _ 3 (by simp)
      · simp [fv_eDefaultS hgi])
    (.proj (b := false) (.var (γ := .prod (safeTy (tySumList tys)) (safeTy (tySumList tys)))
      (by simp [safeTy_prod]) (by simp [hgi]))) (fun j ↦ ?_)
  dsimp only
  split_ifs with hm
  · obtain ⟨hlt, heq⟩ := idxOfTy_spec hm
    refine hasTypeRS1_eInjSumListS tys _ hlt hinh ?_
    rw [heq]
    exact .pair (.var (by simp) (by simp [hinh _ (List.getElem_mem i.2)]))
      (.var (by simp) (by simp [hinh _ (List.getElem_mem j.2)]))
  · exact hasTypeRS1_eDefaultS hgi _

/-- Exact semantics of `eGrdPair tys` on encoded well-typed values whose product lies in `tys`. -/
theorem evalVal_eGrdPair (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    {e : Expr} {ρ : ValEnv} {v₁ v₂ : ValTree}
    (ht₁ : v₁.tyOf ∈ tys) (ht₂ : v₂.tyOf ∈ tys)
    (hp : NormTy.prod v₁.tyOf v₂.tyOf ∈ tys)
    (he : EvalVal e ρ (.pair (tySumList tys) (tySumList tys) (encVal tys v₁) (encVal tys v₂))) :
    EvalVal (.app (eGrdPair tys) e) ρ (encVal tys (.pair v₁.tyOf v₂.tyOf v₁ v₂)) := by
  have hgi := isInhabited_tySumList tys hinh
  obtain ⟨hi, heqi⟩ := idxOfTy_spec ht₁
  obtain ⟨hj, heqj⟩ := idxOfTy_spec ht₂
  obtain ⟨hp_lt, heqp⟩ := idxOfTy_spec hp
  refine .app he ?_
  refine evalVal_eCaseSumListS tys (idxOfTy tys v₁.tyOf) hi 1 2 (by omega)
    (fun i ↦ not_mem_fv_eCaseSumListS tys 3 4 (.proj false (.var 0)) _ 1
      (by simp) (fun j ↦ by
        dsimp only; split_ifs with hm
        · exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
        · simp [fv_eDefaultS hgi]))
    (.proj (b := true) (EvalVal.var (v := .pair (tySumList tys) (tySumList tys)
      (encVal tys v₁) (encVal tys v₂)) (by simp))) ?_
  refine evalVal_eCaseSumListS tys (idxOfTy tys v₂.tyOf) hj 3 4 (by omega)
    (fun j ↦ by
      dsimp only; split_ifs with hm
      · exact not_mem_fv_eInjSumListS _ _ _ 3 (by simp)
      · simp [fv_eDefaultS hgi])
    (.proj (b := false) (EvalVal.var (v := .pair (tySumList tys) (tySumList tys)
      (encVal tys v₁) (encVal tys v₂)) (by simp))) ?_
  dsimp only
  simp only [heqi, heqj, hp, ↓reduceDIte]
  exact evalVal_eInjSumListS tys (idxOfTy tys (.prod v₁.tyOf v₂.tyOf)) hp_lt
    (EvalVal.pair (EvalVal.var (v := v₁) (by simp)) (EvalVal.var (v := v₂) (by simp)))

/-- Safe projection `eGrdProj tys b : safeTy Grd → safeTy Grd`. -/
@[expose] def eGrdProj (tys : List NormTy) (b : Bool) : Expr :=
  .lam 0 (eCaseSumListS tys 1 2 (.var 0) fun i ↦
    match tys[i.1]'i.2 with
    | .prod t₁ t₂ =>
      let resTy := if b then t₁ else t₂
      if _ : resTy ∈ tys then
        eInjSumListS tys (idxOfTy tys resTy) (.proj b (.var 2))
      else eDefaultS (tySumList tys)
    | _ => eDefaultS (tySumList tys))

/-- Typing of `eGrdProj tys b`. -/
theorem hasTypeRS1_eGrdProj (tys : List NormTy) (hne : tys ≠ [])
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (b : Bool) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdProj tys b) (.arrow (safeTy (tySumList tys)) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  refine .lam (by simp [hgi]) ?_
  refine hasTypeRS1_eCaseSumListS tys hne hinh 1 2 (by omega) (by simp) (fun i ↦ ?_)
    (.var (by simp) (by simp [hgi])) (fun i ↦ ?_)
  · cases tys[i.1]'i.2 with
    | prod t₁ t₂ =>
      dsimp only
      by_cases hm : (if b then t₁ else t₂) ∈ tys
      · simp only [dite_eq_left hm]
        exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
      · simp only [dite_eq_right hm, fv_eDefaultS hgi, Finset.notMem_empty, not_false_eq_true]
    | _ => simp [fv_eDefaultS hgi]
  · have hi_inh := hinh _ (List.getElem_mem i.2)
    cases hti : tys[i.1]'i.2 with
    | prod t₁ t₂ =>
      dsimp only
      by_cases hm : (if b then t₁ else t₂) ∈ tys
      · simp only [dite_eq_left hm]
        obtain ⟨hlt, heq⟩ := idxOfTy_spec hm
        refine hasTypeRS1_eInjSumListS tys _ hlt hinh ?_
        rw [heq]
        have hvar : HasTypeRS1 (Ctx.extend (Ctx.extend Γ 0 (safeTy (tySumList tys))) 2
            (safeTy (.prod t₁ t₂))) (.var 2) (.ground (.prod (safeTy t₁) (safeTy t₂))) :=
          .var (by simp [safeTy_prod])
            (by simpa [hti, safeTy_prod] using
              (show (safeTy (tys[i.1]'i.2)).isInhabited = true by simp [hi_inh]))
        cases b with
        | true => exact HasTypeRSExt.proj (b := true) hvar
        | false => exact HasTypeRSExt.proj (b := false) hvar
      · simp only [dite_eq_right hm]; exact hasTypeRS1_eDefaultS hgi _
    | _ => exact hasTypeRS1_eDefaultS hgi _

/-- Exact semantics of `eGrdProj tys b` on an encoded well-typed pair. -/
theorem evalVal_eGrdProj (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (b : Bool) {e : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {v₁ v₂ : ValTree}
    (hp : NormTy.prod t₁ t₂ ∈ tys) (hres_mem : (if b then t₁ else t₂) ∈ tys)
    (hv₁ : v₁.HasType t₁) (hv₂ : v₂.HasType t₂)
    (he : EvalVal e ρ (encVal tys (.pair t₁ t₂ v₁ v₂))) :
    EvalVal (.app (eGrdProj tys b) e) ρ (encVal tys (if b then v₁ else v₂)) := by
  have hgi := isInhabited_tySumList tys hinh
  obtain ⟨hi, heqi⟩ := idxOfTy_spec hp
  obtain ⟨hr, heqr⟩ := idxOfTy_spec hres_mem
  refine .app he ?_
  refine evalVal_eCaseSumListS tys (idxOfTy tys (.prod t₁ t₂)) hi 1 2 (by omega) (fun i ↦ ?_)
    (EvalVal.var (v := encVal tys (.pair t₁ t₂ v₁ v₂)) (by simp)) ?_
  · cases tys[i.1]'i.2 with
    | prod t₁' t₂' =>
      dsimp only
      by_cases hm : (if b then t₁' else t₂') ∈ tys
      · simp only [dite_eq_left hm]
        exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
      · simp only [dite_eq_right hm, fv_eDefaultS hgi, Finset.notMem_empty, not_false_eq_true]
    | _ => simp [fv_eDefaultS hgi]
  · simp only [heqi, hres_mem, ↓reduceDIte]
    have hpr : EvalVal (.proj b (.var 2))
        ((ρ.extend 0 (encVal tys (.pair t₁ t₂ v₁ v₂))).extend 2 (.pair t₁ t₂ v₁ v₂))
        (if b then v₁ else v₂) :=
      .proj (b := b) (EvalVal.var (v := .pair t₁ t₂ v₁ v₂) (by simp))
    have hty_res : (if b then v₁ else v₂).tyOf = if b then t₁ else t₂ := by
      cases b
      · exact ValTree.tyOf_eq_of_hasType hv₂
      · exact ValTree.tyOf_eq_of_hasType hv₁
    simpa [encVal, hty_res] using
      evalVal_eInjSumListS tys (idxOfTy tys (if b then t₁ else t₂)) hr hpr

/-- Safe injection `eGrdInj tys b t₁ t₂ : safeTy Grd → safeTy Grd` for fixed sum `t₁ + t₂`. -/
@[expose] def eGrdInj (tys : List NormTy) (b : Bool) (t₁ t₂ : NormTy) : Expr :=
  if _ : t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys then
    .lam 0 (eInjSumListS tys (idxOfTy tys (.sum t₁ t₂))
      (.inj b t₁ t₂ (.app (eExtractSumListS tys (idxOfTy tys (if b then t₁ else t₂))
        (idxOfTy_spec (by tauto)).1) (.var 0))))
  else
    .lam 0 (eDefaultS (tySumList tys))

/-- Typing of `eGrdInj tys b t₁ t₂`. -/
theorem hasTypeRS1_eGrdInj (tys : List NormTy)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (b : Bool) (t₁ t₂ : NormTy) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdInj tys b t₁ t₂)
      (.arrow (safeTy (tySumList tys)) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  unfold eGrdInj
  by_cases h : t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys
  · simp only [dite_eq_left h]
    obtain ⟨hi₁, hi₂, hs, ha⟩ := h
    obtain ⟨hs_lt, hs_eq⟩ := idxOfTy_spec hs
    obtain ⟨ha_lt, ha_eq⟩ := idxOfTy_spec ha
    refine .lam (by simp [hgi]) ?_
    refine hasTypeRS1_eInjSumListS tys _ hs_lt hinh ?_
    rw [hs_eq]
    have hex := hasTypeRS1_eExtractSumListS tys _ ha_lt hinh
      (Γ.extend 0 (safeTy (tySumList tys)))
    have happ : HasTypeRS1 (Γ.extend 0 (safeTy (tySumList tys)))
        (.app (eExtractSumListS tys _ ha_lt) (.var 0))
        (.ground (safeTy (if b then t₁ else t₂))) := by
      simpa [ha_eq] using HasTypeRSExt.app hex (.var (by simp) (by simp [hgi]))
    exact hasTypeRS1_injS (b := b) hi₁ hi₂ happ
  · simp only [dite_eq_right h]
    exact .lam (by simp [hgi]) (hasTypeRS1_eDefaultS hgi _)

/-- Exact semantics of `eGrdInj tys b t₁ t₂` on an encoded value of type `if b then t₁ else t₂`. -/
theorem evalVal_eGrdInj (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (b : Bool) {t₁ t₂ : NormTy} {e : Expr} {ρ : ValEnv} {v : ValTree}
    (hi₁ : t₁.isInhabited = true) (hi₂ : t₂.isInhabited = true)
    (hs : NormTy.sum t₁ t₂ ∈ tys) (ha : (if b then t₁ else t₂) ∈ tys)
    (hv : v.HasType (if b then t₁ else t₂))
    (he : EvalVal e ρ (encVal tys v)) :
    EvalVal (.app (eGrdInj tys b t₁ t₂) e) ρ (encVal tys (.inj b t₁ t₂ v)) := by
  have hcond : t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys := ⟨hi₁, hi₂, hs, ha⟩
  unfold eGrdInj; rw [dite_eq_left hcond]
  obtain ⟨hs_lt, _⟩ := idxOfTy_spec hs
  obtain ⟨ha_lt, _⟩ := idxOfTy_spec ha
  refine .app he ?_
  have htyv : v.tyOf = if b then t₁ else t₂ := ValTree.tyOf_eq_of_hasType hv
  have hv0 : EvalVal (.var 0) (ρ.extend 0 (encVal tys v))
      (valSumList tys (idxOfTy tys (if b then t₁ else t₂)) v) :=
    .var (by simp [encVal, htyv])
  have hex := evalVal_eExtractSumListS tys (idxOfTy tys (if b then t₁ else t₂)) ha_lt hinh hv0
  simpa [encVal] using evalVal_eInjSumListS tys _ hs_lt (.inj hex)

/-- Safe sum splitter `eGrdSplitSum tys : safeTy Grd → safeTy (tyBool × Grd)` for CEK rule R7b. -/
@[expose] def eGrdSplitSum (tys : List NormTy) : Expr :=
  .lam 0 (eCaseSumListS tys 1 2 (.var 0) fun i ↦
    match tys[i.1]'i.2 with
    | .sum t₁ t₂ =>
      if _ : t₁ ∈ tys ∧ t₂ ∈ tys then
        .case (.var 2) 3
          (.pair (eBoolS true) (eInjSumListS tys (idxOfTy tys t₁) (.var 3)))
          4
          (.pair (eBoolS false) (eInjSumListS tys (idxOfTy tys t₂) (.var 4)))
      else eDefaultS (.prod tyBool (tySumList tys))
    | _ => eDefaultS (.prod tyBool (tySumList tys)))

/-- Typing of `eGrdSplitSum tys`. -/
theorem hasTypeRS1_eGrdSplitSum (tys : List NormTy) (hne : tys ≠ [])
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdSplitSum tys)
      (.arrow (safeTy (tySumList tys)) (safeTy (.prod tyBool (tySumList tys)))) := by
  have hgi := isInhabited_tySumList tys hinh
  have hpi : (NormTy.prod tyBool (tySumList tys)).isInhabited = true := by
    simp [NormTy.isInhabited, hgi]
  refine .lam (by simp [hgi]) ?_
  refine hasTypeRS1_eCaseSumListS tys hne hinh 1 2 (by omega) (by simp) (fun i ↦ ?_)
    (.var (by simp) (by simp [hgi])) (fun i ↦ ?_)
  · cases tys[i.1]'i.2 with
    | sum t₁ t₂ =>
      dsimp only; split_ifs
      · simp only [Expr.fv_case, Expr.fv_var, Expr.fv_pair, Finset.mem_union,
          Finset.mem_erase, not_or, not_and]
        exact ⟨⟨by simp, fun _ ↦ ⟨by simp, not_mem_fv_eInjSumListS _ _ _ 1 (by simp)⟩⟩,
          fun _ ↦ ⟨by simp, not_mem_fv_eInjSumListS _ _ _ 1 (by simp)⟩⟩
      · simp [fv_eDefaultS hpi]
    | _ => simp [fv_eDefaultS hpi]
  · have hi_inh := hinh _ (List.getElem_mem i.2)
    cases hti : tys[i.1]'i.2 with
    | sum t₁ t₂ =>
      dsimp only; split_ifs with hm
      · obtain ⟨ht₁, ht₂⟩ := hm
        obtain ⟨hl₁, heq₁⟩ := idxOfTy_spec ht₁
        obtain ⟨hl₂, heq₂⟩ := idxOfTy_spec ht₂
        have hvar : HasTypeRS1 (Ctx.extend (Ctx.extend Γ 0 (safeTy (tySumList tys))) 2
            (safeTy (.sum t₁ t₂))) (.var 2) (.ground (.sum (safeTy t₁) (safeTy t₂))) :=
          .var (by simp [safeTy_sum])
            (by simpa [hti, safeTy_sum] using
              (show (safeTy (tys[i.1]'i.2)).isInhabited = true by simp [hi_inh]))
        refine .case (Or.inr (by simp)) hvar ?_ ?_
        · refine .pair (hasTypeRS1_eBoolS true _) (hasTypeRS1_eInjSumListS tys _ hl₁ hinh ?_)
          rw [heq₁]; exact .var (by simp) (by simp [hinh _ ht₁])
        · refine .pair (hasTypeRS1_eBoolS false _) (hasTypeRS1_eInjSumListS tys _ hl₂ hinh ?_)
          rw [heq₂]; exact .var (by simp) (by simp [hinh _ ht₂])
      · exact hasTypeRS1_eDefaultS hpi _
    | _ => exact hasTypeRS1_eDefaultS hpi _

/-- Exact semantics of `eGrdSplitSum tys` on an encoded sum value `.inj b t₁ t₂ a`. -/
theorem evalVal_eGrdSplitSum (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (b : Bool) {t₁ t₂ : NormTy} {e : Expr} {ρ : ValEnv} {a : ValTree}
    (hs : NormTy.sum t₁ t₂ ∈ tys) (ht₁ : t₁ ∈ tys) (ht₂ : t₂ ∈ tys)
    (ha : a.HasType (if b then t₁ else t₂))
    (he : EvalVal e ρ (encVal tys (.inj b t₁ t₂ a))) :
    EvalVal (.app (eGrdSplitSum tys) e) ρ
      (.pair tyBool (tySumList tys) (ValTree.ofBool b) (encVal tys a)) := by
  have hgi := isInhabited_tySumList tys hinh
  have hpi : (NormTy.prod tyBool (tySumList tys)).isInhabited = true := by
    simp [NormTy.isInhabited, hgi]
  obtain ⟨hs_lt, hs_eq⟩ := idxOfTy_spec hs
  obtain ⟨hl₁, _⟩ := idxOfTy_spec ht₁
  obtain ⟨hl₂, _⟩ := idxOfTy_spec ht₂
  refine .app he ?_
  refine evalVal_eCaseSumListS tys (idxOfTy tys (.sum t₁ t₂)) hs_lt 1 2 (by omega) (fun i ↦ ?_)
    (EvalVal.var (v := encVal tys (.inj b t₁ t₂ a)) (by simp)) ?_
  · cases tys[i.1]'i.2 with
    | sum _ _ =>
      dsimp only; split_ifs
      · simp only [Expr.fv_case, Expr.fv_var, Expr.fv_pair, Finset.mem_union,
          Finset.mem_erase, not_or, not_and]
        exact ⟨⟨by simp, fun _ ↦ ⟨by simp, not_mem_fv_eInjSumListS _ _ _ 1 (by simp)⟩⟩,
          fun _ ↦ ⟨by simp, not_mem_fv_eInjSumListS _ _ _ 1 (by simp)⟩⟩
      · simp [fv_eDefaultS hpi]
    | _ => simp [fv_eDefaultS hpi]
  · simp only [hs_eq, ht₁, ht₂, and_self, ↓reduceDIte]
    cases b with
    | true =>
      refine .case (b := true) (EvalVal.var (v := .inj true t₁ t₂ a) (by simp)) ?_
      have ha_ty : a.tyOf = t₁ := ValTree.tyOf_eq_of_hasType ha
      have ha3 : EvalVal (.var 3)
          (((ρ.extend 0 (encVal tys (.inj true t₁ t₂ a))).extend 2 (.inj true t₁ t₂ a)).extend 3 a)
          a := .var (by simp)
      have hinj := evalVal_eInjSumListS tys (idxOfTy tys t₁) hl₁ ha3
      have hp := EvalVal.pair (evalVal_eBoolS true _) hinj
      have hvt_g : (valSumList tys (idxOfTy tys t₁) a).HasType (tySumList tys) :=
        hasType_valSumList tys _ hl₁ (by rw [(idxOfTy_spec ht₁).2]; exact ha)
      have htb : (ValTree.ofBool true).tyOf = tyBool := rfl
      simpa [encVal, ha_ty, ValTree.tyOf_eq_of_hasType hvt_g, htb] using hp
    | false =>
      refine .case (b := false) (EvalVal.var (v := .inj false t₁ t₂ a) (by simp)) ?_
      have ha_ty : a.tyOf = t₂ := ValTree.tyOf_eq_of_hasType ha
      have ha4 : EvalVal (.var 4)
          (((ρ.extend 0 (encVal tys (.inj false t₁ t₂ a))).extend 2
            (.inj false t₁ t₂ a)).extend 4 a) a := .var (by simp)
      have hinj := evalVal_eInjSumListS tys (idxOfTy tys t₂) hl₂ ha4
      have hp := EvalVal.pair (evalVal_eBoolS false _) hinj
      have hvt_g : (valSumList tys (idxOfTy tys t₂) a).HasType (tySumList tys) :=
        hasType_valSumList tys _ hl₂ (by rw [(idxOfTy_spec ht₂).2]; exact ha)
      have htb : (ValTree.ofBool false).tyOf = tyBool := rfl
      simpa [encVal, ha_ty, ValTree.tyOf_eq_of_hasType hvt_g, htb] using hp

/-- Safe data-type constructor `eGrdConstr tys P : safeTy Grd → safeTy Grd` for fixed `μP`. -/
@[expose] def eGrdConstr (tys : List NormTy) (P : PolyF) : Expr :=
  if _ : (NormTy.mu P).isInhabited = true ∧
      NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys then
    .lam 0 (eInjSumListS tys (idxOfTy tys (.mu P))
      (.constrS P (.app (eExtractSumListS tys (idxOfTy tys (P.applyNorm (.mu P)))
        (idxOfTy_spec (by tauto)).1) (.var 0))))
  else
    .lam 0 (eDefaultS (tySumList tys))

/-- Typing of `eGrdConstr tys P`. -/
theorem hasTypeRS1_eGrdConstr (tys : List NormTy)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (P : PolyF) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdConstr tys P)
      (.arrow (safeTy (tySumList tys)) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  unfold eGrdConstr
  split_ifs with h
  · obtain ⟨hP, hm, hu⟩ := h
    obtain ⟨hm_lt, hm_eq⟩ := idxOfTy_spec hm
    obtain ⟨hu_lt, hu_eq⟩ := idxOfTy_spec hu
    refine .lam (by simp [hgi]) ?_
    refine hasTypeRS1_eInjSumListS tys _ hm_lt hinh ?_
    rw [hm_eq]
    have hex := hasTypeRS1_eExtractSumListS tys _ hu_lt hinh
      (Γ.extend 0 (safeTy (tySumList tys)))
    have happ : HasTypeRS1 (Γ.extend 0 (safeTy (tySumList tys)))
        (.app (eExtractSumListS tys _ hu_lt) (.var 0))
        (.ground (safeTy (P.applyNorm (.mu P)))) := by
      simpa [hu_eq] using HasTypeRSExt.app hex (.var (by simp) (by simp [hgi]))
    exact .constrS hP happ
  · exact .lam (by simp [hgi]) (hasTypeRS1_eDefaultS hgi _)

/-- Exact semantics of `eGrdConstr tys P`. -/
theorem evalVal_eGrdConstr (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (P : PolyF) {e : Expr} {ρ : ValEnv} {v : ValTree}
    (hP : (NormTy.mu P).isInhabited = true)
    (hm : NormTy.mu P ∈ tys) (hu : P.applyNorm (.mu P) ∈ tys)
    (hv : v.HasType (P.applyNorm (.mu P)))
    (he : EvalVal e ρ (encVal tys v)) :
    EvalVal (.app (eGrdConstr tys P) e) ρ (encVal tys (.constr P v)) := by
  have hcond : (NormTy.mu P).isInhabited = true ∧
      NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys := ⟨hP, hm, hu⟩
  unfold eGrdConstr; rw [dite_eq_left hcond]
  obtain ⟨hm_lt, _⟩ := idxOfTy_spec hm
  obtain ⟨hu_lt, _⟩ := idxOfTy_spec hu
  refine .app he ?_
  have htyv : v.tyOf = P.applyNorm (.mu P) := ValTree.tyOf_eq_of_hasType hv
  have hv0 : EvalVal (.var 0) (ρ.extend 0 (encVal tys v))
      (valSumList tys (idxOfTy tys (P.applyNorm (.mu P))) v) :=
    .var (by simp [encVal, htyv])
  have hex := evalVal_eExtractSumListS tys (idxOfTy tys (P.applyNorm (.mu P))) hu_lt hinh hv0
  simpa [encVal] using evalVal_eInjSumListS tys _ hm_lt (.constrS hex)

/-- Safe data-type destructor `eGrdDestr tys P : safeTy Grd → safeTy Grd` for fixed `μP`. -/
@[expose] def eGrdDestr (tys : List NormTy) (P : PolyF) : Expr :=
  if _ : NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys then
    .lam 0 (eInjSumListS tys (idxOfTy tys (P.applyNorm (.mu P)))
      (.destrS P (.app (eExtractSumListS tys (idxOfTy tys (.mu P))
        (idxOfTy_spec (by tauto)).1) (.var 0))))
  else
    .lam 0 (eDefaultS (tySumList tys))

/-- Typing of `eGrdDestr tys P`. -/
theorem hasTypeRS1_eGrdDestr (tys : List NormTy)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (P : PolyF) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdDestr tys P)
      (.arrow (safeTy (tySumList tys)) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  unfold eGrdDestr
  split_ifs with h
  · obtain ⟨hm, hu⟩ := h
    obtain ⟨hm_lt, hm_eq⟩ := idxOfTy_spec hm
    obtain ⟨hu_lt, hu_eq⟩ := idxOfTy_spec hu
    refine .lam (by simp [hgi]) ?_
    refine hasTypeRS1_eInjSumListS tys _ hu_lt hinh ?_
    rw [hu_eq]
    have hex := hasTypeRS1_eExtractSumListS tys _ hm_lt hinh
      (Γ.extend 0 (safeTy (tySumList tys)))
    have happ : HasTypeRS1 (Γ.extend 0 (safeTy (tySumList tys)))
        (.app (eExtractSumListS tys _ hm_lt) (.var 0))
        (.ground (safeTy (.mu P))) := by
      simpa [hm_eq] using HasTypeRSExt.app hex (.var (by simp) (by simp [hgi]))
    exact .destrS happ
  · exact .lam (by simp [hgi]) (hasTypeRS1_eDefaultS hgi _)

/-- Exact semantics of `eGrdDestr tys P`. -/
theorem evalVal_eGrdDestr (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (P : PolyF) {e : Expr} {ρ : ValEnv} {v : ValTree}
    (hm : NormTy.mu P ∈ tys) (hu : P.applyNorm (.mu P) ∈ tys)
    (hv : v.HasType (P.applyNorm (.mu P)))
    (he : EvalVal e ρ (encVal tys (.constr P v))) :
    EvalVal (.app (eGrdDestr tys P) e) ρ (encVal tys v) := by
  have hcond : NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys := ⟨hm, hu⟩
  unfold eGrdDestr; rw [dite_eq_left hcond]
  obtain ⟨hm_lt, _⟩ := idxOfTy_spec hm
  obtain ⟨hu_lt, _⟩ := idxOfTy_spec hu
  refine .app he ?_
  have hv0 : EvalVal (.var 0) (ρ.extend 0 (encVal tys (.constr P v)))
      (valSumList tys (idxOfTy tys (.mu P)) (.constr P v)) :=
    .var (by simp [encVal])
  have hex := evalVal_eExtractSumListS tys (idxOfTy tys (.mu P)) hm_lt hinh hv0
  have htyv : v.tyOf = P.applyNorm (.mu P) := ValTree.tyOf_eq_of_hasType hv
  simpa [encVal, htyv] using evalVal_eInjSumListS tys _ hu_lt (.destrS hex)

/-! ### Safe Lists (`eNilS`, `eConsS`, `eTailS`) and Clocked `eLookup` (Figure `fig:lookup`) -/

/-- `tyList α` is inhabited whenever `α` is inhabited. -/
theorem isInhabited_tyList {α : NormTy} (h : α.isInhabited = true) :
    (tyList α).isInhabited = true := by
  change ((true || (true && false)) && (true && (α.isInhabited && true))) = true
  simp [h]

/-- Safe empty list `[] : safeTy (tyList α)`. -/
@[expose] def eNilS (α : NormTy) : Expr :=
  .constrS (polyList α) (.inj true .unit (.prod α (tyList α)) eUnitS)

/-- Typing of `eNilS α`. -/
theorem hasTypeRS1_eNilS {α : NormTy} (h : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eNilS α) (.ground (safeTy (tyList α))) := by
  have hl := isInhabited_tyList h
  exact .constrS hl (hasTypeRS1_injS (b := true) rfl
    (by simp [NormTy.isInhabited, h, hl]) (hasTypeRS1_eUnitS Γ))

/-- Semantics of `eNilS α`. -/
theorem evalVal_eNilS (α : NormTy) (ρ : ValEnv) : EvalVal (eNilS α) ρ (ValTree.ofList α []) :=
  .constrS (.inj (evalVal_eUnitS ρ))

/-- Safe cons `eConsS α hd tl : safeTy (tyList α)`. -/
@[expose] def eConsS (α : NormTy) (hd tl : Expr) : Expr :=
  .constrS (polyList α) (.inj false .unit (.prod α (tyList α)) (.pair hd tl))

/-- Typing of `eConsS α hd tl`. -/
theorem hasTypeRS1_eConsS {α : NormTy} (h : α.isInhabited = true)
    {Γ : Ctx RTy} {hd tl : Expr}
    (hhd : HasTypeRS1 Γ hd (.ground (safeTy α)))
    (htl : HasTypeRS1 Γ tl (.ground (safeTy (tyList α)))) :
    HasTypeRS1 Γ (eConsS α hd tl) (.ground (safeTy (tyList α))) := by
  have hl := isInhabited_tyList h
  exact .constrS hl (hasTypeRS1_injS (b := false) rfl
    (by simp [NormTy.isInhabited, h, hl]) (.pair hhd htl))

/-- Semantics of `eConsS α hd tl`. -/
theorem evalVal_eConsS {α : NormTy} {hd tl : Expr} {ρ : ValEnv} {v : ValTree} {vs : List ValTree}
    (hv : v.HasType α) (hvs : ∀ u ∈ vs, u.HasType α)
    (hhd : EvalVal hd ρ v) (htl : EvalVal tl ρ (ValTree.ofList α vs)) :
    EvalVal (eConsS α hd tl) ρ (ValTree.ofList α (v :: vs)) := by
  have hty_vs : (ValTree.ofList α vs).HasType (tyList α) := hasType_ofList hvs
  have hp := EvalVal.pair hhd htl
  rw [ValTree.tyOf_eq_of_hasType hv, ValTree.tyOf_eq_of_hasType hty_vs] at hp
  exact .constrS (.inj hp)

/-- Closed safe tail `eTailS α : safeTy (tyList α) → safeTy (tyList α)`. -/
@[expose] def eTailS (α : NormTy) : Expr :=
  .lam 0 (.case (.destrS (polyList α) (.var 0)) 1 (eNilS α) 2 (.proj false (.var 2)))

/-- Typing of `eTailS α`. -/
theorem hasTypeRS1_eTailS {α : NormTy} (h : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eTailS α) (.arrow (safeTy (tyList α)) (safeTy (tyList α))) := by
  have hl := isInhabited_tyList h
  refine .lam (by simp [hl]) ?_
  have hd : HasTypeRS1 (Γ.extend 0 (safeTy (tyList α)))
      (.destrS (polyList α) (.var 0))
      (.ground (.sum (safeTy .unit) (.prod (safeTy α) (safeTy (tyList α))))) :=
    HasTypeRSExt.destrS (I := primNone) (P := polyList α)
      (.var (γ := .safeMu (polyList α)) (by simp [tyList_eq_mu, safeTy_mu])
        (by simpa [tyList_eq_mu, safeTy_mu] using
          (show (safeTy (tyList α)).isInhabited = true by simp [hl])))
  refine .case (Or.inr (by simp)) hd (hasTypeRS1_eNilS h _) ?_
  exact .proj (b := false)
    (.var (γ := .prod (safeTy α) (safeTy (tyList α))) (by simp) (by simp [h, hl]))

/-- Exact semantics of `eTailS α` on a non-empty list `v :: vs`. -/
theorem evalVal_eTailS_cons {α : NormTy} {e : Expr} {ρ : ValEnv} {v : ValTree} {vs : List ValTree}
    (he : EvalVal e ρ (ValTree.ofList α (v :: vs))) :
    EvalVal (.app (eTailS α) e) ρ (ValTree.ofList α vs) := by
  refine .app he ?_
  refine .case (b := false) (.destrS (EvalVal.var (v := ValTree.ofList α (v :: vs)) (by simp))) ?_
  exact .proj (b := false) (EvalVal.var (v := .pair α (tyList α) v (ValTree.ofList α vs)) (by simp))

/-- Association-list entry type `tyFin V × Grd` and list type `Alist = tyList (tyFin V × Grd)`. -/
@[expose] def tyAlistEntry (V : ℕ) (Grd : NormTy) : NormTy := .prod (tyFin V) Grd

/-- Association-list ground type `Alist = tyList (tyFin V × Grd)` (`ms.tex:2202`). -/
@[expose] def tyAlist (V : ℕ) (Grd : NormTy) : NormTy := tyList (tyAlistEntry V Grd)

/-- Accumulator ground type `(tyBool × Grd) × Alist` for clocked `eLookup`. -/
@[expose] def tyLookupAcc (V : ℕ) (Grd : NormTy) : NormTy :=
  .prod (.prod tyBool Grd) (tyAlist V Grd)

/-- Clocked association-list lookup `eLookup V Grd` (Figure `fig:lookup`, `ms.tex:2216-2236`):
given `(n : tyNat, (k : safeTy (tyFin V), as : safeTy (tyAlist V Grd)))`, returns the value
bound to `k` in `as` whenever `as.length ≤ n`. -/
@[expose] def eLookup (V : ℕ) (Grd : NormTy) : Expr :=
  .lam 0
    (.proj false (.proj true
      (.fold polyNat (tyLookupAcc V Grd)
        (.lam 1
          (.case (.var 1)
            2 (.pair (.pair (eBoolS false) (eDefaultS Grd)) (.proj false (.proj false (.var 0))))
            3 (.case (.proj true (.proj true (.var 3)))
                4 (.var 3)
                5 (.case (.destrS (polyList (tyAlistEntry V Grd)) (.proj false (.var 3)))
                    6 (.var 3)
                    7 (.case (.app (eEqFinS V)
                          (.pair (.proj true (.proj false (.var 0)))
                                 (.proj true (.proj true (.var 7)))))
                        8 (.pair (.pair (eBoolS true) (.proj false (.proj true (.var 7))))
                            (.proj false (.var 7)))
                        9 (.pair (.pair (eBoolS false) (eDefaultS Grd))
                            (.proj false (.var 7))))))))
        (.proj true (.var 0)))))

/-- Typing of `eLookup V Grd`. -/
theorem hasTypeRS1_eLookup (V : ℕ) {Grd : NormTy} (hG : Grd.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eLookup V Grd)
      (.arrow (.prod (.normMu polyNat)
        (.prod (safeTy (tyFin V)) (safeTy (tyAlist V Grd)))) (safeTy Grd)) := by
  have hE : (tyAlistEntry V Grd).isInhabited = true := by
    simp [tyAlistEntry, NormTy.isInhabited, hG]
  have hA : (tyAlist V Grd).isInhabited = true := isInhabited_tyList hE
  have hAcc : (tyLookupAcc V Grd).isInhabited = true := by
    simp [tyLookupAcc, NormTy.isInhabited, hG, hA]
  have hDom : (RTy.prod (.normMu polyNat)
      (.prod (safeTy (tyFin V)) (safeTy (tyAlist V Grd)))).isInhabited = true := by
    simp [hA, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom
    (.proj (b := false) (γ₁ := safeTy tyBool) (γ₂ := safeTy Grd)
      (.proj (b := true) (γ₁ := .prod (safeTy tyBool) (safeTy Grd))
        (γ₂ := safeTy (tyAlist V Grd)) ?_))
  have hacc_eq : RTy.prod (.prod (safeTy tyBool) (safeTy Grd)) (safeTy (tyAlist V Grd)) =
      (RTy.ofNorm (tyLookupAcc V Grd)).toSafe := rfl
  rw [hacc_eq]
  conv => arg 3; arg 2; rw [← RTy.toNorm_ofNorm (tyLookupAcc V Grd)]
  refine HasTypeRSExt.fold (I := primNone) (P := polyNat)
    (γ := RTy.ofNorm (tyLookupAcc V Grd)) isInhabited_tyNat ?_
    (.proj (b := true) (γ₁ := .normMu polyNat)
      (γ₂ := .prod (safeTy (tyFin V)) (safeTy (tyAlist V Grd)))
      (.var (Ctx.lookup_extend_self _ _ _) hDom))
  have hStepDom : (polyNat.applyRTy (safeTy (tyLookupAcc V Grd))).isInhabited = true := by
    simp [polyNat_applyRTy, hAcc]
  refine .lam hStepDom ?_
  refine .case (Or.inr (by simp))
    (.var (γ := .sum .normUnit (safeTy (tyLookupAcc V Grd)))
      (by simp [polyNat_applyRTy]) hStepDom) ?_ ?_
  · exact .pair (.pair (hasTypeRS1_eBoolS false _) (hasTypeRS1_eDefaultS hG _))
      (.proj (b := false) (.proj (b := false)
        (.var (by simp [tyAlist, tyList_eq_mu, safeTy_mu]) hDom)))
  · have hv3 : ∀ Γ', Γ'.lookup 3 = some (safeTy (tyLookupAcc V Grd)) →
        HasTypeRS1 Γ' (.var 3) (.ground (.prod (.prod (safeTy tyBool) (safeTy Grd))
          (.safeMu (polyList (tyAlistEntry V Grd))))) := fun _ hlu ↦
      .var (by simpa [tyLookupAcc, tyAlist, tyList_eq_mu, safeTy_prod, safeTy_mu] using hlu)
        (by simp [hG, show (RTy.safeMu (polyList (tyAlistEntry V Grd))).isInhabited = true from hA])
    refine .case (Or.inr (by simp))
      (.proj (b := true) (.proj (b := true) (hv3 _ (by simp))))
      (.var (by simp) (by simp [hAcc])) ?_
    refine .case (Or.inr (by simp))
      (.destrS (P := polyList (tyAlistEntry V Grd)) (.proj (b := false) (hv3 _ (by simp))))
      (.var (by simp) (by simp [hAcc])) ?_
    have hv7 : ∀ Γ', Γ'.lookup 7 = some (.prod (safeTy (tyAlistEntry V Grd))
          (safeTy (tyAlist V Grd))) →
        HasTypeRS1 Γ' (.var 7) (.ground (.prod (.prod (safeTy (tyFin V)) (safeTy Grd))
          (safeTy (tyAlist V Grd)))) := fun _ hlu ↦
      .var (by simpa [tyAlistEntry, safeTy_prod] using hlu) (by simp [hG, hA])
    refine .case (Or.inr (by simp))
      (.app (hasTypeRS1_eEqFinS V _)
        (.pair (.proj (b := true) (.proj (b := false) (.var (by simp) hDom)))
          (.proj (b := true) (.proj (b := true)
            (hv7 _ (by simp [tyAlist, tyList_eq_mu, safeTy_mu])))))) ?_ ?_
    · exact .pair (.pair (hasTypeRS1_eBoolS true _)
        (.proj (b := false) (.proj (b := true)
          (hv7 _ (by simp [tyAlist, tyList_eq_mu, safeTy_mu])))))
        (.proj (b := false) (hv7 _ (by simp [tyAlist, tyList_eq_mu, safeTy_mu])))
    · exact .pair (.pair (hasTypeRS1_eBoolS false _) (hasTypeRS1_eDefaultS hG _))
        (.proj (b := false) (hv7 _ (by simp [tyAlist, tyList_eq_mu, safeTy_mu])))

/-- Functional lookup specification on decoded association lists `List (ℕ × ValTree)`. -/
private def alistStep (k : ℕ) (d : ValTree) :
    ℕ → List (ℕ × ValTree) → (Bool × ValTree) × List (ℕ × ValTree)
  | 0, as => ((false, d), as)
  | n + 1, as =>
    match alistStep k d n as with
    | ((true, res), rem) => ((true, res), rem)
    | ((false, res), []) => ((false, res), [])
    | ((false, _), (k', v') :: rest) =>
      if k = k' then ((true, v'), rest) else ((false, d), rest)

private theorem alistStep_eq_some {k : ℕ} {d : ValTree} :
    ∀ {n : ℕ} {as : List (ℕ × ValTree)} {v : ValTree},
      as.length ≤ n → (as.find? (fun p ↦ p.1 == k)).map Prod.snd = some v →
      (alistStep k d n as).1 = (true, v) := by
  have hstep_adv : ∀ (n : ℕ) (k' : ℕ) (v' : ValTree) (rest : List (ℕ × ValTree)),
      alistStep k d (n + 1) ((k', v') :: rest) =
        if k = k' then ((true, v'), rest) else alistStep k d n rest := by
    intro n k' v' rest
    induction n with
    | zero => simp [alistStep]
    | succ m ih =>
      simp only [alistStep] at ih ⊢
      rw [ih]
      split_ifs <;> rfl
  intro n
  induction n with
  | zero =>
    intro as v hlen hfind
    have : as = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this; simp at hfind
  | succ n ih =>
    intro as v hlen hfind
    cases as with
    | nil => simp at hfind
    | cons p rest =>
      rw [hstep_adv]
      simp only [List.find?_cons] at hfind
      by_cases hpk : p.1 = k
      · have hkp : k = p.1 := hpk.symm
        simp only [hpk, beq_self_eq_true, Option.map_some, Option.some.injEq] at hfind
        simp [hkp, hfind]
      · have hkp : k ≠ p.1 := fun h ↦ hpk h.symm
        have hbeq : (p.1 == k) = false := beq_false_of_ne hpk
        rw [hbeq] at hfind
        simp only [hkp, ↓reduceIte]
        exact ih (Nat.le_of_succ_le_succ hlen) hfind

/-- Helper encoding a decoded association list `List (ℕ × ValTree)` into `ValTree` of `tyAlist`. -/
@[expose] def encAlist (V : ℕ) (Grd : NormTy) (as : List (ℕ × ValTree)) : ValTree :=
  ValTree.ofList (tyAlistEntry V Grd)
    (as.map fun p ↦ .pair (tyFin V) Grd (valFin V p.1) p.2)

/-- Exact `EvalVal` semantics of `eLookup V Grd`: if every entry in `as` has key `≤ V` and value
of type `Grd`, `as.length ≤ n`, `k ≤ V`, and `as.find? (·.1 == k) = some (_, v)`, then `eLookup`
evaluates to `v`. -/
theorem evalVal_eLookup (V : ℕ) {Grd : NormTy} (hG : Grd.isInhabited = true)
    {e : Expr} {ρ : ValEnv} {n k : ℕ} {as : List (ℕ × ValTree)} {v : ValTree}
    (hk : k ≤ V)
    (has : ∀ p ∈ as, p.1 ≤ V ∧ p.2.HasType Grd)
    (hlen : as.length ≤ n)
    (hfind : (as.find? (fun p ↦ p.1 == k)).map Prod.snd = some v)
    (he : EvalVal e ρ (.pair tyNat (.prod (tyFin V) (tyAlist V Grd))
      (ValTree.ofNat n) (.pair (tyFin V) (tyAlist V Grd) (valFin V k) (encAlist V Grd as)))) :
    EvalVal (.app (eLookup V Grd) e) ρ v := by
  let argV : ValTree := .pair tyNat (.prod (tyFin V) (tyAlist V Grd))
    (ValTree.ofNat n) (.pair (tyFin V) (tyAlist V Grd) (valFin V k) (encAlist V Grd as))
  set ρ₀ := ρ.extend 0 argV
  have henc_ty : ∀ l : List (ℕ × ValTree), (∀ p ∈ l, p.1 ≤ V ∧ p.2.HasType Grd) →
      (encAlist V Grd l).HasType (tyAlist V Grd) := fun l hl ↦
    hasType_ofList fun u hu ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      exact .pair (hasType_valFin V p.1) (hl p hp).2
  have hstep_inv : ∀ m : ℕ,
      let st := alistStep k (defaultValS Grd) m as
      (∀ p ∈ st.2, p.1 ≤ V ∧ p.2.HasType Grd) ∧
      st.1.2.HasType Grd ∧
      EvalValFold polyNat (tyLookupAcc V Grd) 1
        (.case (.var 1)
          2 (.pair (.pair (eBoolS false) (eDefaultS Grd)) (.proj false (.proj false (.var 0))))
          3 (.case (.proj true (.proj true (.var 3)))
              4 (.var 3)
              5 (.case (.destrS (polyList (tyAlistEntry V Grd)) (.proj false (.var 3)))
                  6 (.var 3)
                  7 (.case (.app (eEqFinS V)
                        (.pair (.proj true (.proj false (.var 0)))
                               (.proj true (.proj true (.var 7)))))
                      8 (.pair (.pair (eBoolS true) (.proj false (.proj true (.var 7))))
                          (.proj false (.var 7)))
                      9 (.pair (.pair (eBoolS false) (eDefaultS Grd))
                          (.proj false (.var 7)))))))
        ρ₀ (ValTree.ofNat m)
        (.pair (.prod tyBool Grd) (tyAlist V Grd)
          (.pair tyBool Grd (ValTree.ofBool st.1.1) st.1.2)
          (encAlist V Grd st.2)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨has, hasType_defaultValS hG, .constr (.sum (b := true) .const)
        (.case (b := true) (EvalVal.var (v := .inj true
          ((PolyF.const .unit).applyNorm (tyLookupAcc V Grd))
          (PolyF.id.applyNorm (tyLookupAcc V Grd)) .unit) (by simp)) ?_)⟩
      have hpair1 : ∀ ρ', EvalVal (.pair (eBoolS false) (eDefaultS Grd)) ρ'
          (.pair tyBool Grd (ValTree.ofBool false) (defaultValS Grd)) := fun ρ' ↦ by
        simpa [show (ValTree.ofBool false).tyOf = tyBool from rfl,
          ValTree.tyOf_eq_of_hasType (hasType_defaultValS hG)] using
          EvalVal.pair (evalVal_eBoolS false ρ') (evalVal_eDefaultS hG ρ')
      have hp2 : ∀ ρ', ρ'.lookup 0 = some argV →
          EvalVal (.pair (.pair (eBoolS false) (eDefaultS Grd)) (.proj false (.proj false (.var
            0))))
            ρ' (.pair (.prod tyBool Grd) (tyAlist V Grd)
              (.pair tyBool Grd (ValTree.ofBool false) (defaultValS Grd)) (encAlist V Grd as)) :=
        fun ρ' h0 ↦ by
          have hp := EvalVal.pair (hpair1 ρ') (.proj (b := false) (.proj (b := false) (.var h0)))
          simpa [ValTree.tyOf_eq_of_hasType (henc_ty as has)] using hp
      exact hp2 _ (by simp [ρ₀])
    | succ m ihm =>
      obtain ⟨hrem_ok, hres_ty, hfold_m⟩ := ihm
      set st := alistStep k (defaultValS Grd) m as
      rcases hst_eq : st with ⟨⟨b, r⟩, rem⟩
      rw [hst_eq] at hrem_ok hres_ty hfold_m
      let curV : ValTree := .pair (.prod tyBool Grd) (tyAlist V Grd)
        (.pair tyBool Grd (ValTree.ofBool b) r) (encAlist V Grd rem)
      have hst_val : ∀ ρ', ρ'.lookup 3 = some curV → EvalVal (.var 3) ρ' curV := fun _ h ↦ .var h
      have hvar1 : EvalVal (.var 1) (ρ₀.extend 1 (.inj false
          ((PolyF.const .unit).applyNorm (tyLookupAcc V Grd))
          (PolyF.id.applyNorm (tyLookupAcc V Grd)) curV))
          (.inj false ((PolyF.const .unit).applyNorm (tyLookupAcc V Grd))
            (PolyF.id.applyNorm (tyLookupAcc V Grd)) curV) := .var (by simp [curV])
      have hbool_ev : ∀ {ρ' : ValEnv}, ρ'.lookup 3 = some curV →
          EvalVal (.proj true (.proj true (.var 3))) ρ' (.inj b .unit .unit .unit) :=
        fun h3 ↦ by simpa [ValTree.ofBool_eq] using EvalVal.proj (b := true) (.proj (b := true)
          (.var h3))
      cases b with
      | true =>
        have hnxt : alistStep k (defaultValS Grd) (m + 1) as = ((true, r), rem) := by
          unfold alistStep; rw [show alistStep k (defaultValS Grd) m as = _ from hst_eq]
        rw [hnxt]
        exact ⟨hrem_ok, hres_ty, .constr (.sum (b := false) (.id hfold_m))
          (.case (b := false) hvar1 (.case (b := true) (hbool_ev (by simp)) (hst_val _ (by simp))))⟩
      | false =>
        cases rem with
        | nil =>
          have hnxt : alistStep k (defaultValS Grd) (m + 1) as = ((false, r), []) := by
            unfold alistStep; rw [show alistStep k (defaultValS Grd) m as = _ from hst_eq]
          rw [hnxt]
          exact ⟨hrem_ok, hres_ty, .constr (.sum (b := false) (.id hfold_m))
            (.case (b := false) hvar1 (.case (b := false) (hbool_ev (by simp))
              (.case (b := true) (.destrS (EvalVal.proj (b := false) (hst_val _ (by simp))))
                (hst_val _ (by simp)))))⟩
        | cons p rest =>
          rcases p with ⟨k', v'⟩
          have hp_ok := hrem_ok (k', v') List.mem_cons_self
          have hrest_ok : ∀ q ∈ rest, q.1 ≤ V ∧ q.2.HasType Grd :=
            fun q hq ↦ hrem_ok q (List.mem_cons_of_mem _ hq)
          have hnxt : alistStep k (defaultValS Grd) (m + 1) as =
              if k = k' then ((true, v'), rest) else ((false, defaultValS Grd), rest) := by
            unfold alistStep; rw [show alistStep k (defaultValS Grd) m as = _ from hst_eq]
          rw [hnxt]
          let hdV : ValTree := .pair (tyAlistEntry V Grd) (tyAlist V Grd)
            (.pair (tyFin V) Grd (valFin V k') v') (encAlist V Grd rest)
          have hpair_ev : ∀ ρ' : ValEnv, ρ'.lookup 0 = some argV → ρ'.lookup 7 = some hdV →
              EvalVal (.pair (.proj true (.proj false (.var 0))) (.proj true (.proj true (.var 7))))
                ρ' (.pair (tyFin V) (tyFin V) (valFin V k) (valFin V k')) := fun ρ' h0 h7 ↦ by
            have hp := EvalVal.pair (.proj (b := true) (.proj (b := false) (EvalVal.var h0)))
              (.proj (b := true) (.proj (b := true) (EvalVal.var h7)))
            simpa [ValTree.tyOf_eq_of_hasType (hasType_valFin V k),
              ValTree.tyOf_eq_of_hasType (hasType_valFin V k')] using hp
          have hty_r : (encAlist V Grd rest).tyOf = tyAlist V Grd :=
            ValTree.tyOf_eq_of_hasType (henc_ty rest hrest_ok)
          have hrem_f : ∀ ρ', ρ'.lookup 7 = some hdV →
              EvalVal (.proj false (.var 7)) ρ' (encAlist V Grd rest) := fun _ h7 ↦
            .proj (b := false) (EvalVal.var h7)
          have hpair_res : ∀ (b' : Bool) (e' : Expr) (val' : ValTree), val'.HasType Grd →
              ∀ ρ', EvalVal e' ρ' val' → ρ'.lookup 7 = some hdV →
              EvalVal (.pair (.pair (eBoolS b') e') (.proj false (.var 7))) ρ'
                (.pair (.prod tyBool Grd) (tyAlist V Grd)
                  (.pair tyBool Grd (ValTree.ofBool b') val') (encAlist V Grd rest)) :=
            fun b' e' val' hval' ρ' he' h7 ↦ by
              have hp1 := EvalVal.pair (evalVal_eBoolS b' ρ') he'
              rw [show (ValTree.ofBool b').tyOf = tyBool from rfl,
                ValTree.tyOf_eq_of_hasType hval'] at hp1
              have hp2 := EvalVal.pair hp1 (hrem_f ρ' h7); rwa [hty_r] at hp2
          by_cases hkk : k = k'
          · simp only [hkk, ↓reduceIte]
            refine ⟨hrest_ok, hp_ok.2, .constr (.sum (b := false) (.id hfold_m))
              (.case (b := false) hvar1 (.case (b := false) (hbool_ev (by simp))
              (.case (b := false) (.destrS (EvalVal.proj (b := false) (hst_val _ (by simp))))
              (.case (b := true) (by
                  simpa [hkk, ValTree.ofBool_eq] using
                    evalVal_eEqFinS V hk hp_ok.1 (hpair_ev _ (by simp [ρ₀])
                      (by simp [hdV, tyAlist, encAlist])))
                (hpair_res true _ v' hp_ok.2 _
                  (.proj (b := false) (.proj (b := true)
                    (EvalVal.var (v := hdV) (by simp [hdV, tyAlist, encAlist]))))
                  (by simp [hdV, tyAlist, encAlist]))))))⟩
          · simp only [hkk, ↓reduceIte]
            refine ⟨hrest_ok, hasType_defaultValS hG, .constr (.sum (b := false) (.id hfold_m))
              (.case (b := false) hvar1 (.case (b := false) (hbool_ev (by simp))
              (.case (b := false) (.destrS (EvalVal.proj (b := false) (hst_val _ (by simp))))
              (.case (b := false) (by
                  simpa [hkk, ValTree.ofBool_eq] using
                    evalVal_eEqFinS V hk hp_ok.1 (hpair_ev _ (by simp [ρ₀])
                      (by simp [hdV, tyAlist, encAlist])))
                (hpair_res false _ (defaultValS Grd) (hasType_defaultValS hG) _
                  (evalVal_eDefaultS hG _) (by simp [hdV, tyAlist, encAlist]))))))⟩
  obtain ⟨_, _, hfold_n⟩ := hstep_inv n
  have hres_snd := congrArg Prod.snd (alistStep_eq_some (d := defaultValS Grd) hlen hfind)
  refine .app he ?_
  have hn_ev : EvalVal (.proj true (.var 0)) ρ₀ (ValTree.ofNat n) :=
    .proj (b := true) (EvalVal.var (v := argV) (by simp [ρ₀]))
  simpa [ρ₀, argV, hres_snd] using
    EvalVal.proj (b := false) (EvalVal.proj (b := true) (EvalVal.fold hn_ev hfold_n))

/-- `eUnitS` has sequential folds. -/
@[simp] theorem seq_eUnitS : eUnitS.eraseRS1.allFoldsSequential = true := rfl
/-- `eBoolS b` has sequential folds. -/
@[simp] theorem seq_eBoolS (b : Bool) : (eBoolS b).eraseRS1.allFoldsSequential = true := by
  cases b <;> rfl
/-- `eNilS α` is closed. -/
@[simp] theorem fv_eNilS (α : NormTy) : (eNilS α).fv = ∅ := rfl
/-- `eNilS α` has sequential folds. -/
@[simp] theorem seq_eNilS (α : NormTy) : (eNilS α).eraseRS1.allFoldsSequential = true := rfl
/-- Free variables of `eConsS`. -/
@[simp] theorem fv_eConsS (α : NormTy) (h t : Expr) : (eConsS α h t).fv = h.fv ∪ t.fv := rfl
/-- Sequentiality of `eConsS`. -/
@[simp] theorem seq_eConsS_eq (α : NormTy) (h t : Expr) :
    (eConsS α h t).eraseRS1.allFoldsSequential =
      (h.eraseRS1.allFoldsSequential && t.eraseRS1.allFoldsSequential) := rfl
/-- Semantic equation for `safeTy`. -/
theorem safeTy_eq (γ : NormTy) : safeTy γ = (RTy.ofNorm γ).toSafe := rfl
/-- Semantic equation for `tyAlistEntry`. -/
theorem tyAlistEntry_eq (V : ℕ) (Grd : NormTy) : tyAlistEntry V Grd = .prod (tyFin V) Grd := rfl
/-- Semantic equation for `idxOfTy`. -/
theorem idxOfTy_eq (tys : List NormTy) (t : NormTy) : idxOfTy tys t = (tys.idxOf? t).getD 0 := rfl
/-- Semantic equation for `encVal`. -/
theorem encVal_eq (tys : List NormTy) (v : ValTree) :
    encVal tys v = valSumList tys (idxOfTy tys v.tyOf) v := rfl
/-- Semantic equation for `encAlist`. -/
theorem encAlist_eq (V : ℕ) (Grd : NormTy) (as : List (ℕ × ValTree)) :
    encAlist V Grd as = ValTree.ofList (tyAlistEntry V Grd)
      (as.map fun p ↦ .pair (tyFin V) Grd (valFin V p.1) p.2) := rfl
/-- Positive branch of `eGrdInj`. -/
theorem eGrdInj_pos (tys : List NormTy) (b : Bool) (t₁ t₂ : NormTy)
    (h : t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys) :
    eGrdInj tys b t₁ t₂ = .lam 0 (eInjSumListS tys (idxOfTy tys (.sum t₁ t₂))
      (.inj b t₁ t₂ (.app (eExtractSumListS tys (idxOfTy tys (if b then t₁ else t₂))
        (idxOfTy_spec h.2.2.2).1) (.var 0)))) :=
  dite_eq_left h
/-- Negative branch of `eGrdInj`. -/
theorem eGrdInj_neg (tys : List NormTy) (b : Bool) (t₁ t₂ : NormTy)
    (h : ¬(t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys)) :
    eGrdInj tys b t₁ t₂ = .lam 0 (eDefaultS (tySumList tys)) :=
  dite_eq_right h
/-- Positive branch of `eGrdConstr`. -/
theorem eGrdConstr_pos (tys : List NormTy) (P : PolyF)
    (h : (NormTy.mu P).isInhabited = true ∧ NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys) :
    eGrdConstr tys P = .lam 0 (eInjSumListS tys (idxOfTy tys (.mu P))
      (.constrS P (.app (eExtractSumListS tys (idxOfTy tys (P.applyNorm (.mu P)))
        (idxOfTy_spec h.2.2).1) (.var 0)))) :=
  dite_eq_left h
/-- Negative branch of `eGrdConstr`. -/
theorem eGrdConstr_neg (tys : List NormTy) (P : PolyF)
    (h : ¬((NormTy.mu P).isInhabited = true ∧ NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys)) :
    eGrdConstr tys P = .lam 0 (eDefaultS (tySumList tys)) :=
  dite_eq_right h

end Papers.arxiv_2205_10348
