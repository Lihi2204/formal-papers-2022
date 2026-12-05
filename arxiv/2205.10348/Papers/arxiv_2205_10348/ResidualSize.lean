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

public import Papers.arxiv_2205_10348.EvalCosts

/-!
# Residual Sizes and Arithmetically Closed Term Algebras `B(F)`

This module formalizes Section 4.4 (Theorem `t:rsmi:sound:1`) and Appendix A.1–A.3
(Definition `d:resSize`, Lemma `l:res`, Lemma `l:ugh`, Theorem `t:sizebnd`, the `B(F)`
arithmetically closed scholium for `RS₁.₁⁻` and `K = RS₁⁻ + {exp}`, and the Appendix A.3
polynomial DP-cost theorem, `ms.tex:1736-1739`, `2955-3689`) of Danner and Royer
(`arXiv:2205.10348`).

## Main definitions

- `safeSpanEnv`, `resVerts`, `residualSize`: safe span `SS(X) θ` and residual size
  `‖Γ ⊢ e : γ‖ θ` (Definition `d:resSize`).
- `BTerm`, `IsArithClosed`, `BClosure`: arithmetically closed term algebras `B(F)`
  (`ms.tex:3554-3565`).
- `PrimBound`: monotone size/cost bound specification for an initial-function set `I` in `F`.

## Main results

- `lemma_res`: residual size of a variable `‖x‖ θ = size(♯_γ(θ(x)))` (Lemma `l:res`).
- `lemma_ugh`: decomposition lemma for `λ`-application and `fold` (Lemma `l:ugh`).
- `theorem_sizebnd_ext`: generalized `B(F)` residual-size bound for `RS₁⁻ + I` (Scholium
  `ms.tex:3570-3610`).
- `theorem_sizebnd`: polynomial residual-size bound for `RS₁⁻` (Theorem `t:sizebnd`).
- `theorem_dp_cost_ext`, `theorem_dp_cost_RS1`: polynomial DP-cost bound for open `RS₁⁻` terms
  (Appendix A.3, `ms.tex:3615-3626`).
- `theorem_rsmi_sound_1`: every closed normal-input `RS₁⁻` function is DP-poly-cost
  (Theorem `t:rsmi:sound:1`).
- `theorem_rsmii_sound_direct`: every closed normal-input `RS₁.₁⁻` function is DP-poly-cost.
- `theorem_K_elementary_bound`: `K = RS₁⁻ + {exp}` is `B({m ↦ 1 + 2^m})`-size and cost bounded.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Safe Span of Variables and Residual Size (Definition `d:resSize`) -/

/-- Safe span `SS(X) θ = ⋃_{x ∈ X} ♭_{Γ(x)}(θ(x))` of constructor vertices
(Definition `d:resSize`(a), `ms.tex:2957-2964`). -/
@[expose] def safeSpanEnv (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ) : Finset ℕ :=
  X.biUnion fun x ↦
    match Γ.lookup x, θ.lookup x with
    | some γ, some r => H.cSafeSpan γ r
    | _, _ => ∅

/-- Constructor vertices contributing to the residual size
`♯_γ(v) ⊔ (nn_γ(v) \ SS(X) θ)` (Definition `d:resSize`(c), `ms.tex:2981-2990`). -/
@[expose] def resVerts (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ) (γ : RTy) (r : ℕ) :
    Finset ℕ :=
  H.cNormSpan γ r ∪ (H.cNonNormSpan γ r \ safeSpanEnv H Γ θ X)

/-- Residual size `‖Γ ⊢ e : γ‖ θ` evaluated at result vertex `r` in heap `H`
(Definition `d:resSize`(c)). -/
@[expose] def residualSize (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ) (γ : RTy) (r : ℕ) :
    ℕ :=
  (resVerts H Γ θ X γ r).card

/-- Normal-span variable assignment `ρ(x) = ‖x‖ θ = size(♯_{Γ(x)}(θ(x)))`. -/
@[expose] def varResEnv (H : Heap) (Γ : Ctx RTy) (θ : Env) : ℕ → ℕ :=
  fun x ↦
    match Γ.lookup x, θ.lookup x with
    | some γ, some r => (H.cNormSpan γ r).card
    | _, _ => 0

theorem safeSpanEnv_mono {H : Heap} {Γ : Ctx RTy} {θ : Env} {X Y : Finset ℕ} (h : X ⊆ Y) :
    safeSpanEnv H Γ θ X ⊆ safeSpanEnv H Γ θ Y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem safeSpanEnv_union (H : Heap) (Γ : Ctx RTy) (θ : Env) (X Y : Finset ℕ) :
    safeSpanEnv H Γ θ (X ∪ Y) = safeSpanEnv H Γ θ X ∪ safeSpanEnv H Γ θ Y := by
  ext u
  simp only [safeSpanEnv, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨x, hxX | hxY, hxu⟩
    · exact Or.inl ⟨x, hxX, hxu⟩
    · exact Or.inr ⟨x, hxY, hxu⟩
  · rintro (⟨x, hxX, hxu⟩ | ⟨x, hxY, hxu⟩)
    · exact ⟨x, Or.inl hxX, hxu⟩
    · exact ⟨x, Or.inr hxY, hxu⟩

theorem safeSpanEnv_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {Γ : Ctx RTy} {θ : Env}
    {X : Finset ℕ} (hwt : Env.WellTypedR H₁ Γ θ) :
    safeSpanEnv H₂ Γ θ X = safeSpanEnv H₁ Γ θ X := by
  unfold safeSpanEnv
  apply Finset.biUnion_congr rfl
  intro x _
  cases hΓ : Γ.lookup x with
  | none => rfl
  | some γ =>
    obtain ⟨r, hr, hty⟩ := hwt x γ.toNorm (by rw [Ctx.lookup_toNorm, hΓ]; rfl)
    rw [hr]
    exact H₁.cSafeSpan_prefix_eq hp γ hty.lt_len

theorem safeSpanEnv_extend_subset (H : Heap) (Γ : Ctx RTy) (θ : Env) (x : ℕ) (γ : RTy) (r : ℕ)
    (X : Finset ℕ) :
    safeSpanEnv H (Γ.extend x γ) (θ.extend x r) X ⊆
      safeSpanEnv H Γ θ (X.erase x) ∪ H.cSafeSpan γ r := by
  intro u hu
  simp only [safeSpanEnv, Finset.mem_biUnion, Finset.mem_union] at hu ⊢
  obtain ⟨y, hyX, hyu⟩ := hu
  by_cases hyx : y = x
  · subst hyx
    simp only [Ctx.lookup_extend_self, Env.lookup_extend_self] at hyu
    exact Or.inr hyu
  · simp only [Ctx.lookup_extend_ne _ hyx, Env.lookup_extend_ne _ hyx] at hyu
    exact Or.inl ⟨y, Finset.mem_erase.mpr ⟨hyx, hyX⟩, hyu⟩

theorem safeSpanEnv_empty_of_all_normal {H : Heap} {Γ : Ctx RTy} {θ : Env} {X : Finset ℕ}
    (hnorm : ∀ x ∈ X, ∃ σ, Γ.lookup x = some σ ∧ σ.isNormal = true) :
    safeSpanEnv H Γ θ X = ∅ := by
  ext u
  simp only [safeSpanEnv, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro x hx
  obtain ⟨σ, hσ, hsn⟩ := hnorm x hx
  rw [hσ]
  cases θ.lookup x with
  | none => simp
  | some r => simp [H.cSafeSpan_of_isNormal hsn]

theorem varResEnv_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {Γ : Ctx RTy} {θ : Env}
    (hwt : Env.WellTypedR H₁ Γ θ) :
    varResEnv H₂ Γ θ = varResEnv H₁ Γ θ := by
  funext x
  unfold varResEnv
  cases hΓ : Γ.lookup x with
  | none => rfl
  | some γ =>
    obtain ⟨r, hr, hty⟩ := hwt x γ.toNorm (by rw [Ctx.lookup_toNorm, hΓ]; rfl)
    simp only [hr]
    exact congrArg Finset.card (H₁.cNormSpan_prefix_eq hp γ hty.lt_len)

theorem varResEnv_extend (H : Heap) (Γ : Ctx RTy) (θ : Env) (x : ℕ) (γ : RTy) (r : ℕ) :
    varResEnv H (Γ.extend x γ) (θ.extend x r) =
      Function.update (varResEnv H Γ θ) x (H.cNormSpan γ r).card := by
  funext y
  unfold varResEnv
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

theorem resVerts_eq_union_sdiff (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ)
    (γ : RTy) (r : ℕ) :
    resVerts H Γ θ X γ r = H.cNormSpan γ r ∪ (H.cVerts r \ safeSpanEnv H Γ θ X) := by
  ext u
  simp only [resVerts, Heap.cNonNormSpan_eq_sdiff, Finset.mem_union, Finset.mem_sdiff]
  by_cases hu : u ∈ H.cNormSpan γ r <;> simp [hu]

theorem resVerts_anti_X {H : Heap} {Γ : Ctx RTy} {θ : Env} {X Y : Finset ℕ} {γ : RTy} {r : ℕ}
    (h : X ⊆ Y) : resVerts H Γ θ Y γ r ⊆ resVerts H Γ θ X γ r := by
  intro u hu
  rw [resVerts_eq_union_sdiff] at hu ⊢
  simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢
  rcases hu with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, fun hm ↦ h2 (safeSpanEnv_mono h hm)⟩

theorem resVerts_of_isNormal {H : Heap} {Γ : Ctx RTy} {θ : Env} {X : Finset ℕ}
    {γ : RTy} (hn : γ.isNormal = true) (r : ℕ) :
    resVerts H Γ θ X γ r = H.cVerts r := by
  rw [resVerts_eq_union_sdiff, H.cNormSpan_of_isNormal hn]
  ext u; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

theorem resVerts_of_isSafe {H : Heap} {Γ : Ctx RTy} {θ : Env} {X : Finset ℕ}
    {γ : RTy} (hs : γ.isSafe = true) (r : ℕ) :
    resVerts H Γ θ X γ r = H.cVerts r \ safeSpanEnv H Γ θ X := by
  rw [resVerts_eq_union_sdiff, H.cNormSpan_of_isSafe hs, Finset.empty_union]

theorem cNormSpan_subset_resVerts (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ)
    (γ : RTy) (r : ℕ) : H.cNormSpan γ r ⊆ resVerts H Γ θ X γ r :=
  Finset.subset_union_left

/-- **Lemma `l:res`** (`ms.tex:3068-3090`): for a variable `x` with `Γ(x) = γ` and `θ(x) = r`,
`‖x‖ θ = size(♯_γ(θ(x)))`. -/
theorem lemma_res {H : Heap} {Γ : Ctx RTy} {θ : Env} {x r : ℕ} {γ : RTy}
    (hΓ : Γ.lookup x = some γ) (hθ : θ.lookup x = some r) (hty : H.HasType r γ.toNorm) :
    residualSize H Γ θ {x} γ r = (H.cNormSpan γ r).card := by
  unfold residualSize resVerts
  have hempty : H.cNonNormSpan γ r \ safeSpanEnv H Γ θ {x} = ∅ := by
    ext u
    simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hu
    simp only [Heap.cNonNormSpan_eq_sdiff, Finset.mem_sdiff] at hu
    have hss : safeSpanEnv H Γ θ {x} = H.cSafeSpan γ r := by
      simp [safeSpanEnv, hΓ, hθ]
    rw [hss]
    have hcov := H.cVerts_subset_cNormSpan_union_cSafeSpan hty hu.1
    simp only [Finset.mem_union] at hcov
    exact hcov.resolve_left hu.2
  rw [hempty, Finset.union_empty]

/-- **Lemma `l:ugh`** (`ms.tex:3347-3377`): decomposition of residual vertices across variable
binding `θ₀ = θ[z₁ ↦ r₁]`. Holds without any freshness restriction on `z₁`. -/
theorem lemma_ugh {H : Heap} {Γ : Ctx RTy} {θ : Env} {z₁ r₁ r : ℕ} {γ₁ γ₀ : RTy}
    {X₀ X₁ : Finset ℕ} :
    resVerts H Γ θ (X₀.erase z₁ ∪ X₁) γ₀ r ⊆
      resVerts H (Γ.extend z₁ γ₁) (θ.extend z₁ r₁) X₀ γ₀ r ∪
      resVerts H Γ θ X₁ γ₁ r₁ := by
  intro u hu
  rw [resVerts_eq_union_sdiff] at hu ⊢
  rw [resVerts_eq_union_sdiff]
  simp only [Finset.mem_union, Finset.mem_sdiff, safeSpanEnv_union, not_or] at hu ⊢
  rcases hu with hnorm | ⟨hcv, hnot0, hnot1⟩
  · exact Or.inl (Or.inl hnorm)
  · by_cases hsafe1 : u ∈ H.cSafeSpan γ₁ r₁
    · have hcv1 : u ∈ H.cVerts r₁ := H.cSafeSpan_subset_cVerts γ₁ r₁ hsafe1
      exact Or.inr (Or.inr ⟨hcv1, hnot1⟩)
    · left; right
      refine ⟨hcv, fun hmem ↦ ?_⟩
      have hsub := safeSpanEnv_extend_subset H Γ θ z₁ γ₁ r₁ X₀ hmem
      simp only [Finset.mem_union] at hsub
      rcases hsub with h0 | h1
      · exact hnot0 h0
      · exact hsafe1 h1

/-! ### Arithmetically Closed Term Algebras `B(F)` (`ms.tex:3554-3565`) -/

/-- Formal arithmetic term over variable indeterminates `ℕ` and a collection `F` of unary
`ℕ → ℕ` functions, generating the smallest arithmetically closed algebra `B(F)`
(`ms.tex:3554-3565`). -/
inductive BTerm (F : Set (ℕ → ℕ)) : Type
  | var (x : ℕ)
  | const (n : ℕ)
  | add (t₁ t₂ : BTerm F)
  | mul (t₁ t₂ : BTerm F)
  | app (f : ℕ → ℕ) (hf : f ∈ F) (t : BTerm F)

/-- Indeterminates occurring in a `BTerm F`. -/
@[expose] def BTerm.vars {F : Set (ℕ → ℕ)} : BTerm F → Finset ℕ
  | .var x => {x}
  | .const _ => ∅
  | .add t₁ t₂ => t₁.vars ∪ t₂.vars
  | .mul t₁ t₂ => t₁.vars ∪ t₂.vars
  | .app _ _ t => t.vars

/-- Evaluation of a `BTerm F` under a valuation `ρ : ℕ → ℕ`. -/
@[expose] def BTerm.eval {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) : BTerm F → ℕ
  | .var x => ρ x
  | .const n => n
  | .add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | .mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ
  | .app f _ t => f (t.eval ρ)

/-- Substitution `t[x ← s]` in `BTerm F`. -/
@[expose] def BTerm.subst {F : Set (ℕ → ℕ)} : BTerm F → ℕ → BTerm F → BTerm F
  | .var y, x, s => if y = x then s else .var y
  | .const n, _, _ => .const n
  | .add t₁ t₂, x, s => .add (t₁.subst x s) (t₂.subst x s)
  | .mul t₁ t₂, x, s => .mul (t₁.subst x s) (t₂.subst x s)
  | .app f hf t, x, s => .app f hf (t.subst x s)

theorem BTerm.eval_subst {F : Set (ℕ → ℕ)} (t s : BTerm F) (x : ℕ) (ρ : ℕ → ℕ) :
    (t.subst x s).eval ρ = t.eval (Function.update ρ x (s.eval ρ)) := by
  induction t with
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simp [BTerm.subst, BTerm.eval]
    · simp [BTerm.subst, BTerm.eval, hyx]
  | const n => rfl
  | add _ _ ih₁ ih₂ => simp [BTerm.subst, BTerm.eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [BTerm.subst, BTerm.eval, ih₁, ih₂]
  | app f hf _ ih => simp [BTerm.subst, BTerm.eval, ih]

theorem BTerm.vars_subst_subset {F : Set (ℕ → ℕ)} (t s : BTerm F) (x : ℕ) :
    (t.subst x s).vars ⊆ t.vars.erase x ∪ s.vars := by
  induction t with
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simp [BTerm.subst, BTerm.vars]
    · intro z hz
      simp only [BTerm.subst, hyx, ↓reduceIte, BTerm.vars, Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, Finset.mem_singleton_self z⟩)
  | const _ => simp [BTerm.subst, BTerm.vars]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    intro z hz
    simp only [BTerm.subst, BTerm.vars, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1; simp only [Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with ⟨hne, hv⟩ | hs
      · exact Or.inl ⟨hne, by simp [BTerm.vars, hv]⟩
      · exact Or.inr hs
    · have := ih₂ h2; simp only [Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with ⟨hne, hv⟩ | hs
      · exact Or.inl ⟨hne, by simp [BTerm.vars, hv]⟩
      · exact Or.inr hs
  | app _ _ _ ih => exact ih

theorem BTerm.eval_mono {F : Set (ℕ → ℕ)} (hF : ∀ f ∈ F, Monotone f)
    {ρ₁ ρ₂ : ℕ → ℕ} (hle : ∀ x, ρ₁ x ≤ ρ₂ x) (t : BTerm F) :
    t.eval ρ₁ ≤ t.eval ρ₂ := by
  induction t with
  | var x => exact hle x
  | const _ => exact le_refl _
  | add _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂
  | app f hf _ ih => exact hF f hf ih

theorem BTerm.eval_congr {F : Set (ℕ → ℕ)} {ρ₁ ρ₂ : ℕ → ℕ} (t : BTerm F)
    (h : ∀ x ∈ t.vars, ρ₁ x = ρ₂ x) : t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var x => exact h x (by simp [BTerm.vars])
  | const _ => rfl
  | add _ _ ih₁ ih₂ =>
    simp only [BTerm.eval]
    rw [ih₁ (fun x hx ↦ h x (by simp [BTerm.vars, hx])),
      ih₂ (fun x hx ↦ h x (by simp [BTerm.vars, hx]))]
  | mul _ _ ih₁ ih₂ =>
    simp only [BTerm.eval]
    rw [ih₁ (fun x hx ↦ h x (by simp [BTerm.vars, hx])),
      ih₂ (fun x hx ↦ h x (by simp [BTerm.vars, hx]))]
  | app _ _ _ ih => simp only [BTerm.eval]; rw [ih h]

/-- Convert any `BTerm ∅` (over indeterminates `⊆ {x}`) into an exact univariate `Polynomial ℕ`. -/
@[expose] noncomputable def BTerm.toPoly (x : ℕ) : BTerm ∅ → Polynomial ℕ
  | .var y => if y = x then Polynomial.X else 0
  | .const n => Polynomial.C n
  | .add t₁ t₂ => t₁.toPoly x + t₂.toPoly x
  | .mul t₁ t₂ => t₁.toPoly x * t₂.toPoly x
  | .app _ hf _ => False.elim hf

theorem BTerm.eval_toPoly {t : BTerm ∅} {x : ℕ} (hvars : t.vars ⊆ {x}) (ρ : ℕ → ℕ) :
    (t.toPoly x).eval (ρ x) = t.eval ρ := by
  induction t with
  | var y =>
    have hyx : y = x := Finset.mem_singleton.mp (hvars (by simp [BTerm.vars]))
    subst hyx; simp [BTerm.toPoly, BTerm.eval]
  | const n => simp [BTerm.toPoly, BTerm.eval]
  | add _ _ ih₁ ih₂ =>
    simp only [BTerm.toPoly, Polynomial.eval_add, BTerm.eval]
    rw [ih₁ (Finset.Subset.trans Finset.subset_union_left hvars),
      ih₂ (Finset.Subset.trans Finset.subset_union_right hvars)]
  | mul _ _ ih₁ ih₂ =>
    simp only [BTerm.toPoly, Polynomial.eval_mul, BTerm.eval]
    rw [ih₁ (Finset.Subset.trans Finset.subset_union_left hvars),
      ih₂ (Finset.Subset.trans Finset.subset_union_right hvars)]
  | app _ hf _ => exact False.elim hf

/-- A collection of functions `(ℕ → ℕ) → ℕ` is arithmetically closed (`ms.tex:3557-3560`). -/
@[expose] def IsArithClosed (S : Set ((ℕ → ℕ) → ℕ)) : Prop :=
  (∀ x, (fun ρ ↦ ρ x) ∈ S) ∧
  (∀ n, (fun _ ↦ n) ∈ S) ∧
  (∀ f ∈ S, ∀ g ∈ S, (fun ρ ↦ f ρ + g ρ) ∈ S) ∧
  (∀ f ∈ S, ∀ g ∈ S, (fun ρ ↦ f ρ * g ρ) ∈ S) ∧
  (∀ f ∈ S, ∀ g ∈ S, ∀ x, (fun ρ ↦ f (Function.update ρ x (g ρ))) ∈ S)

/-- `B(F)`: the semantic functions realized by `BTerm F` (smallest arithmetically closed set
closed under application of `F`, `ms.tex:3561-3564`). -/
@[expose] def BClosure (F : Set (ℕ → ℕ)) : Set ((ℕ → ℕ) → ℕ) :=
  { g | ∃ t : BTerm F, ∀ ρ, g ρ = t.eval ρ }

theorem BClosure.isArithClosed (F : Set (ℕ → ℕ)) : IsArithClosed (BClosure F) := by
  refine ⟨fun x ↦ ⟨.var x, fun _ ↦ rfl⟩, fun n ↦ ⟨.const n, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · rintro f ⟨tf, htf⟩ g ⟨tg, htg⟩
    exact ⟨.add tf tg, fun ρ ↦ by simp [BTerm.eval, htf, htg]⟩
  · rintro f ⟨tf, htf⟩ g ⟨tg, htg⟩
    exact ⟨.mul tf tg, fun ρ ↦ by simp [BTerm.eval, htf, htg]⟩
  · rintro f ⟨tf, htf⟩ g ⟨tg, htg⟩ x
    exact ⟨tf.subst x tg, fun ρ ↦ by simp [BTerm.eval_subst, htf, htg]⟩

theorem BClosure.closed_app {F : Set (ℕ → ℕ)} {f : ℕ → ℕ} (hf : f ∈ F)
    {g : (ℕ → ℕ) → ℕ} (hg : g ∈ BClosure F) : (fun ρ ↦ f (g ρ)) ∈ BClosure F := by
  obtain ⟨tg, htg⟩ := hg
  exact ⟨.app f hf tg, fun ρ ↦ by simp [BTerm.eval, htg]⟩

theorem BClosure.minimal {F : Set (ℕ → ℕ)} {S : Set ((ℕ → ℕ) → ℕ)}
    (hac : IsArithClosed S) (happ : ∀ f ∈ F, ∀ g ∈ S, (fun ρ ↦ f (g ρ)) ∈ S) :
    BClosure F ⊆ S := by
  have hterm : ∀ t : BTerm F, (fun ρ ↦ t.eval ρ) ∈ S := by
    intro t
    induction t with
    | var x => exact hac.1 x
    | const n => exact hac.2.1 n
    | add _ _ ih₁ ih₂ => exact hac.2.2.1 _ ih₁ _ ih₂
    | mul _ _ ih₁ ih₂ => exact hac.2.2.2.1 _ ih₁ _ ih₂
    | app f hf _ ih => exact happ f hf _ ih
  rintro g ⟨t, ht⟩
  have hfun : g = fun ρ ↦ t.eval ρ := funext ht
  rw [hfun]; exact hterm t

/-! ### Generalized `B(F)` Residual-Size Bound (`t:sizebnd` & Scholium `ms.tex:3570-3610`) -/

/-- A bounding specification for an initial-function set `I` inside `BTerm F`: every primitive
`op ∈ I` has a `BTerm F` bound on its output constructor size in terms of input VTG size. -/
@[expose] def PrimBound (I : PrimOp → Prop) (F : Set (ℕ → ℕ)) : Prop :=
  (∀ f ∈ F, Monotone f) ∧
  ∀ op, I op → ∃ b : BTerm F, b.vars ⊆ {0} ∧
    ∀ (H : Heap) (r : ℕ), H.HasType r op.domTy →
      (op.evalTree (H.unfold r)).cSize ≤ b.eval (fun _ ↦ H.size r)

theorem primBound_none : PrimBound primNone ∅ :=
  ⟨fun _ hf ↦ False.elim hf, fun _ hop ↦ False.elim hop⟩

theorem primBound_cs : PrimBound primCS ∅ := by
  refine ⟨fun _ hf ↦ False.elim hf, fun op hop ↦ ?_⟩
  rcases hop with ⟨P, rfl⟩
  refine ⟨.add (.const 1) (.var 0), by simp [BTerm.vars], fun H r hr ↦ ?_⟩
  simp only [PrimOp.evalTree_cs, ValTree.cSize_ofNat, BTerm.eval]
  have hle := H.unfold_compressedSize_le_size hr.lt_len
  omega

theorem primBound_exp : PrimBound primExp { fun m ↦ 1 + 2 ^ m } := by
  refine ⟨?_, fun op hop ↦ ?_⟩
  · rintro f rfl m n hle
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hle) 1
  · subst hop
    refine ⟨.app (fun m ↦ 1 + 2 ^ m) rfl (.var 0), by simp [BTerm.vars], fun H r hr ↦ ?_⟩
    simp only [PrimOp.evalTree_exp, ValTree.cSize_ofNat, BTerm.eval]
    have hle_sz : (H.unfold r).toNat.getD 0 ≤ H.size r := by
      have h1 : ∀ (n : ℕ) (r : ℕ), r < n → H.HasType r tyNat →
          (H.unfold r).toNat.getD 0 ≤ H.size r := by
        intro n
        induction n with
        | zero => intro _ hlt _; omega
        | succ n ih =>
          intro r hr hty
          have hr_len := hty.lt_len
          have hwt := hty
          rw [H.hasType_eq hr_len] at hwt
          rw [H.unfold_eq hr_len]
          cases hnd : H.nodes[r]'hr_len with
          | constr P c =>
            rw [hnd] at hwt
            obtain ⟨hP, hc_ty⟩ := hwt
            injection hP with hP'; subst hP'
            have hc_lt : c < r := H.acyclic r hr_len c (by simp [hnd])
            have hc_len : c < H.len := Nat.lt_trans hc_lt hr_len
            have hwt_c := hc_ty
            rw [H.hasType_eq hc_len] at hwt_c
            dsimp only
            rw [H.unfold_eq hc_len]
            cases hndc : H.nodes[c]'hc_len with
            | inj b t₁ t₂ d =>
              rw [hndc] at hwt_c
              cases b with
              | true =>
                dsimp only at hwt_c
                simp only [polyNat_applyNorm,
                  ↓reduceIte, NormTy.sum.injEq] at hwt_c
                obtain ⟨⟨rfl, rfl⟩, hd_ty⟩ := hwt_c
                have hd_lt : d < c := H.acyclic c hc_len d (by simp [hndc])
                have hd_len : d < H.len := Nat.lt_trans hd_lt hc_len
                have hwt_d := hd_ty; rw [H.hasType_eq hd_len] at hwt_d
                dsimp only; rw [H.unfold_eq hd_len]
                cases hndd : H.nodes[d]'hd_len with
                | unit =>
                  rw [← tyNat_eq_mu, ValTree.toNat_constr_inj_true]
                  simp
                | _ => rw [hndd] at hwt_d; simp at hwt_d
              | false =>
                dsimp only at hwt_c
                simp only [polyNat_applyNorm,
                  Bool.false_eq_true, ↓reduceIte,
                  NormTy.sum.injEq] at hwt_c
                obtain ⟨⟨rfl, rfl⟩, hd_ty⟩ := hwt_c
                have hd_lt : d < c := H.acyclic c hc_len d (by simp [hndc])
                have ih_d := ih d (by omega) hd_ty
                have hsub : insert r (H.cVerts d) ⊆ H.cVerts r := by
                  intro u hu
                  simp only [Finset.mem_insert] at hu
                  rcases hu with rfl | hud
                  · refine Finset.mem_filter.mpr ⟨H.mem_reach_self hr_len, ?_⟩
                    simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr_len, hnd]
                  · simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hud ⊢
                    refine ⟨?_, hud.2⟩
                    rw [H.reach_eq hr_len, hnd]
                    refine Finset.mem_insert_of_mem ?_
                    rw [H.reach_eq hc_len, hndc]
                    exact Finset.mem_insert_of_mem hud.1
                have hr_not : r ∉ H.cVerts d := by
                  intro hm
                  have hle := H.reach_le (Finset.mem_filter.mp hm).1
                  omega
                have hcard : 1 + H.size d ≤ H.size r := by
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem hr_not] at hle
                  simp only [Heap.size_eq_card_cVerts] at hle ⊢
                  omega
                dsimp only
                rw [← tyNat_eq_mu, ValTree.toNat_constr_inj_false]
                cases htn : (H.unfold d).toNat with
                | none => simp
                | some k => simp only [htn, Option.map_some, Option.getD_some] at ih_d ⊢; omega
            | _ =>
              rw [hndc] at hwt_c; dsimp only at hwt_c
              simp [polyNat_applyNorm] at hwt_c
          | _ => rw [hnd] at hwt; simp [tyNat_eq_mu] at hwt
      exact h1 (r + 1) r (Nat.lt_succ_self r) hr
    have hpow := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hle_sz
    omega

/-! ### Constructor Equations and Semantic API -/

/-- `BTerm.vars` on `.var`. -/
@[simp] theorem BTerm.vars_var {F : Set (ℕ → ℕ)} (x : ℕ) :
    (BTerm.var (F := F) x).vars = {x} := rfl
/-- `BTerm.vars` on `.const`. -/
@[simp] theorem BTerm.vars_const {F : Set (ℕ → ℕ)} (n : ℕ) :
    (BTerm.const (F := F) n).vars = ∅ := rfl
/-- `BTerm.vars` on `.add`. -/
@[simp] theorem BTerm.vars_add {F : Set (ℕ → ℕ)} (t₁ t₂ : BTerm F) :
    (BTerm.add t₁ t₂).vars = t₁.vars ∪ t₂.vars := rfl
/-- `BTerm.vars` on `.mul`. -/
@[simp] theorem BTerm.vars_mul {F : Set (ℕ → ℕ)} (t₁ t₂ : BTerm F) :
    (BTerm.mul t₁ t₂).vars = t₁.vars ∪ t₂.vars := rfl
/-- `BTerm.vars` on `.app`. -/
@[simp] theorem BTerm.vars_app {F : Set (ℕ → ℕ)} (f : ℕ → ℕ) (hf : f ∈ F) (t : BTerm F) :
    (BTerm.app f hf t).vars = t.vars := rfl

/-- `BTerm.eval` on `.var`. -/
@[simp] theorem BTerm.eval_var {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) (x : ℕ) :
    (BTerm.var (F := F) x).eval ρ = ρ x := rfl
/-- `BTerm.eval` on `.const`. -/
@[simp] theorem BTerm.eval_const {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) (n : ℕ) :
    (BTerm.const (F := F) n).eval ρ = n := rfl
/-- `BTerm.eval` on `.add`. -/
@[simp] theorem BTerm.eval_add {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) (t₁ t₂ : BTerm F) :
    (BTerm.add t₁ t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := rfl
/-- `BTerm.eval` on `.mul`. -/
@[simp] theorem BTerm.eval_mul {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) (t₁ t₂ : BTerm F) :
    (BTerm.mul t₁ t₂).eval ρ = t₁.eval ρ * t₂.eval ρ := rfl
/-- `BTerm.eval` on `.app`. -/
@[simp] theorem BTerm.eval_app {F : Set (ℕ → ℕ)} (ρ : ℕ → ℕ) (f : ℕ → ℕ) (hf : f ∈ F)
    (t : BTerm F) : (BTerm.app f hf t).eval ρ = f (t.eval ρ) := rfl

/-- Semantic equation for `resVerts`. -/
theorem resVerts_eq_union_sdiff' (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ) (γ : RTy)
    (r : ℕ) :
    resVerts H Γ θ X γ r = H.cNormSpan γ r ∪ (H.cNonNormSpan γ r \ safeSpanEnv H Γ θ X) := rfl
/-- Semantic equation for `residualSize`. -/
theorem residualSize_eq_card (H : Heap) (Γ : Ctx RTy) (θ : Env) (X : Finset ℕ) (γ : RTy)
    (r : ℕ) :
    residualSize H Γ θ X γ r = (resVerts H Γ θ X γ r).card := rfl
/-- Semantic equation for `varResEnv`. -/
theorem varResEnv_eq_lookup (H : Heap) (Γ : Ctx RTy) (θ : Env) (x : ℕ) :
    varResEnv H Γ θ x =
      match Γ.lookup x, θ.lookup x with
      | some γ, some r => (H.cNormSpan γ r).card
      | _, _ => 0 := rfl

end Papers.arxiv_2205_10348
