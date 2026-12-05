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

public import Papers.arxiv_2205_10348.VtgBuild
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# VTG Serialization (`l:compress`) and DP-Poly-Cost Compressed Size (`c:cs`)

This module formalizes Section 6.2 of Danner and Royer (`arXiv:2205.10348`), establishing:

- **Lemma `l:compress`** (`serializeExpr`, `lemma_compress`, `ms.tex:2489-2581`): for every
  inhabited ground type `γ`, there is a closed DP-poly-cost `S₁⁻`-function
  `serializeExpr γ : γ → tyVtg` mapping every type-`γ` VTG `v` to a `tyVtg` list `L` representing
  the compressed (maximally shared) version of `v`.
- **Corollary `c:cs`** (`csExpr`, `corollary_cs`, `ms.tex:2583-2591`): for every inhabited ground
  type `γ`, the compressed-size function `cs_γ : γ → tyNat` is DP-poly-cost `S₁⁻`-computable.

## Main definitions
- `IsCompressedRepOf`: value-tree formulation of `VtgCompressedRep`.
- `PolyMatchesRep`: relational correspondence between a `P(tyVtg)` value and a `P(xTy)` value.
- `serializeExpr`, `serializePolyExpr`: closed `S₁⁻` serialization functions.
- `csExpr`: closed `S₁⁻` compressed-size function `cs_γ : γ → tyNat`.

## Main results
- `EvalVal.eraseRS1`, `exists_poly_comp_nat`, `evalDP_app_closed_cost`.
- `isCompressedRepOf_iff_vtgCompressedRep`.
- `lemma_compress` (Lemma `l:compress`) and `corollary_cs` (Corollary `c:cs`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Erasure, Composition Cost, and Polynomial-Composition Helpers -/

/-- `EvalVal` is preserved under erasing `RS₁⁻` annotations (`constrS`, `destrS`, `toSafe`,
`toNorm`). -/
theorem EvalVal.eraseRS1 {e : Expr} {ρ : ValEnv} {v : ValTree} (h : EvalVal e ρ v) :
    EvalVal e.eraseRS1 ρ v :=
  @EvalVal.rec
    (motive_1 := fun e ρ v _ ↦ EvalVal e.eraseRS1 ρ v)
    (motive_2 := fun P γ z e₀ ρ v r _ ↦ EvalValFold P γ z e₀.eraseRS1 ρ v r)
    (motive_3 := fun P F γ z e₀ ρ v r _ ↦ EvalValApplyP P F γ z e₀.eraseRS1 ρ v r)
    (fun hlu ↦ .var hlu)
    (fun _ _ ih₁ ih₂ ↦ .app ih₁ ih₂)
    .unit
    (fun _ _ ih₁ ih₂ ↦ .pair ih₁ ih₂)
    (fun _ ih ↦ .proj ih)
    (fun _ ih ↦ .inj ih)
    (fun {_ _ _ _ _ _ _ _ _ _ _} _ _ ih₀ ihb ↦ .case ih₀ (by cases ‹Bool› <;> exact ihb))
    (fun _ ih ↦ .constr ih)
    (fun _ ih ↦ .destr ih)
    (fun _ ih ↦ .constr ih)
    (fun _ ih ↦ .destr ih)
    (fun _ ih ↦ ih)
    (fun _ ih ↦ ih)
    (fun _ ih ↦ .prim ih)
    (fun _ _ ih₁ ihf ↦ .fold ih₁ ihf)
    (fun _ _ iha ihe ↦ .constr iha ihe)
    (fun _ ih ↦ .id ih)
    .const
    (fun _ _ ih₁ ih₂ ↦ .prod ih₁ ih₂)
    (fun _ ih ↦ .sum ih)
    e ρ v h

/-- Polynomial composition bound over `ℕ`: `p(q(n)) ≤ r(n)` for a single polynomial `r`. -/
theorem exists_poly_comp_nat (p q : Polynomial ℕ) :
    ∃ r : Polynomial ℕ, ∀ n : ℕ, p.eval (q.eval n) ≤ r.eval n := by
  refine ⟨p.support.sum (fun i ↦ Polynomial.C (p.coeff i) * q ^ i), fun n ↦ ?_⟩
  have hev_sum : ∀ s : Finset ℕ,
      Polynomial.eval n (∑ i ∈ s, Polynomial.C (p.coeff i) * q ^ i) =
        ∑ i ∈ s, p.coeff i * (q.eval n) ^ i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, ih]
  rw [Polynomial.eval_eq_sum, Polynomial.sum, hev_sum]

/-- Helper: weaken any closed `HasTypeS1 [] e τ` into any context `Γ`. -/
private theorem hasTypeS1_weaken_closed {e : Expr} {τ : S1Ty} (h : HasTypeS1 [] e τ)
    (Γ : Ctx NormTy) : HasTypeS1 Γ e τ :=
  h.ctx_congr fun x hx ↦ by
    obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem h x hx; simp at hlu

/-- Applying a closed DP-poly-cost `S₁⁻` function `f : γ₁ → γ₀` (with cost polynomial `q`) to an
argument `e` evaluating to `r₁` in heap `H₁` with cost `c₁` has total DP cost
`≤ c₁ + q.eval (H₁.size r₁)`. -/
theorem evalDP_app_closed_cost {f e : Expr} {γ₁ γ₀ : NormTy} {q : Polynomial ℕ}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hq : ∀ (H : Heap) (x₁ r₁ : ℕ), H.HasType r₁ γ₁ →
      ∀ r₀ H' c, EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c → c ≤ q.eval (H.size r₁))
    {θ : Env} {H H₁ H₂ : Heap} {r₁ r₂ c₁ c₂ : ℕ}
    (he : EvalDP e θ H r₁ H₁ c₁) (hr₁ : H₁.HasType r₁ γ₁)
    (happ : EvalDP (.app f e) θ H r₂ H₂ c₂) :
    c₂ ≤ c₁ + q.eval (H₁.size r₁) := by
  obtain ⟨x, body, hlam, hbody⟩ := HasTypeS1.arrow_eq_lam hf
  subst hlam
  cases happ with
  | app he' hb =>
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he he'
    have hfv_body : ∀ y ∈ body.fv, y = x := by
      intro y hy
      obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem hbody y hy
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hlu
      split_ifs at hlu with hyx
      exact hyx
    have hb0 : EvalDP body (Env.extend [(0, r₁)] x r₁) H₁ r₂ H₂ _ :=
      EvalDP.env_congr_mutual.1 hb fun y hy ↦ by
        have hyx := hfv_body y hy; subst hyx; simp
    have happ0 : EvalDP (.app (.lam x body) (.var 0)) [(0, r₁)] H₁ r₂ H₂ _ :=
      .app (.var (by simp) hr₁.lt_len) hb0
    have hbd := hq H₁ 0 r₁ hr₁ r₂ H₂ _ happ0
    omega

/-- Evaluating a closed `S₁⁻` function `f` inside `EvalDP` gives a well-typed result whose
`Heap.size` is bounded by `H₁.size r₁ + q.eval (H₁.size r₁)`. -/
theorem evalDP_app_closed_size_and_hasType {f e : Expr} {γ₁ γ₀ : NormTy} {q : Polynomial ℕ}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hq : ∀ (H : Heap) (x₁ r₁ : ℕ), H.HasType r₁ γ₁ →
      ∀ r₀ H' c, EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c → c ≤ q.eval (H.size r₁))
    {θ : Env} {H H₁ H₂ : Heap} {r₁ r₂ c₁ c₂ : ℕ}
    (he : EvalDP e θ H r₁ H₁ c₁) (hr₁ : H₁.HasType r₁ γ₁)
    (happ : EvalDP (.app f e) θ H r₂ H₂ c₂) :
    H₂.HasType r₂ γ₀ ∧ H₂.size r₂ ≤ H₁.size r₁ + q.eval (H₁.size r₁) := by
  obtain ⟨x, body, hlam, hbody⟩ := HasTypeS1.arrow_eq_lam hf
  subst hlam
  cases happ with
  | app he' hb =>
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he he'
    have hfv_body : ∀ y ∈ body.fv, y = x := by
      intro y hy
      obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem hbody y hy
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hlu
      split_ifs at hlu with hyx
      exact hyx
    have hb0 : EvalDP body (Env.extend [(0, r₁)] x r₁) H₁ r₂ H₂ _ :=
      EvalDP.env_congr_mutual.1 hb fun y hy ↦ by
        have hyx := hfv_body y hy; subst hyx; simp
    have happ0 : EvalDP (.app (.lam x body) (.var 0)) [(0, r₁)] H₁ r₂ H₂ _ :=
      .app (.var (by simp) hr₁.lt_len) hb0
    have hbd := hq H₁ 0 r₁ hr₁ r₂ H₂ _ happ0
    have hsz := lemma_costs_a_DP hf hr₁ happ0
    have hctx0 : HasTypeS1 [(0, γ₁)] (.app (.lam x body) (.var 0)) (.ground γ₀) :=
      .app (hasTypeS1_weaken_closed hf _) (.var (by simp) hf.inhabited.1)
    have hwt0 : Env.WellTyped H₁ [(0, γ₁)] [(0, r₁)] := by
      intro y τ hlu
      simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
      split_ifs at hlu with hy
      subst hy; injection hlu with hτ; subst hτ; exact ⟨r₁, by simp, hr₁⟩
    obtain ⟨r', H', c', hdp', hr'⟩ := EvalDP.totality_and_hasType_S1 hctx0 hwt0
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det happ0 hdp'
    exact ⟨hr', le_trans hsz (Nat.add_le_add_left hbd _)⟩

/-- Evaluating a closed `S₁⁻` function `f` on any argument `e` evaluating (under `EvalVal`) to `v`
yields the same result as evaluating `f (var 0)` in `[(0, v)]`. -/
theorem evalVal_app_closed_of_var0 {f e : Expr} {γ₁ γ₀ : NormTy} {ρ : ValEnv} {v w : ValTree}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (he : EvalVal e ρ v) (hf0 : EvalVal (.app f (.var 0)) [(0, v)] w) :
    EvalVal (.app f e) ρ w := by
  obtain ⟨x, body, hlam, hbody⟩ := HasTypeS1.arrow_eq_lam hf
  subst hlam
  cases hf0 with
  | app hv0 hb =>
    cases hv0 with
    | var hlu =>
      simp only [ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
      subst hlu
      have hfv_body : ∀ y ∈ body.fv, y = x := by
        intro y hy
        obtain ⟨_, hl⟩ := hasTypeS1_fv_mem hbody y hy
        simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hl
        split_ifs at hl with hyx
        exact hyx
      exact .app he (EvalVal.env_congr hb fun y hy ↦ by
        have hyx := hfv_body y hy; subst hyx; simp)

/-- Any closed sequential `RS₁⁻` function erases to a closed DP-poly-cost `S₁⁻` function. -/
theorem rs1_seq_s1_dp_poly {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    (hseq : f.eraseRS1.allFoldsSequential = true) :
    HasTypeS1 [] f.eraseRS1 (.arrow γ₁ γ₀) ∧ IsPolyCostDP f.eraseRS1 γ₁ := by
  obtain ⟨hs1, _, htd⟩ := rs1_seq_td_poly_of_typed hf hseq
  exact ⟨hs1, lemma_costs_b hs1 htd⟩

/-! ### Value-Tree Compression Relation and `PolyMatchesRep` -/

/-- Value-tree formulation of compressed representation: `L` encodes a maximally shared,
garbage-free acyclic heap `H` unfolding at `H.len - 1` to `t : τ`. -/
@[expose] def IsCompressedRepOf (L t : ValTree) (τ : NormTy) : Prop :=
  ∃ H : Heap, L = encVtgNodes H.nodes ∧ 1 ≤ H.len ∧
    H.unfold (H.len - 1) = t ∧ H.HasType (H.len - 1) τ ∧
    H.IsMaxShared ∧ (∀ j < H.len, j ∈ H.reach (H.len - 1))

/-- Equivalence between `IsCompressedRepOf L v.unfold v.ty` and `VtgCompressedRep L v`. -/
theorem isCompressedRepOf_iff_vtgCompressedRep {L : ValTree} {v : Vtg} :
    IsCompressedRepOf L v.unfold v.ty ↔ VtgCompressedRep L v := by
  constructor
  · rintro ⟨H, rfl, hpos, hunf, hty, hms, hall⟩
    let v' : Vtg := ⟨H, H.len - 1, v.ty, hty⟩
    have hbisim : v.Bisim v' := ⟨rfl, hunf.symm⟩
    have hcomp : v'.IsCompressed := fun u₁ hu₁ u₂ hu₂ heq ↦
      hms u₁ (H.reach_lt_len (by change H.len - 1 < H.len; omega) hu₁)
        u₂ (H.reach_lt_len (by change H.len - 1 < H.len; omega) hu₂) heq
    have hrep : VtgRepresents (encVtgNodes H.nodes) v' :=
      vtgRepresents_self_of_all_reach H v.ty hpos hty hall
    exact ⟨v', hbisim, hcomp, hrep⟩
  · intro h
    obtain ⟨H, hL, hpos, hunf, hty, hms, hall, _, _⟩ := h.heap_spec
    exact ⟨H, hL, hpos, hunf, hty, hms, hall⟩

/-- Bound on `H_vtg.size r_vtg` from `IsCompressedRepOf (H_vtg.unfold r_vtg) (H.unfold u) τ` and
`u ∈ H.reach r_root` via Lemma `l:rep:size:bnd`. -/
theorem size_le_repSizePoly_of_isCompressedRepOf {H H_vtg : Heap} {r_root u r_vtg : ℕ}
    {τ : NormTy} (hu_reach : u ∈ H.reach r_root) (hu_ty : H.HasType u τ)
    (hrep : IsCompressedRepOf (H_vtg.unfold r_vtg) (H.unfold u) τ)
    (hr_vtg : H_vtg.HasType r_vtg tyVtg) :
    H_vtg.size r_vtg ≤ (repSizePoly τ).eval (H.size r_root) := by
  let vu : Vtg := ⟨H, u, τ, hu_ty⟩
  have hcomp : VtgCompressedRep (H_vtg.unfold r_vtg) vu :=
    isCompressedRepOf_iff_vtgCompressedRep.mp hrep
  obtain ⟨v', hbisim, hcomp', hrep'⟩ := hcomp
  have hsz_v' : v'.size ≤ vu.size := by
    have h1 := Vtg.size_eq_cs_of_isCompressed hcomp'
    have h2 : v'.cs = vu.cs := by simp [Vtg.cs_eq_compressedSize, hbisim.2]
    have h3 : vu.cs ≤ vu.size := (vtg_cs_isLeast vu).1 vu ⟨rfl, rfl⟩
    omega
  have hsz_vu : vu.size ≤ H.size r_root := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hx ⊢
    exact ⟨H.reach_trans hu_reach hx.1, hx.2⟩
  have hbnd := (lemma_rep_size_bnd τ).2 v' hbisim.1.symm (H_vtg.unfold r_vtg) hrep'
  have hvtg_sz := hbnd.2 ⟨H_vtg, r_vtg, tyVtg, hr_vtg⟩ rfl
  exact le_trans hvtg_sz (Polynomial.eval_mono_nat (repSizePoly τ) (le_trans hsz_v' hsz_vu))

/-- Correspondence between a `P(tyVtg)` value `t_vtg` and a `P(xTy)` value `t_orig`:
identical `P`-skeleton, equal at every `const c` slot, and `IsCompressedRepOf` at every `id` slot.
-/
@[expose] def PolyMatchesRep : PolyF → NormTy → ValTree → ValTree → Prop
  | .id, xTy, t_vtg, t_orig => IsCompressedRepOf t_vtg t_orig xTy
  | .const c, _, t_vtg, t_orig => t_vtg = t_orig ∧ t_orig.HasType c
  | .sum P₁ P₂, xTy, t_vtg, t_orig =>
    (∃ u₁ u₂, t_vtg = .inj true (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁ ∧
        t_orig = .inj true (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂ ∧
        PolyMatchesRep P₁ xTy u₁ u₂) ∨
    (∃ u₁ u₂, t_vtg = .inj false (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁ ∧
        t_orig = .inj false (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂ ∧
        PolyMatchesRep P₂ xTy u₁ u₂)
  | .prod P₁ P₂, xTy, t_vtg, t_orig =>
    ∃ a₁ a₂ b₁ b₂,
      t_vtg = .pair (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) a₁ a₂ ∧
      t_orig = .pair (P₁.applyNorm xTy) (P₂.applyNorm xTy) b₁ b₂ ∧
      PolyMatchesRep P₁ xTy a₁ b₁ ∧ PolyMatchesRep P₂ xTy a₂ b₂

/-- `Heap.applyPHeap` produces a `P(tyVtg)` value matching the original `P(xTy)` value whenever
every `polyIdChildren` entry in `memo` is a compressed representation. -/
theorem polyMatchesRep_of_applyPHeap {H_src H H' : Heap} {F : PolyF} {xTy : NormTy}
    {memo : ℕ → ℕ} {u r : ℕ}
    (hsrc : H_src.Prefix H) (hu : H_src.HasType u (F.applyNorm xTy))
    (hmemo : ∀ q ∈ H_src.polyIdChildren F u,
      H.HasType (memo q) tyVtg ∧ IsCompressedRepOf (H.unfold (memo q)) (H_src.unfold q) xTy)
    (happ : H_src.applyPHeap F tyVtg memo u H = some (H', r)) :
    PolyMatchesRep F xTy (H'.unfold r) (H_src.unfold u) := by
  induction F using PolyF.recOn' generalizing u H H' r with
  | id =>
    rw [Heap.applyPHeap_id] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    exact (hmemo u (by simp)).2
  | const c =>
    rw [Heap.applyPHeap_const] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    exact ⟨H_src.unfold_prefix_eq hsrc hu.lt_len, H_src.hasType_unfold hu⟩
  | prod F₁ F₂ ih₁ ih₂ =>
    have hult := hu.lt_len
    have hwt := hu; rw [H_src.hasType_eq hult] at hwt
    rw [Heap.applyPHeap_prod] at happ
    rw [List.getElem?_eq_getElem hult] at happ
    cases hnd : H_src.nodes[u]'hult with
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hwt happ
      dsimp only at happ
      simp only [
        PolyF.applyNorm_prod,
        NormTy.prod.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, hc₁, hc₂⟩ := hwt
      have hm₁ : ∀ q ∈ H_src.polyIdChildren F₁ c₁,
          H.HasType (memo q) tyVtg ∧ IsCompressedRepOf (H.unfold (memo q)) (H_src.unfold q) xTy :=
        fun q hq ↦ hmemo q (by
          rw [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hult, hnd]
          exact Finset.mem_union_left _ hq)
      cases ha₁ : H_src.applyPHeap F₁ tyVtg memo c₁ H with
      | none => simp [ha₁] at happ
      | some p₁ =>
        rcases p₁ with ⟨H₁, r₁⟩; rw [ha₁] at happ; dsimp only at happ
        obtain ⟨hp₁, hr₁⟩ := Heap.applyPHeap_prefix_only ha₁
        have hm₂ : ∀ q ∈ H_src.polyIdChildren F₂ c₂,
            H₁.HasType (memo q) tyVtg ∧
              IsCompressedRepOf (H₁.unfold (memo q)) (H_src.unfold q) xTy := by
          intro q hq
          obtain ⟨htq, hrq⟩ := hmemo q (by
            rw [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hult, hnd]
            exact Finset.mem_union_right _ hq)
          exact ⟨htq.mono hp₁, by rwa [H.unfold_prefix_eq hp₁ htq.lt_len]⟩
        cases ha₂ : H_src.applyPHeap F₂ tyVtg memo c₂ H₁ with
        | none => simp [ha₂] at happ
        | some p₂ =>
          rcases p₂ with ⟨H₂, r₂⟩; rw [ha₂] at happ; dsimp only at happ
          split_ifs at happ with h1 h2
          injection happ with heq; injection heq with hH hr; subst hH; subst hr
          obtain ⟨hp₂, hr₂⟩ := Heap.applyPHeap_prefix_only ha₂
          have hpm₁ := ih₁ hsrc hc₁ hm₁ ha₁
          have hpm₂ := ih₂ (Heap.prefix_trans hsrc hp₁) hc₂ hm₂ ha₂
          let Hp := H₂.push (.pair (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) r₁ r₂)
            (children_pair_lt h1 h2)
          have hp_push : H₂.Prefix Hp := H₂.prefix_push _ _
          have hunf_p : Hp.unfold H₂.len =
              .pair (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) (H₁.unfold r₁) (H₂.unfold r₂) := by
            rw [Hp.unfold_eq (H₂.lt_len_push _ _), Heap.getElem_push_self]
            dsimp only
            rw [H₁.unfold_prefix_eq (Heap.prefix_trans hp₂ hp_push) hr₁,
              H₂.unfold_prefix_eq hp_push hr₂]
          have hunf_u : H_src.unfold u =
              .pair (F₁.applyNorm xTy) (F₂.applyNorm xTy) (H_src.unfold c₁) (H_src.unfold c₂) := by
            rw [H_src.unfold_eq hult, hnd]
          exact ⟨H₁.unfold r₁, H₂.unfold r₂, H_src.unfold c₁, H_src.unfold c₂,
            hunf_p, hunf_u, hpm₁, hpm₂⟩
    | _ => rw [hnd] at hwt; simp at hwt
  | sum F₁ F₂ ih₁ ih₂ =>
    have hult := hu.lt_len
    have hwt := hu; rw [H_src.hasType_eq hult] at hwt
    rw [Heap.applyPHeap_sum] at happ
    rw [List.getElem?_eq_getElem hult] at happ
    cases hnd : H_src.nodes[u]'hult with
    | inj b t₁ t₂ c =>
      rw [hnd] at hwt happ
      simp only [PolyF.applyNorm_sum,
        NormTy.sum.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hwt
      cases b with
      | true =>
        dsimp only at happ
        have hm₁ : ∀ q ∈ H_src.polyIdChildren F₁ c,
            H.HasType (memo q) tyVtg ∧
              IsCompressedRepOf (H.unfold (memo q)) (H_src.unfold q) xTy :=
          fun q hq ↦ hmemo q (by
            rw [Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hult, hnd]; exact hq)
        cases ha : H_src.applyPHeap F₁ tyVtg memo c H with
        | none => simp [ha] at happ
        | some p =>
          rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
          split_ifs at happ with h1
          injection happ with heq; injection heq with hH hr; subst hH; subst hr
          have hpm₁ := ih₁ hsrc hc hm₁ ha
          let Hp := H₁.push (.inj true (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) r₁)
            (children_inj_lt h1)
          have hunf_p : Hp.unfold H₁.len =
              .inj true (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) (H₁.unfold r₁) := by
            rw [Hp.unfold_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
            dsimp only; rw [H₁.unfold_prefix_eq (H₁.prefix_push _ _) h1]
          have hunf_u : H_src.unfold u =
              .inj true (F₁.applyNorm xTy) (F₂.applyNorm xTy) (H_src.unfold c) := by
            rw [H_src.unfold_eq hult, hnd]
          exact Or.inl ⟨H₁.unfold r₁, H_src.unfold c, hunf_p, hunf_u, hpm₁⟩
      | false =>
        dsimp only at happ
        have hm₂ : ∀ q ∈ H_src.polyIdChildren F₂ c,
            H.HasType (memo q) tyVtg ∧
              IsCompressedRepOf (H.unfold (memo q)) (H_src.unfold q) xTy :=
          fun q hq ↦ hmemo q (by
            rw [Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hult, hnd]; exact hq)
        cases ha : H_src.applyPHeap F₂ tyVtg memo c H with
        | none => simp [ha] at happ
        | some p =>
          rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
          split_ifs at happ with h1
          injection happ with heq; injection heq with hH hr; subst hH; subst hr
          have hpm₂ := ih₂ hsrc hc hm₂ ha
          let Hp := H₁.push (.inj false (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) r₁)
            (children_inj_lt h1)
          have hunf_p : Hp.unfold H₁.len =
              .inj false (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) (H₁.unfold r₁) := by
            rw [Hp.unfold_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
            dsimp only; rw [H₁.unfold_prefix_eq (H₁.prefix_push _ _) h1]
          have hunf_u : H_src.unfold u =
              .inj false (F₁.applyNorm xTy) (F₂.applyNorm xTy) (H_src.unfold c) := by
            rw [H_src.unfold_eq hult, hnd]
          exact Or.inr ⟨H₁.unfold r₁, H_src.unfold c, hunf_p, hunf_u, hpm₂⟩
    | _ => rw [hnd] at hwt; simp at hwt

/-! ### Reusable Sum and Product Combinators for `serializeExpr` / `serializePolyExpr` -/

private theorem serialize_sum_dp_poly {α₁ α₂ γ₁ γ₂ : NormTy} {f₁ f₂ : Expr}
    (hf₁ : HasTypeS1 [] f₁ (.arrow α₁ tyVtg)) (hf₂ : HasTypeS1 [] f₂ (.arrow α₂ tyVtg))
    (hdp₁ : IsPolyCostDP f₁ α₁) (hdp₂ : IsPolyCostDP f₂ α₂) :
    let eSum := Expr.lam 0 (.case (.var 0)
      1 (.app (eVtgInjRS1 true γ₁ γ₂).eraseRS1 (.app f₁ (.var 1)))
      2 (.app (eVtgInjRS1 false γ₁ γ₂).eraseRS1 (.app f₂ (.var 2))))
    HasTypeS1 [] eSum (.arrow (.sum α₁ α₂) tyVtg) ∧ IsPolyCostDP eSum (.sum α₁ α₂) := by
  intro eSum
  obtain ⟨ht_i1, ⟨q_i1, hq_i1⟩⟩ :=
    rs1_seq_s1_dp_poly (hasTypeRS1_eVtgInjRS1 true γ₁ γ₂ []) (seq_eVtgInjRS1 true γ₁ γ₂)
  obtain ⟨ht_i2, ⟨q_i2, hq_i2⟩⟩ :=
    rs1_seq_s1_dp_poly (hasTypeRS1_eVtgInjRS1 false γ₁ γ₂ []) (seq_eVtgInjRS1 false γ₁ γ₂)
  obtain ⟨q₁, hq₁⟩ := hdp₁
  obtain ⟨q₂, hq₂⟩ := hdp₂
  have hα₁ := hf₁.inhabited.1
  have hα₂ := hf₂.inhabited.1
  have hty : HasTypeS1 [] eSum (.arrow (.sum α₁ α₂) tyVtg) := by
    refine .lam (by simp [NormTy.isInhabited, hα₁, hα₂])
      (.case (.var (γ := .sum α₁ α₂) (by simp) (by simp [NormTy.isInhabited, hα₁, hα₂])) ?_ ?_)
    · exact .app (hasTypeS1_weaken_closed ht_i1 _)
        (.app (hasTypeS1_weaken_closed hf₁ _) (.var (by simp) hα₁))
    · exact .app (hasTypeS1_weaken_closed ht_i2 _)
        (.app (hasTypeS1_weaken_closed hf₂ _) (.var (by simp) hα₂))
  obtain ⟨r₁, hr₁⟩ := exists_poly_comp_nat q_i1 (Polynomial.X + q₁)
  obtain ⟨r₂, hr₂⟩ := exists_poly_comp_nat q_i2 (Polynomial.X + q₂)
  refine ⟨hty, Polynomial.C 6 + q₁ + q₂ + r₁ + r₂, fun H x₁ r₁_r htr r₀ H' c hdp ↦ ?_⟩
  dsimp only [eSum] at hdp
  cases hdp with
  | app hv hb =>
    cases hv with
    | var hlu _ =>
      simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
      cases hb with
      | case hv0 hnd hbr =>
        rename_i b_i t₁_i t₂_i a_i _
        cases hv0 with
        | var hlu0 _ =>
          simp only [Env.lookup_extend_self, Option.some.injEq] at hlu0; subst hlu0
          have hwt := htr; rw [H.hasType_eq htr.lt_len] at hwt
          rw [List.getElem?_eq_getElem htr.lt_len, Option.some.injEq] at hnd
          rw [hnd] at hwt; obtain ⟨heq_t, ha_ty⟩ := hwt
          injection heq_t with h1 h2; subst h1; subst h2
          have ha_sz : H.size a_i ≤ H.size r₁_r := by
            refine Finset.card_le_card fun u hu ↦ ?_
            simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
            refine ⟨H.reach_trans ?_ hu.1, hu.2⟩
            exact H.child_mem_reach (H.mem_reach_self htr.lt_len) htr.lt_len
              (by simp [hnd])
          cases b_i with
          | true =>
            simp only [↓reduceIte] at hbr ha_ty
            cases hbr with
            | app hf1_ev _ =>
              have hc_f1 := evalDP_app_closed_cost hf₁ hq₁
                (.var (by simp [Env.lookup_extend_self]) ha_ty.lt_len) ha_ty hf1_ev
              obtain ⟨ht_m, hsz_m⟩ := evalDP_app_closed_size_and_hasType hf₁ hq₁
                (.var (by simp [Env.lookup_extend_self]) ha_ty.lt_len) ha_ty hf1_ev
              have hc_i1 := evalDP_app_closed_cost ht_i1 hq_i1 hf1_ev ht_m (.app hf1_ev ‹_›)
              have hq1_le := Polynomial.eval_mono_nat q₁ ha_sz
              have hqi_le : q_i1.eval _ ≤ r₁.eval (H.size r₁_r) :=
                le_trans
                  (Polynomial.eval_mono_nat q_i1 (le_trans hsz_m (Nat.add_le_add ha_sz hq1_le)))
                  (by simpa using hr₁ (H.size r₁_r))
              simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbr ha_ty
            cases hbr with
            | app hf2_ev _ =>
              have hc_f2 := evalDP_app_closed_cost hf₂ hq₂
                (.var (by simp [Env.lookup_extend_self]) ha_ty.lt_len) ha_ty hf2_ev
              obtain ⟨ht_m, hsz_m⟩ := evalDP_app_closed_size_and_hasType hf₂ hq₂
                (.var (by simp [Env.lookup_extend_self]) ha_ty.lt_len) ha_ty hf2_ev
              have hc_i2 := evalDP_app_closed_cost ht_i2 hq_i2 hf2_ev ht_m (.app hf2_ev ‹_›)
              have hq2_le := Polynomial.eval_mono_nat q₂ ha_sz
              have hqi_le : q_i2.eval _ ≤ r₂.eval (H.size r₁_r) :=
                le_trans
                  (Polynomial.eval_mono_nat q_i2 (le_trans hsz_m (Nat.add_le_add ha_sz hq2_le)))
                  (by simpa using hr₂ (H.size r₁_r))
              simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

private theorem serialize_prod_dp_poly {α₁ α₂ γ₁ γ₂ : NormTy} {f₁ f₂ : Expr}
    (hf₁ : HasTypeS1 [] f₁ (.arrow α₁ tyVtg)) (hf₂ : HasTypeS1 [] f₂ (.arrow α₂ tyVtg))
    (hdp₁ : IsPolyCostDP f₁ α₁) (hdp₂ : IsPolyCostDP f₂ α₂) :
    let eProd := Expr.lam 0 (.app (eVtgPairRS1 γ₁ γ₂).eraseRS1
      (.pair (.app f₁ (.proj true (.var 0))) (.app f₂ (.proj false (.var 0)))))
    HasTypeS1 [] eProd (.arrow (.prod α₁ α₂) tyVtg) ∧ IsPolyCostDP eProd (.prod α₁ α₂) := by
  intro eProd
  obtain ⟨ht_pr, ⟨q_pr, hq_pr⟩⟩ :=
    rs1_seq_s1_dp_poly (hasTypeRS1_eVtgPairRS1 γ₁ γ₂ []) (seq_eVtgPairRS1 γ₁ γ₂)
  obtain ⟨q₁, hq₁⟩ := hdp₁
  obtain ⟨q₂, hq₂⟩ := hdp₂
  have hα₁ := hf₁.inhabited.1
  have hα₂ := hf₂.inhabited.1
  have hty : HasTypeS1 [] eProd (.arrow (.prod α₁ α₂) tyVtg) := by
    refine .lam (by simp [NormTy.isInhabited, hα₁, hα₂])
      (.app (hasTypeS1_weaken_closed ht_pr _) (.pair ?_ ?_))
    · exact .app (hasTypeS1_weaken_closed hf₁ _)
        (.proj (b := true) (.var (γ := .prod α₁ α₂) (by simp)
          (by simp [NormTy.isInhabited, hα₁, hα₂])))
    · exact .app (hasTypeS1_weaken_closed hf₂ _)
        (.proj (b := false) (.var (γ := .prod α₁ α₂) (by simp)
          (by simp [NormTy.isInhabited, hα₁, hα₂])))
  let q_arg := Polynomial.C 2 * Polynomial.X + q₁ + q₂
  obtain ⟨r_pr, hr_pr⟩ := exists_poly_comp_nat q_pr q_arg
  refine ⟨hty, Polynomial.C 10 + q₁ + q₂ + r_pr, fun H x₁ r₁_r htr r₀ H' c hdp ↦ ?_⟩
  dsimp only [eProd] at hdp
  cases hdp with
  | app hv hb =>
    cases hv with
    | var hlu _ =>
      simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
      cases hb with
      | app hpair_ev hbody_pr =>
        cases hpair_ev with
        | pair he1 he2 h1lt h2lt =>
          rename_i r₁_e H₁_e c₁_e r₂_e H₂_e c₂_e
          -- Invert `he1` and `he2` on `.proj`.
          have hwt := htr; rw [H.hasType_eq htr.lt_len] at hwt
          cases hnd : H.nodes[r₁_r]'htr.lt_len with
          | pair t₁ t₂ a b =>
            rw [hnd] at hwt; obtain ⟨⟨rfl, rfl⟩, ha_ty, hb_ty⟩ := hwt
            have ha_sz : H.size a ≤ H.size r₁_r := by
              refine Finset.card_le_card fun u hu ↦ ?_
              simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
              exact ⟨H.reach_trans (H.child_mem_reach (H.mem_reach_self htr.lt_len) htr.lt_len
                (by simp [hnd])) hu.1, hu.2⟩
            have hb_sz : H.size b ≤ H.size r₁_r := by
              refine Finset.card_le_card fun u hu ↦ ?_
              simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
              exact ⟨H.reach_trans (H.child_mem_reach (H.mem_reach_self htr.lt_len) htr.lt_len
                (by simp [hnd])) hu.1, hu.2⟩
            have hnd? : H.nodes[r₁_r]? = some (.pair α₁ α₂ a b) := by
              rw [List.getElem?_eq_getElem htr.lt_len, hnd]
            have hp1_ev : EvalDP (.proj true (.var 0)) (Env.extend [(x₁, r₁_r)] 0 r₁_r) H a H 2 :=
              .proj (.var (by simp) htr.lt_len) hnd?
            have hc1 := evalDP_app_closed_cost hf₁ hq₁ hp1_ev ha_ty he1
            obtain ⟨ht1_m, hsz1_m⟩ := evalDP_app_closed_size_and_hasType hf₁ hq₁ hp1_ev ha_ty he1
            have hp_H1 := he1.prefix_le
            have hnd1? : H₁_e.nodes[r₁_r]? = some (.pair α₁ α₂ a b) := by
              rw [hp_H1.getElem?_eq htr.lt_len]; exact hnd?
            have hp2_ev : EvalDP (.proj false (.var 0)) (Env.extend [(x₁, r₁_r)] 0 r₁_r)
                H₁_e b H₁_e 2 :=
              .proj (.var (by simp) (Nat.lt_of_lt_of_le htr.lt_len hp_H1.len_le)) hnd1?
            have hb_ty1 := hb_ty.mono hp_H1
            have hc2 := evalDP_app_closed_cost hf₂ hq₂ hp2_ev hb_ty1 he2
            obtain ⟨ht2_m, hsz2_m⟩ := evalDP_app_closed_size_and_hasType hf₂ hq₂ hp2_ev hb_ty1 he2
            have hp_H2 := he2.prefix_le
            have hb_sz1 : H₁_e.size b = H.size b := by
              simp only [Heap.size_eq_card_cVerts, H.cVerts_prefix_eq hp_H1 hb_ty.lt_len]
            -- Bound size of the pushed pair node.
            set Hp := H₂_e.push (.pair (H₂_e.nodeTy r₁_e) (H₂_e.nodeTy r₂_e) r₁_e r₂_e)
              (children_pair_lt h1lt h2lt)
            have hp_H2_push : H₂_e.Prefix Hp :=
              H₂_e.prefix_push (.pair (H₂_e.nodeTy r₁_e) (H₂_e.nodeTy r₂_e) r₁_e r₂_e)
                (children_pair_lt h1lt h2lt)
            have hp_H1_Hp : H₁_e.Prefix Hp := Heap.prefix_trans hp_H2 hp_H2_push
            have ht_p : Hp.HasType H₂_e.len (.prod tyVtg tyVtg) := by
              rw [Hp.hasType_eq (H₂_e.lt_len_push _ _), Heap.getElem_push_self]
              have ht1' := ht1_m.mono hp_H2
              have hnt1 : H₂_e.nodeTy r₁_e = tyVtg := H₂_e.nodeTy_eq_of_hasType ht1'
              have hnt2 : H₂_e.nodeTy r₂_e = tyVtg := H₂_e.nodeTy_eq_of_hasType ht2_m
              rw [hnt1, hnt2]
              exact ⟨rfl, ht1'.mono hp_H2_push, ht2_m.mono hp_H2_push⟩
            have hsz_p : Hp.size H₂_e.len ≤ H₁_e.size r₁_e + H₂_e.size r₂_e := by
              have hsub : Hp.cVerts H₂_e.len ⊆ H₁_e.cVerts r₁_e ∪ H₂_e.cVerts r₂_e := by
                intro u hu
                simp only [Heap.cVerts_eq_filter, Finset.mem_filter, Finset.mem_union] at hu ⊢
                rw [Hp.reach_eq (H₂_e.lt_len_push _ _), Heap.getElem_push_self] at hu
                simp only [Finset.mem_insert, Finset.mem_union] at hu
                rcases hu.1 with rfl | h1 | h2
                · simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self] at hu
                · rw [H₁_e.reach_prefix_eq hp_H1_Hp ht1_m.lt_len] at h1
                  refine Or.inl ⟨h1, ?_⟩
                  have hlt_u := H₁_e.reach_lt_len ht1_m.lt_len h1
                  have heq_c : Hp.isConstr u = H₁_e.isConstr u := by
                    simp [Heap.isConstr_eq_getElem?, hp_H1_Hp.getElem?_eq hlt_u]
                  rw [← heq_c]; exact hu.2
                · rw [H₂_e.reach_prefix_eq hp_H2_push ht2_m.lt_len] at h2
                  refine Or.inr ⟨h2, ?_⟩
                  have hlt_u := H₂_e.reach_lt_len ht2_m.lt_len h2
                  have heq_c : Hp.isConstr u = H₂_e.isConstr u := by
                    simp [Heap.isConstr_eq_getElem?, hp_H2_push.getElem?_eq hlt_u]
                  rw [← heq_c]; exact hu.2
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hc_pr := evalDP_app_closed_cost ht_pr hq_pr (.pair he1 he2 h1lt h2lt) ht_p
              (.app (.pair he1 he2 h1lt h2lt) hbody_pr)
            change _ ≤ _ + q_pr.eval (Hp.size H₂_e.len) at hc_pr
            have hq1_le := Polynomial.eval_mono_nat q₁ ha_sz
            have hq2_le : q₂.eval (H.size b) ≤ q₂.eval (H.size r₁_r) :=
              Polynomial.eval_mono_nat q₂ hb_sz
            rw [hb_sz1] at hc2 hsz2_m
            have hsz_arg_le : Hp.size H₂_e.len ≤ q_arg.eval (H.size r₁_r) := by
              simp only [q_arg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X]
              omega
            have hpr_le : q_pr.eval (Hp.size H₂_e.len) ≤ r_pr.eval (H.size r₁_r) :=
              le_trans (Polynomial.eval_mono_nat q_pr hsz_arg_le) (hr_pr (H.size r₁_r))
            simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
          | _ => rw [hnd] at hwt; simp at hwt

private theorem evalVal_eVtgInjS1 (b : Bool) (γ₁ γ₂ : NormTy) {e : Expr} {ρ : ValEnv}
    {nodes : List VNode} (he : EvalVal e ρ (encVtgNodes nodes)) :
    EvalVal (.app (eVtgInjRS1 b γ₁ γ₂).eraseRS1 e) ρ
      (encVtgNodes (nodes ++ [.inj b γ₁ γ₂ (nodes.length - 1)])) :=
  evalVal_app_closed_of_var0
    (by simpa using (hasTypeRS1_eVtgInjRS1 b γ₁ γ₂ []).erase_hasTypeS1) he
    (evalVal_eVtgInjRS1 b γ₁ γ₂ (EvalVal.var (x := 0) (ρ := [(0, encVtgNodes nodes)])
      (v := encVtgNodes nodes) (by simp))).eraseRS1

private theorem evalVal_eVtgMuS1 (P : PolyF) {e : Expr} {ρ : ValEnv}
    {nodes : List VNode} (he : EvalVal e ρ (encVtgNodes nodes)) :
    EvalVal (.app (eVtgMuRS1 P).eraseRS1 e) ρ
      (encVtgNodes (nodes ++ [.constr P (nodes.length - 1)])) :=
  evalVal_app_closed_of_var0
    (by simpa using (hasTypeRS1_eVtgMuRS1 P []).erase_hasTypeS1) he
    (evalVal_eVtgMuRS1 P (EvalVal.var (x := 0) (ρ := [(0, encVtgNodes nodes)])
      (v := encVtgNodes nodes) (by simp))).eraseRS1

private theorem evalVal_eVtgPairS1 (γ₁ γ₂ : NormTy) {H₁ H₂ : Heap} {e : Expr} {ρ : ValEnv}
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len)
    (he : EvalVal e ρ (.pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes))) :
    EvalVal (.app (eVtgPairRS1 γ₁ γ₂).eraseRS1 e) ρ
      (encVtgNodes (compressNodes (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).nodes
        (H₁.len + H₂.len))) :=
  evalVal_app_closed_of_var0
    (by simpa [RTy.toNorm_ofNorm] using
      (hasTypeRS1_eVtgPairRS1 γ₁ γ₂ []).erase_hasTypeS1)
    he
    (evalVal_eVtgPairRS1 γ₁ γ₂ h₁ h₂
      (EvalVal.var (x := 0)
        (ρ := [(0, .pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes))])
        (v := .pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes))
        (by simp))).eraseRS1

/-! ### `S₁⁻` Serialization Functions (`serializeExpr`, `serializePolyExpr`) -/

mutual
  /-- Closed `S₁⁻` serialization function `serializeExpr γ : γ → tyVtg`
  (Lemma `l:compress`, `ms.tex:2489-2581`). -/
  @[expose] def serializeExpr : NormTy → Expr
    | .unit => eVtgUnitRS1.eraseRS1
    | .sum γ₁ γ₂ =>
      .lam 0 (.case (.var 0)
        1 (.app (eVtgInjRS1 true γ₁ γ₂).eraseRS1 (.app (serializeExpr γ₁) (.var 1)))
        2 (.app (eVtgInjRS1 false γ₁ γ₂).eraseRS1 (.app (serializeExpr γ₂) (.var 2))))
    | .prod γ₁ γ₂ =>
      .lam 0 (.app (eVtgPairRS1 γ₁ γ₂).eraseRS1
        (.pair (.app (serializeExpr γ₁) (.proj true (.var 0)))
          (.app (serializeExpr γ₂) (.proj false (.var 0)))))
    | .mu P =>
      .lam 0 (.fold P tyVtg
        (.lam 1 (.app (eVtgMuRS1 P).eraseRS1 (.app (serializePolyExpr P (.mu P)) (.var 1))))
        (.var 0))

  /-- Closed `S₁⁻` helper `serializePolyExpr P xTy : P(tyVtg) → tyVtg` combining serialized `id`
  sub-VTGs with freshly serialized `const` sub-values across a polynomial functor `P`. -/
  @[expose] def serializePolyExpr : PolyF → NormTy → Expr
    | .id, _ => .lam 0 (.var 0)
    | .const c, _ => serializeExpr c
    | .sum P₁ P₂, xTy =>
      .lam 0 (.case (.var 0)
        1 (.app (eVtgInjRS1 true (P₁.applyNorm xTy) (P₂.applyNorm xTy)).eraseRS1
            (.app (serializePolyExpr P₁ xTy) (.var 1)))
        2 (.app (eVtgInjRS1 false (P₁.applyNorm xTy) (P₂.applyNorm xTy)).eraseRS1
            (.app (serializePolyExpr P₂ xTy) (.var 2))))
    | .prod P₁ P₂, xTy =>
      .lam 0 (.app (eVtgPairRS1 (P₁.applyNorm xTy) (P₂.applyNorm xTy)).eraseRS1
        (.pair (.app (serializePolyExpr P₁ xTy) (.proj true (.var 0)))
          (.app (serializePolyExpr P₂ xTy) (.proj false (.var 0)))))
end

/-- Mutual specification of `serializeExpr` and `serializePolyExpr`:
`S₁⁻` typing, `EvalVal` compressed-representation correctness, and DP-poly-cost. -/
theorem serializeExpr_spec_mutual :
    (∀ γ : NormTy, γ.isInhabited = true →
      HasTypeS1 [] (serializeExpr γ) (.arrow γ tyVtg) ∧
      (∀ t : ValTree, t.HasType γ →
        ∃ L : ValTree, EvalVal (.app (serializeExpr γ) (.var 0)) [(0, t)] L ∧
          IsCompressedRepOf L t γ) ∧
      IsPolyCostDP (serializeExpr γ) γ) ∧
    (∀ P : PolyF, P.constsInhabited = true → ∀ xTy : NormTy,
      HasTypeS1 [] (serializePolyExpr P xTy) (.arrow (P.applyNorm tyVtg) tyVtg) ∧
      (∀ t_vtg t_orig : ValTree, PolyMatchesRep P xTy t_vtg t_orig →
        ∃ L : ValTree, EvalVal (.app (serializePolyExpr P xTy) (.var 0)) [(0, t_vtg)] L ∧
          IsCompressedRepOf L t_orig (P.applyNorm xTy)) ∧
      IsPolyCostDP (serializePolyExpr P xTy) (P.applyNorm tyVtg)) := by
  let M1 : NormTy → Prop := fun γ ↦ γ.isInhabited = true →
    HasTypeS1 [] (serializeExpr γ) (.arrow γ tyVtg) ∧
    (∀ t : ValTree, t.HasType γ →
      ∃ L : ValTree, EvalVal (.app (serializeExpr γ) (.var 0)) [(0, t)] L ∧
        IsCompressedRepOf L t γ) ∧
    IsPolyCostDP (serializeExpr γ) γ
  let M2 : PolyF → Prop := fun P ↦ P.constsInhabited = true → ∀ xTy : NormTy,
    HasTypeS1 [] (serializePolyExpr P xTy) (.arrow (P.applyNorm tyVtg) tyVtg) ∧
    (∀ t_vtg t_orig : ValTree, PolyMatchesRep P xTy t_vtg t_orig →
      ∃ L : ValTree, EvalVal (.app (serializePolyExpr P xTy) (.var 0)) [(0, t_vtg)] L ∧
        IsCompressedRepOf L t_orig (P.applyNorm xTy)) ∧
    IsPolyCostDP (serializePolyExpr P xTy) (P.applyNorm tyVtg)
  have hunit : M1 .unit := by
    intro _
    obtain ⟨hty, hdp⟩ := rs1_seq_s1_dp_poly (hasTypeRS1_eVtgUnitRS1 []) seq_eVtgUnitRS1
    refine ⟨hty, fun t ht ↦ ?_, hdp⟩
    cases ht
    refine ⟨encVtgNodes [.unit], ?_, ?_⟩
    · exact (evalVal_eVtgUnitRS1 (EvalVal.var (x := 0) (v := .unit)
        (by simp))).eraseRS1
    · let v := Vtg.ofValTree .unit .unit .unit
      have hunf : v.unfold = .unit := (Heap.allocTree_spec Heap.empty .unit).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr (vtgCompressedRep_unit (v := v) rfl)
      rwa [hunf] at hrep
  have hmu : ∀ P : PolyF, M2 P → M1 (.mu P) := by
    intro P ihP hmu_inh
    have hmu' := hmu_inh; simp only [NormTy.isInhabited, Bool.and_eq_true] at hmu'
    obtain ⟨hty_P, hev_P, ⟨q_P, hq_P⟩⟩ := ihP hmu'.2 (.mu P)
    obtain ⟨hty_mu, ⟨q_mu, hq_mu⟩⟩ :=
      rs1_seq_s1_dp_poly (hasTypeRS1_eVtgMuRS1 P []) (seq_eVtgMuRS1 P)
    have hP_inh : (P.applyNorm tyVtg).isInhabited = true :=
      PolyF.isInhabited_applyNorm hmu'.2 isInhabited_tyVtg
    have hty_ser : HasTypeS1 [] (serializeExpr (.mu P)) (.arrow (.mu P) tyVtg) := by
      refine .lam hmu_inh (.fold hmu_inh ?_ (.var (by simp) hmu_inh))
      refine .lam hP_inh ?_
      exact .app (hasTypeS1_weaken_closed hty_mu _)
        (.app (hasTypeS1_weaken_closed hty_P _) (.var (by simp) hP_inh))
    let body_mu := Expr.app (eVtgMuRS1 P).eraseRS1 (.app (serializePolyExpr P (.mu P)) (.var 1))
    have hbody_step : ∀ (ρ : ValEnv) (w_vtg w_orig : ValTree),
        PolyMatchesRep P (.mu P) w_vtg w_orig →
        ∃ L : ValTree, EvalVal body_mu (ρ.extend 1 w_vtg) L ∧
          IsCompressedRepOf L (.constr P w_orig) (.mu P) := by
      intro ρ w_vtg w_orig hpm
      obtain ⟨L_c, hev_c, H_c, hLc, hpos_c, hunf_c, hty_c, hms_c, hall_c⟩ := hev_P w_vtg w_orig hpm
      subst hLc
      have hev_p := evalVal_app_closed_of_var0 hty_P
        (EvalVal.var (x := 1) (ρ := ρ.extend 1 w_vtg) (v := w_vtg) (by simp)) hev_c
      have hev_mu := evalVal_eVtgMuS1 P hev_p
      have hw_ty : (ValTree.constr P w_orig).HasType (.mu P) :=
        .constr (by rw [← hunf_c]; exact H_c.hasType_unfold hty_c)
      let vw := Vtg.ofValTree (.constr P w_orig) (.mu P) hw_ty
      have hunf_vw : vw.unfold = .constr P w_orig := (Heap.allocTree_spec Heap.empty _).1
      have hcomp := vtgCompressedRep_push_constr (w := vw) hpos_c hms_c hall_c hty_c rfl
        (by rw [hunf_vw, hunf_c])
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr hcomp
      rw [hunf_vw] at hrep
      exact ⟨_, hev_mu, hrep⟩
    have hev_ser : ∀ t : ValTree, t.HasType (.mu P) →
        ∃ L : ValTree, EvalVal (.app (serializeExpr (.mu P)) (.var 0)) [(0, t)] L ∧
          IsCompressedRepOf L t (.mu P) := by
      intro t ht
      have hfold_gen : ∀ (n : ℕ) (u : ValTree), u.nodeSize ≤ n → u.HasType (.mu P) →
          ∃ L : ValTree, EvalValFold P tyVtg 1 body_mu [(0, t), (0, t)] u L ∧
            IsCompressedRepOf L u (.mu P) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro u hns hu
          cases hu with
          | @constr _ c hc =>
            have happ_P : ∀ (F : PolyF) (w : ValTree), w.nodeSize ≤ c.nodeSize →
                w.HasType (F.applyNorm (.mu P)) →
                ∃ w_vtg : ValTree,
                  EvalValApplyP P F tyVtg 1 body_mu [(0, t), (0, t)] w w_vtg ∧
                  PolyMatchesRep F (.mu P) w_vtg w := by
              intro F
              induction F using PolyF.recOn' with
              | id =>
                intro w hwn hw
                obtain ⟨Lw, hfw, hrepw⟩ := ih c.nodeSize
                  (by simp only [
                        ValTree.nodeSize_constr] at hns; omega) w hwn hw
                exact ⟨Lw, .id hfw, hrepw⟩
              | const A =>
                intro w _ hw; exact ⟨w, .const, rfl, hw⟩
              | sum F₁ F₂ ih₁ ih₂ =>
                intro w hwn hw
                cases hw with
                | inj_left hw₁ =>
                  obtain ⟨w₁', ha₁, hpm₁⟩ :=
                    ih₁ _ (by simp only [ValTree.nodeSize_inj] at hwn; omega) hw₁
                  exact ⟨.inj true (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) w₁',
                    .sum (b := true) ha₁, Or.inl ⟨w₁', _, rfl, rfl, hpm₁⟩⟩
                | inj_right hw₂ =>
                  obtain ⟨w₂', ha₂, hpm₂⟩ :=
                    ih₂ _ (by simp only [ValTree.nodeSize_inj] at hwn; omega) hw₂
                  exact ⟨.inj false (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) w₂',
                    .sum (b := false) ha₂, Or.inr ⟨w₂', _, rfl, rfl, hpm₂⟩⟩
              | prod F₁ F₂ ih₁ ih₂ =>
                intro w hwn hw
                cases hw with
                | pair hw₁ hw₂ =>
                  obtain ⟨w₁', ha₁, hpm₁⟩ :=
                    ih₁ _ (by simp only [
                                ValTree.nodeSize_pair] at hwn; omega) hw₁
                  obtain ⟨w₂', ha₂, hpm₂⟩ :=
                    ih₂ _ (by simp only [
                                ValTree.nodeSize_pair] at hwn; omega) hw₂
                  exact ⟨.pair (F₁.applyNorm tyVtg) (F₂.applyNorm tyVtg) w₁' w₂',
                    .prod ha₁ ha₂, ⟨w₁', w₂', _, _, rfl, rfl, hpm₁, hpm₂⟩⟩
            obtain ⟨c_vtg, happ_c, hpm_c⟩ := happ_P P c (le_refl _) hc
            obtain ⟨L, hbody_ev, hrep_u⟩ := hbody_step [(0, t), (0, t)] c_vtg c hpm_c
            exact ⟨L, .constr happ_c hbody_ev, hrep_u⟩
      obtain ⟨L, hfl, hrep⟩ := hfold_gen t.nodeSize t (le_refl _) ht
      exact ⟨L, .app (.var (by simp)) (.fold (.var (by simp)) hfl),
        hrep⟩
    -- DP-poly-cost for `serializeExpr (.mu P)`:
    let q_arg := Polynomial.X + Polynomial.C P.degree * repSizePoly (.mu P)
    obtain ⟨r_P, hr_P⟩ := exists_poly_comp_nat q_P q_arg
    obtain ⟨r_mu, hr_mu⟩ := exists_poly_comp_nat q_mu (q_arg + r_P)
    let Q_step := Polynomial.C 2 + r_P + r_mu
    refine ⟨hty_ser, hev_ser, Polynomial.C 4 + Polynomial.X * (Polynomial.C 1 + Q_step),
      fun H x₁ r₁ hr₁ r₀ H' c hdp ↦ ?_⟩
    cases hdp with
    | app hv hb =>
      cases hv with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
        cases hb with
        | fold hv0 hfold hr₁_rec =>
          cases hv0 with
          | var hlu0 _ =>
            simp only [Env.lookup_extend_self, Option.some.injEq] at hlu0; subst hlu0
            -- Strong invariant over the remaining sorted list `ws` of `recNodes`.
            have hfold_inv : ∀ (ws : List ℕ) {H_cur H_fin : Heap} {memo memo' : ℕ → ℕ} {c_f : ℕ},
                EvalDPFold H P tyVtg 1 body_mu (Env.extend [(x₁, r₁)] 0 r₁) ws
                  H_cur memo memo' H_fin c_f →
                H.Prefix H_cur →
                ws.Pairwise (· < ·) →
                (∀ w ∈ ws, w ∈ H.recNodes P r₁) →
                (∀ u ∈ H.recNodes P r₁, u ∉ ws →
                  H_cur.HasType (memo u) tyVtg ∧
                  IsCompressedRepOf (H_cur.unfold (memo u)) (H.unfold u) (.mu P)) →
                c_f ≤ ws.length * (1 + Q_step.eval (H.size r₁)) := by
              intro ws
              induction ws with
              | nil =>
                intro H_cur H_fin memo memo' c_f hf _ _ _ _
                cases hf; simp
              | cons w rest ih =>
                intro H_cur H_fin memo memo' c_f hf hp_cur hpw hsub_rec hmemo_done
                cases hf with
                | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w c_step _ _ c_rest c_w
                    hnd_w happ_w hstep_ev hrest_ev =>
                  have hw_rec : w ∈ H.recNodes P r₁ := hsub_rec w List.mem_cons_self
                  obtain ⟨hw_ty, c_w', hnd_w', hch_spec⟩ := H.recNodes_spec hr₁ w hw_rec
                  have hc_eq : c_w' = c_w := by
                    rw [hnd_w'] at hnd_w; injection hnd_w with heq; exact (VNode.constr.inj heq).2
                  subst c_w'
                  have hw_lt : w < H.len := hw_ty.lt_len
                  have hwt_w := hw_ty; rw [H.hasType_eq hw_lt] at hwt_w
                  rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd_w
                  rw [hnd_w] at hwt_w; obtain ⟨_, hc_w_ty⟩ := hwt_w
                  have hch_done : ∀ q ∈ H.polyIdChildren P c_w,
                      H_cur.HasType (memo q) tyVtg ∧
                      IsCompressedRepOf (H_cur.unfold (memo q)) (H.unfold q) (.mu P) := by
                    intro q hq
                    obtain ⟨hq_lt_w, hq_rec⟩ := hch_spec q hq
                    have hq_not_ws : q ∉ w :: rest := by
                      intro hmem
                      rcases List.mem_cons.mp hmem with rfl | hqr
                      · omega
                      · have := (List.pairwise_cons.mp hpw).1 q hqr; omega
                    exact hmemo_done q hq_rec hq_not_ws
                  -- Bound `H_arg.size r_arg` via `applyPHeap` and `lemma_rep_size_bnd`.
                  obtain ⟨hp_arg, hr_arg_lt, _, hcv_arg⟩ :=
                    H.applyPHeap_prefix_and_cVerts hp_cur hc_w_ty.lt_len
                      (fun q hq ↦ (hch_done q hq).1.lt_len) happ_w
                  obtain ⟨H_arg', r_arg', happ_w', _, hr_arg_ty, _, _⟩ :=
                    H.applyPHeap_spec hp_cur hc_w_ty (fun q hq ↦ (hch_done q hq).1)
                  rw [happ_w] at happ_w'; injection happ_w' with heq; injection heq with hHa hrr
                  subst hHa; subst hrr
                  have hcw_reach : c_w ∈ H.reach r₁ :=
                    H.child_mem_reach
                      (Finset.mem_filter.mp (H.recNodes_subset_cVerts P r₁ hw_rec)).1
                      hw_lt (by simp [hnd_w])
                  have hcw_sz : H.size c_w ≤ H.size r₁ := by
                    refine Finset.card_le_card fun x hx ↦ ?_
                    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hx ⊢
                    exact ⟨H.reach_trans hcw_reach hx.1, hx.2⟩
                  have hbi_le : ((H.polyIdChildren P c_w).biUnion
                      (fun q ↦ H_cur.cVerts (memo q))).card ≤
                      P.degree * (repSizePoly (.mu P)).eval (H.size r₁) := by
                    refine le_trans Finset.card_biUnion_le ?_
                    have hsum_le : ∑ q ∈ H.polyIdChildren P c_w, (H_cur.cVerts (memo q)).card ≤
                        (H.polyIdChildren P c_w).card * (repSizePoly (.mu P)).eval (H.size r₁) := by
                      have h1 : ∑ q ∈ H.polyIdChildren P c_w, (H_cur.cVerts (memo q)).card ≤
                          ∑ _q ∈ H.polyIdChildren P c_w, (repSizePoly (.mu P)).eval (H.size r₁) :=
                        Finset.sum_le_sum fun q hq ↦ by
                          have hq_rec := (hch_spec q hq).2
                          have hq_reach :=
                            (Finset.mem_filter.mp (H.recNodes_subset_cVerts P r₁ hq_rec)).1
                          exact size_le_repSizePoly_of_isCompressedRepOf hq_reach
                            (H.recNodes_spec hr₁ q hq_rec).1 (hch_done q hq).2 (hch_done q hq).1
                      simpa [Finset.sum_const, smul_eq_mul] using h1
                    exact le_trans hsum_le (Nat.mul_le_mul_right _
                      (H.card_polyIdChildren_le_degree P c_w))
                  have harg_sz : H_arg.size r_arg ≤ q_arg.eval (H.size r₁) := by
                    have h1 := le_trans (Finset.card_le_card hcv_arg) (Finset.card_union_le _ _)
                    simp only [q_arg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                      Polynomial.eval_X, Heap.size_eq_card_cVerts] at h1 hcw_sz hbi_le ⊢
                    omega
                  -- Bound `c_step` using `evalDP_app_closed_cost` twice!
                  dsimp only [body_mu] at hstep_ev
                  cases hstep_ev with
                  | app hserP_ev hmu_body =>
                    rename_i r₁_m H₁_m c₁_m c₂_m
                    have hc_P := evalDP_app_closed_cost hty_P hq_P
                      (.var (by simp [Env.lookup_extend_self]) hr_arg_ty.lt_len) hr_arg_ty hserP_ev
                    obtain ⟨ht_mid, hsz_mid⟩ := evalDP_app_closed_size_and_hasType hty_P hq_P
                      (.var (by simp [Env.lookup_extend_self]) hr_arg_ty.lt_len) hr_arg_ty hserP_ev
                    have hc_mu := evalDP_app_closed_cost hty_mu hq_mu hserP_ev ht_mid
                      (.app hserP_ev hmu_body)
                    have hrP_bd : q_P.eval (H_arg.size r_arg) ≤ r_P.eval (H.size r₁) :=
                      le_trans (Polynomial.eval_mono_nat q_P harg_sz) (hr_P (H.size r₁))
                    have hmid_bd : H₁_m.size r₁_m ≤ (q_arg + r_P).eval (H.size r₁) := by
                      simp only [Polynomial.eval_add]
                      exact le_trans hsz_mid (Nat.add_le_add harg_sz hrP_bd)
                    have hrmu_bd : q_mu.eval (H₁_m.size r₁_m) ≤ r_mu.eval (H.size r₁) :=
                      le_trans (Polynomial.eval_mono_nat q_mu hmid_bd) (hr_mu (H.size r₁))
                    have hc_step_le : 1 + c₁_m + c₂_m ≤ Q_step.eval (H.size r₁) := by
                      simp only [Q_step, Polynomial.eval_add, Polynomial.eval_C]; omega
                    -- Show `r_w` is a well-typed compressed rep of `H.unfold w`!
                    have hbody_ctx : HasTypeS1 [(1, P.applyNorm tyVtg)] body_mu (.ground tyVtg) :=
                      .app (hasTypeS1_weaken_closed hty_mu _)
                        (.app (hasTypeS1_weaken_closed hty_P _)
                          (.var (by simp) hP_inh))
                    have hwt_arg : Env.WellTyped H_arg [(1, P.applyNorm tyVtg)] [(1, r_arg)] := by
                      intro y τ hly
                      simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hly
                      split_ifs at hly with hy1
                      subst hy1; injection hly with hτ; subst hτ
                      exact ⟨r_arg, by simp, hr_arg_ty⟩
                    have hstep_1 :
                        EvalDP body_mu [(1, r_arg)] H_arg r_w H_next (1 + c₁_m + c₂_m) :=
                      EvalDP.env_congr_mutual.1 (EvalDP.app hserP_ev hmu_body) fun y hy ↦ by
                        obtain ⟨_, hl⟩ := hasTypeS1_fv_mem hbody_ctx y hy
                        simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hl; split_ifs at hl with hy1
                        subst hy1; simp
                    obtain ⟨r_w', H_n', c_s', hdp_w', hr_w'_ty⟩ :=
                      EvalDP.totality_and_hasType_S1 hbody_ctx hwt_arg
                    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det hstep_1 hdp_w'
                    have hev_rw := hstep_1.toEvalVal_S1 hbody_ctx hwt_arg
                    have hpm_w := polyMatchesRep_of_applyPHeap hp_cur hc_w_ty hch_done happ_w
                    obtain ⟨L_w, hev_Lw, hrep_Lw⟩ :=
                      hbody_step [] (H_arg.unfold r_arg) (H.unfold c_w) hpm_w
                    have hunf_w_eq : H.unfold w = .constr P (H.unfold c_w) := by
                      rw [H.unfold_eq hw_lt, hnd_w]
                    have hdet_w : H_next.unfold r_w = L_w := by
                      refine EvalVal.det hev_rw ?_
                      simpa [ValEnv.extend_eq_cons] using hev_Lw
                    have hrep_rw : IsCompressedRepOf (H_next.unfold r_w) (H.unfold w) (.mu P) := by
                      rw [hdet_w, hunf_w_eq]; exact hrep_Lw
                    have hp_step_tot : H_cur.Prefix H_next :=
                      Heap.prefix_trans hp_arg (EvalDP.app hserP_ev hmu_body).prefix_le
                    have hrest_bd := ih hrest_ev (Heap.prefix_trans hp_cur hp_step_tot)
                      (List.pairwise_cons.mp hpw).2
                      (fun u hu ↦ hsub_rec u (List.mem_cons_of_mem _ hu))
                      (fun u hu_rec hu_not ↦ by
                        by_cases huw : u = w
                        · subst huw
                          simp only [Function.update_self]
                          exact ⟨hr_w'_ty, hrep_rw⟩
                        · simp only [Function.update_of_ne huw]
                          have hu_not_ws : u ∉ w :: rest := by
                            simp only [List.mem_cons, not_or]; exact ⟨huw, hu_not⟩
                          obtain ⟨htu, hru⟩ := hmemo_done u hu_rec hu_not_ws
                          exact ⟨htu.mono hp_step_tot,
                            by rwa [H_cur.unfold_prefix_eq hp_step_tot htu.lt_len]⟩)
                    simp only [List.length_cons, Nat.succ_mul]
                    omega
            have hpw : ((H.recNodes P r₁).sort (· ≤ ·)).Pairwise (· < ·) := by
              have hle := Finset.pairwise_sort (H.recNodes P r₁) (· ≤ ·)
              have hnd := Finset.sort_nodup (H.recNodes P r₁) (· ≤ ·)
              exact List.Pairwise.imp₂ (fun _ _ h1 h2 ↦ lt_of_le_of_ne h1 h2) hle hnd
            have hcf_le := hfold_inv ((H.recNodes P r₁).sort (· ≤ ·)) hfold (Heap.prefix_refl H)
              hpw (fun w hw ↦ (Finset.mem_sort _).mp hw)
              (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot)
            have hlen_le : ((H.recNodes P r₁).sort (· ≤ ·)).length ≤ H.size r₁ := by
              rw [Finset.length_sort]
              exact Finset.card_le_card (H.recNodes_subset_cVerts P r₁)
            have hmul_le := Nat.mul_le_mul_right (1 + Q_step.eval (H.size r₁)) hlen_le
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            omega
  have hsum : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.sum γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    obtain ⟨hty₁, hev₁, hdp₁⟩ := ih₁ hinh.1
    obtain ⟨hty₂, hev₂, hdp₂⟩ := ih₂ hinh.2
    obtain ⟨hty, hdp⟩ := serialize_sum_dp_poly (γ₁ := γ₁) (γ₂ := γ₂) hty₁ hty₂ hdp₁ hdp₂
    refine ⟨hty, fun t ht ↦ ?_, hdp⟩
    cases ht with
    | inj_left hu =>
      rename_i u
      obtain ⟨L₁, hev_u, H₁, rfl, hpos₁, hunf₁, hty₁', hms₁, hall₁⟩ := hev₁ u hu
      let ρs := ValEnv.extend (ValEnv.extend [(0, ValTree.inj true γ₁ γ₂ u)] 0
        (ValTree.inj true γ₁ γ₂ u)) 1 u
      have hev_app := evalVal_app_closed_of_var0 hty₁
        (EvalVal.var (x := 1) (ρ := ρs) (v := u) (by simp [ρs])) hev_u
      have hev_inj := evalVal_eVtgInjS1 true γ₁ γ₂ hev_app
      let w := Vtg.ofValTree (.inj true γ₁ γ₂ u) (.sum γ₁ γ₂) (.inj_left hu)
      have hunf_w : w.unfold = .inj true γ₁ γ₂ u := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := true) hpos₁ hms₁ hall₁ hty₁' rfl
          (by rw [hunf_w, hunf₁]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (.var (by simp))
        (evalVal_case_true (.var (x := 0) (v := .inj true γ₁ γ₂ u) (by simp)) hev_inj), hrep⟩
    | inj_right hu =>
      rename_i u
      obtain ⟨L₂, hev_u, H₂, rfl, hpos₂, hunf₂, hty₂', hms₂, hall₂⟩ := hev₂ u hu
      let ρs := ValEnv.extend (ValEnv.extend [(0, ValTree.inj false γ₁ γ₂ u)] 0
        (ValTree.inj false γ₁ γ₂ u)) 2 u
      have hev_app := evalVal_app_closed_of_var0 hty₂
        (EvalVal.var (x := 2) (ρ := ρs) (v := u) (by simp [ρs])) hev_u
      have hev_inj := evalVal_eVtgInjS1 false γ₁ γ₂ hev_app
      let w := Vtg.ofValTree (.inj false γ₁ γ₂ u) (.sum γ₁ γ₂) (.inj_right hu)
      have hunf_w : w.unfold = .inj false γ₁ γ₂ u := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := false) hpos₂ hms₂ hall₂ hty₂' rfl
          (by rw [hunf_w, hunf₂]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (.var (by simp))
        (evalVal_case_false (.var (x := 0) (v := .inj false γ₁ γ₂ u) (by simp)) hev_inj), hrep⟩
  have hprod : ∀ γ₁ γ₂ : NormTy, M1 γ₁ → M1 γ₂ → M1 (.prod γ₁ γ₂) := by
    intro γ₁ γ₂ ih₁ ih₂ hinh
    simp only [NormTy.isInhabited, Bool.and_eq_true] at hinh
    obtain ⟨hty₁, hev₁, hdp₁⟩ := ih₁ hinh.1
    obtain ⟨hty₂, hev₂, hdp₂⟩ := ih₂ hinh.2
    obtain ⟨hty, hdp⟩ := serialize_prod_dp_poly (γ₁ := γ₁) (γ₂ := γ₂) hty₁ hty₂ hdp₁ hdp₂
    refine ⟨hty, fun t ht ↦ ?_, hdp⟩
    cases ht with
    | pair hu₁ hu₂ =>
      rename_i u₁ u₂
      obtain ⟨L₁, hev_u₁, H₁, rfl, hpos₁, hunf₁, hty₁', hms₁, hall₁⟩ := hev₁ u₁ hu₁
      obtain ⟨L₂, hev_u₂, H₂, rfl, hpos₂, hunf₂, hty₂', hms₂, hall₂⟩ := hev₂ u₂ hu₂
      let ρp := ValEnv.extend [(0, ValTree.pair γ₁ γ₂ u₁ u₂)] 0 (.pair γ₁ γ₂ u₁ u₂)
      have hp1 := evalVal_app_closed_of_var0 hty₁
        (evalVal_proj_true (EvalVal.var (x := 0) (ρ := ρp) (v := .pair γ₁ γ₂ u₁ u₂)
          (by simp [ρp]))) hev_u₁
      have hp2 := evalVal_app_closed_of_var0 hty₂
        (evalVal_proj_false (EvalVal.var (x := 0) (ρ := ρp) (v := .pair γ₁ γ₂ u₁ u₂)
          (by simp [ρp]))) hev_u₂
      have hev_pr := evalVal_eVtgPairS1 γ₁ γ₂ hpos₁ hpos₂
        (evalVal_pair' (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes) hp1 hp2)
      let w := Vtg.ofValTree (.pair γ₁ γ₂ u₁ u₂) (.prod γ₁ γ₂) (.pair hu₁ hu₂)
      have hunf_w : w.unfold = .pair γ₁ γ₂ u₁ u₂ := (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_merge_pair (w := w) hpos₁ hpos₂ hty₁' hty₂' rfl
          (by rw [hunf_w, hunf₁, hunf₂]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (.var (by simp)) hev_pr, hrep⟩
  have hpid : M2 .id := by
    intro _ xTy
    dsimp only [PolyF.applyNorm_id, PolyF.applyNorm_const, PolyF.applyNorm_sum,
      PolyF.applyNorm_prod]
    refine ⟨.lam isInhabited_tyVtg (.var (by simp) isInhabited_tyVtg),
      fun t_vtg t_orig hpm ↦ ⟨t_vtg,
        .app (.var (x := 0) (v := t_vtg) (by simp))
          (.var (x := 0) (v := t_vtg) (by simp)), hpm⟩,
      Polynomial.C 3, fun H x₁ r₁ _ r₀ H' c hdp ↦ ?_⟩
    cases hdp with
    | app hv hb => cases hv; cases hb; simp
  have hpconst : ∀ c : NormTy, M1 c → M2 (.const c) := by
    intro c ihc hc _
    obtain ⟨hty, hev, hdp⟩ := ihc hc
    exact ⟨hty, fun t_vtg t_orig ⟨hEq, ht⟩ ↦ hEq ▸ hev t_orig ht, hdp⟩
  have hpsum : ∀ P₁ P₂ : PolyF, M2 P₁ → M2 P₂ → M2 (.sum P₁ P₂) := by
    intro P₁ P₂ ih₁ ih₂ hc xTy
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    obtain ⟨hty₁, hev₁, hdp₁⟩ := ih₁ hc.1 xTy
    obtain ⟨hty₂, hev₂, hdp₂⟩ := ih₂ hc.2 xTy
    obtain ⟨hty, hdp⟩ := serialize_sum_dp_poly (γ₁ := P₁.applyNorm xTy) (γ₂ := P₂.applyNorm xTy)
      hty₁ hty₂ hdp₁ hdp₂
    refine ⟨hty, fun t_vtg t_orig hpm ↦ ?_, hdp⟩
    rcases hpm with ⟨u₁, u₂, rfl, rfl, hpm₁⟩ | ⟨u₁, u₂, rfl, rfl, hpm₂⟩
    · obtain ⟨L₁, hev_u, H₁, rfl, hpos₁, hunf₁, hty₁', hms₁, hall₁⟩ := hev₁ u₁ u₂ hpm₁
      let ρs := ValEnv.extend (ValEnv.extend
        [(0, ValTree.inj true (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁)] 0
        (.inj true (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁)) 1 u₁
      have hev_app := evalVal_app_closed_of_var0 hty₁
        (EvalVal.var (x := 1) (ρ := ρs) (v := u₁) (by simp [ρs])) hev_u
      have hev_inj := evalVal_eVtgInjS1 true (P₁.applyNorm xTy) (P₂.applyNorm xTy) hev_app
      have hu2_ty : u₂.HasType (P₁.applyNorm xTy) := by rw [← hunf₁]; exact H₁.hasType_unfold hty₁'
      let w := Vtg.ofValTree (.inj true (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂)
        (.sum (P₁.applyNorm xTy) (P₂.applyNorm xTy)) (.inj_left hu2_ty)
      have hunf_w : w.unfold = .inj true (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂ :=
        (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := true) hpos₁ hms₁ hall₁ hty₁' rfl
          (by rw [hunf_w, hunf₁]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (.var (by simp))
        (evalVal_case_true (.var (x := 0)
          (v := .inj true (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁) (by simp)) hev_inj), hrep⟩
    · obtain ⟨L₂, hev_u, H₂, rfl, hpos₂, hunf₂, hty₂', hms₂, hall₂⟩ := hev₂ u₁ u₂ hpm₂
      let ρs := ValEnv.extend (ValEnv.extend
        [(0, ValTree.inj false (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁)] 0
        (.inj false (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁)) 2 u₁
      have hev_app := evalVal_app_closed_of_var0 hty₂
        (EvalVal.var (x := 2) (ρ := ρs) (v := u₁) (by simp [ρs])) hev_u
      have hev_inj := evalVal_eVtgInjS1 false (P₁.applyNorm xTy) (P₂.applyNorm xTy) hev_app
      have hu2_ty : u₂.HasType (P₂.applyNorm xTy) := by rw [← hunf₂]; exact H₂.hasType_unfold hty₂'
      let w := Vtg.ofValTree (.inj false (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂)
        (.sum (P₁.applyNorm xTy) (P₂.applyNorm xTy)) (.inj_right hu2_ty)
      have hunf_w : w.unfold = .inj false (P₁.applyNorm xTy) (P₂.applyNorm xTy) u₂ :=
        (Heap.allocTree_spec Heap.empty _).1
      have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
        (vtgCompressedRep_push_inj (w := w) (b := false) hpos₂ hms₂ hall₂ hty₂' rfl
          (by rw [hunf_w, hunf₂]))
      rw [hunf_w] at hrep
      exact ⟨_, .app (.var (by simp))
        (evalVal_case_false (.var (x := 0)
          (v := .inj false (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) u₁) (by simp)) hev_inj), hrep⟩
  have hpprod : ∀ P₁ P₂ : PolyF, M2 P₁ → M2 P₂ → M2 (.prod P₁ P₂) := by
    intro P₁ P₂ ih₁ ih₂ hc xTy
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hc
    obtain ⟨hty₁, hev₁, hdp₁⟩ := ih₁ hc.1 xTy
    obtain ⟨hty₂, hev₂, hdp₂⟩ := ih₂ hc.2 xTy
    obtain ⟨hty, hdp⟩ := serialize_prod_dp_poly (γ₁ := P₁.applyNorm xTy) (γ₂ := P₂.applyNorm xTy)
      hty₁ hty₂ hdp₁ hdp₂
    refine ⟨hty, fun t_vtg t_orig hpm ↦ ?_, hdp⟩
    obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, hpm₁, hpm₂⟩ := hpm
    obtain ⟨L₁, hev_u₁, H₁, rfl, hpos₁, hunf₁, hty₁', hms₁, hall₁⟩ := hev₁ a₁ b₁ hpm₁
    obtain ⟨L₂, hev_u₂, H₂, rfl, hpos₂, hunf₂, hty₂', hms₂, hall₂⟩ := hev₂ a₂ b₂ hpm₂
    let ρp := ValEnv.extend [(0, ValTree.pair (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) a₁ a₂)] 0
      (.pair (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) a₁ a₂)
    have hp1 := evalVal_app_closed_of_var0 hty₁
      (evalVal_proj_true (EvalVal.var (x := 0) (ρ := ρp)
        (v := .pair (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) a₁ a₂) (by simp [ρp]))) hev_u₁
    have hp2 := evalVal_app_closed_of_var0 hty₂
      (evalVal_proj_false (EvalVal.var (x := 0) (ρ := ρp)
        (v := .pair (P₁.applyNorm tyVtg) (P₂.applyNorm tyVtg) a₁ a₂) (by simp [ρp]))) hev_u₂
    have hev_pr := evalVal_eVtgPairS1 (P₁.applyNorm xTy) (P₂.applyNorm xTy) hpos₁ hpos₂
      (evalVal_pair' (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes) hp1 hp2)
    have hb1_ty : b₁.HasType (P₁.applyNorm xTy) := by rw [← hunf₁]; exact H₁.hasType_unfold hty₁'
    have hb2_ty : b₂.HasType (P₂.applyNorm xTy) := by rw [← hunf₂]; exact H₂.hasType_unfold hty₂'
    let w := Vtg.ofValTree (.pair (P₁.applyNorm xTy) (P₂.applyNorm xTy) b₁ b₂)
      (.prod (P₁.applyNorm xTy) (P₂.applyNorm xTy)) (.pair hb1_ty hb2_ty)
    have hunf_w : w.unfold = .pair (P₁.applyNorm xTy) (P₂.applyNorm xTy) b₁ b₂ :=
      (Heap.allocTree_spec Heap.empty _).1
    have hrep := isCompressedRepOf_iff_vtgCompressedRep.mpr
      (vtgCompressedRep_merge_pair (w := w) hpos₁ hpos₂ hty₁' hty₂' rfl
        (by rw [hunf_w, hunf₁, hunf₂]))
    rw [hunf_w] at hrep
    exact ⟨_, .app (.var (by simp)) hev_pr, hrep⟩
  exact ⟨fun γ ↦ @NormTy.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod γ,
    fun P ↦ @PolyF.rec M1 M2 hunit hmu hsum hprod hpid hpconst hpsum hpprod P⟩

/-! ### Lemma `l:compress` and Corollary `c:cs` -/

/-- **Lemma `l:compress`** (`ms.tex:2489-2581`): for every inhabited ground type `γ`,
`serializeExpr γ : γ → tyVtg` is a closed DP-poly-cost `S₁⁻`-function such that whenever
`e : γ` evaluates under `EvalDP` to a value `v`, `serializeExpr γ (e)` evaluates to a `tyVtg`
list `L` representing the compressed (maximally shared) version of `v`. -/
theorem lemma_compress {γ : NormTy} (hγ : γ.isInhabited = true) :
    HasTypeS1 [] (serializeExpr γ) (.arrow γ tyVtg) ∧
    IsPolyCostDP (serializeExpr γ) γ ∧
    (∀ {Γ : Ctx NormTy} {e : Expr} {H H₁ : Heap} {θ : Env} {r₁ c₁ : ℕ},
      HasTypeS1 Γ e (.ground γ) →
      Env.WellTyped H Γ θ →
      EvalDP e θ H r₁ H₁ c₁ →
      (hr₁ : H₁.HasType r₁ γ) →
      ∃ r₂ H₂ c₂, EvalDP (.app (serializeExpr γ) e) θ H r₂ H₂ c₂ ∧
        H₂.HasType r₂ tyVtg ∧
        VtgCompressedRep (H₂.unfold r₂) ⟨H₁, r₁, γ, hr₁⟩) := by
  obtain ⟨hty, hev, hdp_poly⟩ := serializeExpr_spec_mutual.1 γ hγ
  refine ⟨hty, hdp_poly, ?_⟩
  intro Γ e H H₁ θ r₁ c₁ he hθ hdp hr₁
  have happ_ty : HasTypeS1 Γ (.app (serializeExpr γ) e) (.ground tyVtg) :=
    .app (hasTypeS1_weaken_closed hty Γ) he
  obtain ⟨r₂, H₂, c₂, hdp₂, hr₂⟩ := EvalDP.totality_and_hasType_S1 happ_ty hθ
  have hev_e := hdp.toEvalVal_S1 he hθ
  have hev_app := hdp₂.toEvalVal_S1 happ_ty hθ
  obtain ⟨L, hev_L, hrep_L⟩ := hev (H₁.unfold r₁) (H₁.hasType_unfold hr₁)
  have hev_app' := evalVal_app_closed_of_var0 hty hev_e hev_L
  have hdet : H₂.unfold r₂ = L := EvalVal.det hev_app hev_app'
  refine ⟨r₂, H₂, c₂, hdp₂, hr₂, ?_⟩
  rw [hdet]
  exact isCompressedRepOf_iff_vtgCompressedRep.mp hrep_L

/-- Closed `S₁⁻` function `csExpr γ : γ → tyNat` computing compressed size `cs_γ`
(Corollary `c:cs`, `ms.tex:2583-2591`). -/
@[expose] def csExpr (γ : NormTy) : Expr :=
  .lam 0 (.app eCountMuRS1.eraseRS1 (.app (serializeExpr γ) (.var 0)))

/-- **Corollary `c:cs`** (`ms.tex:2583-2591`): for every inhabited ground type `γ`, `cs_γ` is
DP-poly-cost `S₁⁻`-computable (witnessed by `csExpr γ : γ → tyNat`). -/
theorem corollary_cs {γ : NormTy} (hγ : γ.isInhabited = true) :
    HasTypeS1 [] (csExpr γ) (.arrow γ tyNat) ∧
    IsPolyCostDP (csExpr γ) γ ∧
    ComputesFun (csExpr γ) γ tyNat (fun t ↦ ValTree.ofNat t.compressedSize) := by
  obtain ⟨hty_ser, hev_ser, ⟨q_ser, hq_ser⟩⟩ := serializeExpr_spec_mutual.1 γ hγ
  obtain ⟨hty_cnt, ⟨q_cnt, hq_cnt⟩⟩ :=
    rs1_seq_s1_dp_poly (hasTypeRS1_eCountMuRS1 []) seq_eCountMuRS1
  have hty_cs : HasTypeS1 [] (csExpr γ) (.arrow γ tyNat) :=
    .lam hγ (.app (hasTypeS1_weaken_closed hty_cnt _)
      (.app (hasTypeS1_weaken_closed hty_ser _) (.var (by simp) hγ)))
  obtain ⟨r_cnt, hr_cnt⟩ := exists_poly_comp_nat q_cnt (Polynomial.X + q_ser)
  have hdp_cs : IsPolyCostDP (csExpr γ) γ := by
    refine ⟨Polynomial.C 4 + q_ser + r_cnt, fun H x₁ r₁ hr₁ r₀ H' c hdp ↦ ?_⟩
    cases hdp with
    | app hv hb =>
      cases hv with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
        cases hb with
        | app hser_ev hcnt_body =>
          have hv0 : EvalDP (.var 0) (Env.extend [(x₁, r₁)] 0 r₁) H r₁ H 1 :=
            .var (by simp) hr₁.lt_len
          have hc_ser := evalDP_app_closed_cost hty_ser hq_ser hv0 hr₁ hser_ev
          obtain ⟨ht_m, hsz_m⟩ := evalDP_app_closed_size_and_hasType hty_ser hq_ser hv0 hr₁ hser_ev
          have hc_cnt := evalDP_app_closed_cost hty_cnt hq_cnt hser_ev ht_m
            (.app hser_ev hcnt_body)
          have hcnt_le : q_cnt.eval _ ≤ r_cnt.eval (H.size r₁) :=
            le_trans (Polynomial.eval_mono_nat q_cnt hsz_m) (by simpa using hr_cnt (H.size r₁))
          simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  have hcomp : ComputesFun (csExpr γ) γ tyNat (fun t ↦ ValTree.ofNat t.compressedSize) := by
    refine computesFun_of_evalVal_S1 hty_cs fun t ht ↦ ?_
    obtain ⟨L, hev_L, hrep_L⟩ := hev_ser t ht
    let vt := Vtg.ofValTree t γ ht
    have hunf_vt : vt.unfold = t := (Heap.allocTree_spec Heap.empty t).1
    have hcomp_L : VtgCompressedRep L vt :=
      isCompressedRepOf_iff_vtgCompressedRep.mp (by rwa [hunf_vt])
    obtain ⟨H_c, rfl, _, _, _, _, _, _, hcnt_eq⟩ := hcomp_L.heap_spec
    rw [hunf_vt] at hcnt_eq
    have hev_cnt0 := (evalVal_eCountMuRS1
      (EvalVal.var (x := 0) (ρ := [(0, encVtgNodes H_c.nodes)])
        (v := encVtgNodes H_c.nodes) (by simp))).eraseRS1
    rw [hcnt_eq] at hev_cnt0
    exact evalVal_app_closed_of_var0 hty_cnt hev_L hev_cnt0
  exact ⟨hty_cs, hdp_cs, hcomp⟩

end Papers.arxiv_2205_10348
