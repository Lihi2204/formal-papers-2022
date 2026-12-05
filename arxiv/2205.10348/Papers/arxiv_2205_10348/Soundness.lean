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

public import Papers.arxiv_2205_10348.ResidualSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Size and Cost Soundness for `RS₁⁻`, `RS₁.₁⁻`, and `RS₁⁻ + I`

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

private theorem toSafe_ofNorm_toNorm (γ : RTy) : (RTy.ofNorm γ.toNorm).toSafe = γ.toSafe := by
  induction γ with
  | normUnit | safeUnit | normMu _ | safeMu _ => rfl
  | sum _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | prod _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem isNormal_toNormRTy (γ : RTy) : γ.toNormRTy.isNormal = true := by
  rw [RTy.toNormRTy_eq_ofNorm]
  exact RTy.isNormal_ofNorm _

/-- **Generalized Residual-Size Bound (`B(F)`) for `RS₁⁻ + I`**
(Theorem `t:sizebnd` and Scholium `ms.tex:3570-3610`):
for every `Γ ⊢_{RS₁⁻ + I} e : γ`, there is a `B(F)`-term `q` over `e.fv` bounding the residual
size `‖e‖ θ` for all well-typed environments `θ : Γ`. -/
theorem theorem_sizebnd_ext {I : PrimOp → Prop} {F : Set (ℕ → ℕ)} (hPB : PrimBound I F)
    {Γ : Ctx RTy} {e : Expr} {γ : RTy} (ht : HasTypeRSExt I Γ e (.ground γ)) :
    ∃ q : BTerm F, q.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
        Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        residualSize H' Γ θ e.fv γ r ≤ q.eval (varResEnv H Γ θ) := by
  suffices hgen : ∀ {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}, HasTypeRSExt I Γ e τ →
      match τ with
      | .ground γ =>
        ∃ q : BTerm F, q.vars ⊆ e.fv ∧
          ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
            Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
            residualSize H' Γ θ e.fv γ r ≤ q.eval (varResEnv H Γ θ)
      | .arrow γ₁ γ₀ =>
        ∃ (x : ℕ) (body : Expr) (q : BTerm F), e = .lam x body ∧ q.vars ⊆ body.fv ∧
          ∀ {H H' : Heap} {θ : Env} {r₁ r c : ℕ},
            Env.WellTypedR H Γ θ → H.HasType r₁ γ₁.toNorm →
            EvalDP body (θ.extend x r₁) H r H' c →
            residualSize H' (Γ.extend x γ₁) (θ.extend x r₁) body.fv γ₀ r ≤
              q.eval (Function.update (varResEnv H Γ θ) x (H.cNormSpan γ₁ r₁).card) by
    exact hgen ht
  intro Γ e τ hder
  have hF := hPB.1
  induction hder with
  | @var Γ₀ x γ hlu _ =>
    refine ⟨.var x, by simp, fun hwt he ↦ ?_⟩
    cases he with
    | var hθ _ =>
      obtain ⟨r', hr', hty⟩ := hwt x γ.toNorm (by rw [Ctx.lookup_toNorm, hlu]; rfl)
      rw [hθ] at hr'; injection hr' with hreq; subst hreq
      have hres := lemma_res hlu hθ hty
      simp only [Expr.fv_var,
        BTerm.eval_var,
        varResEnv_eq_lookup,
        hlu, hθ]
      exact le_of_eq hres
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    obtain ⟨q, hqvars, hqbd⟩ := ih
    refine ⟨x, body, q, rfl, hqvars, fun hwt hr₁ he ↦ ?_⟩
    have hbd := hqbd (hwt.extend x hr₁) he
    rwa [varResEnv_extend] at hbd
  | @app Γ₀ e₀ e₁ γ₁ γ₀ hf ha ihf iha =>
    obtain ⟨z, body, q₀, rfl, hq₀vars, hq₀bd⟩ := ihf
    obtain ⟨q₁, hq₁vars, hq₁bd⟩ := iha
    refine ⟨.add (q₀.subst z q₁) q₁, ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_add,
        Finset.mem_union] at hy
      rcases hy with hsub | h1
      · have hs := BTerm.vars_subst_subset q₀ q₁ z hsub
        simp only [Finset.mem_union, Finset.mem_erase] at hs
        rcases hs with ⟨hne, hv⟩ | h1
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hq₀vars hv⟩)
        · exact Finset.mem_union_right _ (hq₁vars h1)
      · exact Finset.mem_union_right _ (hq₁vars h1)
    · cases he with
      | @app _ _ _ _ _ r₁ H₁ c₁ _ _ c₂ h₁ h₂ =>
        have ht₁ := EvalDP.hasType_RS ha hwt h₁
        have hugh := lemma_ugh (H := H') (Γ := Γ₀) (θ := θ) (z₁ := z) (r₁ := r₁) (r := r)
          (γ₁ := γ₁) (γ₀ := γ₀) (X₀ := body.fv) (X₁ := e₁.fv)
        have hcard_ugh : residualSize H' Γ₀ θ (Expr.app (.lam z body) e₁).fv γ₀ r ≤
            residualSize H' (Γ₀.extend z γ₁) (θ.extend z r₁) body.fv γ₀ r +
            residualSize H' Γ₀ θ e₁.fv γ₁ r₁ := by
          rw [residualSize_eq_card]
          exact le_trans (Finset.card_le_card hugh) (Finset.card_union_le _ _)
        have hbd₁ := hq₁bd hwt h₁
        have hres₁_eq : residualSize H' Γ₀ θ e₁.fv γ₁ r₁ = residualSize H₁ Γ₀ θ e₁.fv γ₁ r₁ := by
          simp only [residualSize_eq_card, resVerts_eq_union_sdiff']
          rw [H₁.cNormSpan_prefix_eq h₂.prefix_le γ₁ ht₁.lt_len,
            H₁.cNonNormSpan_prefix_eq h₂.prefix_le γ₁ ht₁.lt_len,
            safeSpanEnv_prefix_eq h₂.prefix_le (hwt.mono h₁.prefix_le)]
        have hnorm₁_le : (H₁.cNormSpan γ₁ r₁).card ≤ q₁.eval (varResEnv H Γ₀ θ) :=
          le_trans (Finset.card_le_card (cNormSpan_subset_resVerts H₁ Γ₀ θ e₁.fv γ₁ r₁)) hbd₁
        have hbd₀ := hq₀bd (hwt.mono h₁.prefix_le) ht₁ h₂
        rw [varResEnv_prefix_eq h₁.prefix_le hwt] at hbd₀
        have hmono : q₀.eval (Function.update (varResEnv H Γ₀ θ) z (H₁.cNormSpan γ₁ r₁).card) ≤
            (q₀.subst z q₁).eval (varResEnv H Γ₀ θ) := by
          rw [BTerm.eval_subst]
          apply BTerm.eval_mono hF
          intro y
          by_cases hyz : y = z
          · subst hyz; simp [hnorm₁_le]
          · simp [hyz]
        simp only [BTerm.eval_add]
        omega
  | unit =>
    refine ⟨.const 0, by simp, fun {H _} {_ _ _} _ he ↦ ?_⟩
    cases he with
    | unit =>
      have hlt := H.lt_len_push .unit (children_unit_lt' H)
      have hcv : (H.push .unit (children_unit_lt' H)).cVerts H.len = ∅ := by
        rw [Heap.cVerts_eq_filter]
        rw [Heap.reach_eq hlt, Heap.getElem_push_self]
        have hnot : (H.push .unit (children_unit_lt' H)).isConstr H.len = false := by
          simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
        simp [Finset.filter_singleton, hnot]
      simp [residualSize_eq_card, resVerts_of_isNormal (show RTy.normUnit.isNormal = true from rfl),
        hcv]
  | @pair Γ₀ e₁ e₂ γ₁ γ₂ he₁ he₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁v, hq₁b⟩ := ih₁
    obtain ⟨q₂, hq₂v, hq₂b⟩ := ih₂
    refine ⟨.add q₁ q₂,
      Finset.union_subset_union hq₁v hq₂v, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @pair _ _ _ _ r₁ H₁ _ r₂ H₂ _ h₁ h₂ hr₁ hr₂ =>
      have ht₁ := EvalDP.hasType_RS he₁ hwt h₁
      have ht₂ := EvalDP.hasType_RS he₂ (hwt.mono h₁.prefix_le) h₂
      set nd := VNode.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂
      set Hp := H₂.push nd (children_pair_lt hr₁ hr₂)
      have hlt := H₂.lt_len_push nd (children_pair_lt hr₁ hr₂)
      have hp := H₂.prefix_push nd (children_pair_lt hr₁ hr₂)
      have hnd : Hp.nodes[H₂.len]'hlt = nd := Heap.getElem_push_self _ _ _
      have hcv_p : Hp.cVerts H₂.len = H₂.cVerts r₁ ∪ H₂.cVerts r₂ := by
        have h1 : Hp.cVerts H₂.len = Hp.cVerts r₁ ∪ Hp.cVerts r₂ := by
          simp only [Heap.cVerts_eq_filter]
          rw [Hp.reach_eq hlt, hnd]; dsimp only [nd]
          have hnot : Hp.isConstr H₂.len = false := by
            simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self, nd]
          simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true,
            ↓reduceIte]
        rw [h1, H₂.cVerts_prefix_eq hp hr₁, H₂.cVerts_prefix_eq hp hr₂]
      have hns_p : Hp.cNormSpan (.prod γ₁ γ₂) H₂.len =
          H₂.cNormSpan γ₁ r₁ ∪ H₂.cNormSpan γ₂ r₂ := by
        rw [Hp.cNormSpan_pair hlt hnd, H₂.cNormSpan_prefix_eq hp γ₁ hr₁,
          H₂.cNormSpan_prefix_eq hp γ₂ hr₂]
      have hsub : resVerts Hp Γ₀ θ (e₁.fv ∪ e₂.fv) (.prod γ₁ γ₂) H₂.len ⊆
          resVerts H₁ Γ₀ θ e₁.fv γ₁ r₁ ∪ resVerts H₂ Γ₀ θ e₂.fv γ₂ r₂ := by
        intro u hu
        rw [resVerts_eq_union_sdiff, hns_p, hcv_p,
          safeSpanEnv_prefix_eq (Heap.prefix_trans h₂.prefix_le hp) (hwt.mono h₁.prefix_le),
          safeSpanEnv_union, H₁.cNormSpan_prefix_eq h₂.prefix_le γ₁ ht₁.lt_len,
          H₁.cVerts_prefix_eq h₂.prefix_le ht₁.lt_len] at hu
        rw [resVerts_eq_union_sdiff, resVerts_eq_union_sdiff,
          safeSpanEnv_prefix_eq h₂.prefix_le (hwt.mono h₁.prefix_le)]
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hu ⊢
        rcases hu with (h1 | h2) | ⟨h1 | h2, hnot1, hnot2⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl (Or.inr ⟨h1, hnot1⟩)
        · exact Or.inr (Or.inr ⟨h2, hnot2⟩)
      have hbd₁ := hq₁b hwt h₁
      have hbd₂ := hq₂b (hwt.mono h₁.prefix_le) h₂
      rw [varResEnv_prefix_eq h₁.prefix_le hwt] at hbd₂
      have hcard : residualSize Hp Γ₀ θ (Expr.pair e₁ e₂).fv (.prod γ₁ γ₂) H₂.len ≤
          residualSize H₁ Γ₀ θ e₁.fv γ₁ r₁ + residualSize H₂ Γ₀ θ e₂.fv γ₂ r₂ :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      simp only [BTerm.eval_add]; omega
  | @proj Γ₀ b e₀ γ₁ γ₂ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @proj _ _ _ _ r₁ _ _ t₁ t₂ a b' h₁ hnd =>
      have ht₁ := EvalDP.hasType_RS he₀ hwt h₁
      have hlt := ht₁.lt_len
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
      have hns := H'.cNormSpan_pair hlt hnd (γ₁ := γ₁) (γ₂ := γ₂)
      have hsub : resVerts H' Γ₀ θ e₀.fv (if b then γ₁ else γ₂) (if b then a else b') ⊆
          resVerts H' Γ₀ θ e₀.fv (.prod γ₁ γ₂) r₁ := by
        intro u hu
        rw [resVerts_eq_union_sdiff] at hu ⊢
        simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢
        cases b with
        | true =>
          simp only [↓reduceIte] at hu
          rcases hu with hn | ⟨hcv, hnot⟩
          · exact Or.inl (by rw [hns]; exact Finset.mem_union_left _ hn)
          · right
            refine ⟨?_, hnot⟩
            simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hcv ⊢
            rw [H'.reach_eq hlt, hnd]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hcv.1), hcv.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hu
          rcases hu with hn | ⟨hcv, hnot⟩
          · exact Or.inl (by rw [hns]; exact Finset.mem_union_right _ hn)
          · right
            refine ⟨?_, hnot⟩
            simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hcv ⊢
            rw [H'.reach_eq hlt, hnd]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hcv.1), hcv.2⟩
      exact le_trans (Finset.card_le_card hsub) (hqb hwt h₁)
  | @inj Γ₀ b e₀ γ₁ γ₂ _ _ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @inj _ _ _ _ _ _ r₁ H₁ _ h₁ hr₁ =>
      set Hp := H₁.push (.inj b γ₁.toNorm γ₂.toNorm r₁) (children_inj_lt hr₁)
      have hlt := H₁.lt_len_push (.inj b γ₁.toNorm γ₂.toNorm r₁) (children_inj_lt hr₁)
      have hp := H₁.prefix_push (.inj b γ₁.toNorm γ₂.toNorm r₁) (children_inj_lt hr₁)
      have hnd : Hp.nodes[H₁.len]'hlt = .inj b γ₁.toNorm γ₂.toNorm r₁ :=
        Heap.getElem_push_self _ _ _
      have hcv : Hp.cVerts H₁.len = H₁.cVerts r₁ := by
        have h1 : Hp.cVerts H₁.len = Hp.cVerts r₁ := by
          simp only [Heap.cVerts_eq_filter]
          rw [Hp.reach_eq hlt, hnd]; dsimp only
          have hnot : Hp.isConstr H₁.len = false := by
            simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
        rw [h1, H₁.cVerts_prefix_eq hp hr₁]
      have hns : Hp.cNormSpan (.sum γ₁ γ₂) H₁.len = H₁.cNormSpan (if b then γ₁ else γ₂) r₁ := by
        rw [Hp.cNormSpan_inj hlt hnd, H₁.cNormSpan_prefix_eq hp _ hr₁]
      have hres_eq : resVerts Hp Γ₀ θ e₀.fv (.sum γ₁ γ₂) H₁.len =
          resVerts H₁ Γ₀ θ e₀.fv (if b then γ₁ else γ₂) r₁ := by
        rw [resVerts_eq_union_sdiff, resVerts_eq_union_sdiff, hns, hcv,
          safeSpanEnv_prefix_eq hp (hwt.mono h₁.prefix_le)]
      simpa [residualSize_eq_card, hres_eq] using hqb hwt h₁
  | @case Γ₀ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ _ h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    obtain ⟨q₀, hq₀v, hq₀b⟩ := ih₀
    obtain ⟨q₁, hq₁v, hq₁b⟩ := ih₁
    obtain ⟨q₂, hq₂v, hq₂b⟩ := ih₂
    refine ⟨.add (.add (q₁.subst x₁ q₀) (q₂.subst x₂ q₀)) q₀, ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_add,
        Finset.mem_union] at hy
      rcases hy with (hs1 | hs2) | h0
      · have hs := BTerm.vars_subst_subset q₁ q₀ x₁ hs1
        simp only [Finset.mem_union, Finset.mem_erase] at hs
        rcases hs with ⟨hne, hv⟩ | h0'
        · simp [hne, hq₁v hv]
        · simp [hq₀v h0']
      · have hs := BTerm.vars_subst_subset q₂ q₀ x₂ hs2
        simp only [Finset.mem_union, Finset.mem_erase] at hs
        rcases hs with ⟨hne, hv⟩ | h0'
        · simp [hne, hq₂v hv]
        · simp [hq₀v h0']
      · simp [hq₀v h0]
    · cases he with
      | @case _ _ _ _ _ _ _ r₀ H₀ _ b _ _ a _ H₁ _ he₀ hnd he_b =>
        have ht₀ := EvalDP.hasType_RS h₀ hwt he₀
        have hr₀ := ht₀.lt_len
        rw [H₀.hasType_eq hr₀] at ht₀
        rw [List.getElem?_eq_getElem hr₀, Option.some.injEq] at hnd
        rw [hnd] at ht₀
        have hbd₀ := hq₀b hwt he₀
        have hns₀ := H₀.cNormSpan_inj hr₀ hnd (γ₁ := γ₁) (γ₂ := γ₂)
        have hres_a_sub : resVerts H₀ Γ₀ θ e₀.fv (if b then γ₁ else γ₂) a ⊆
            resVerts H₀ Γ₀ θ e₀.fv (.sum γ₁ γ₂) r₀ := by
          intro u hu
          rw [resVerts_eq_union_sdiff] at hu ⊢
          simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢
          rcases hu with hn | ⟨hcv, hnot⟩
          · exact Or.inl (by rw [hns₀]; exact hn)
          · right; refine ⟨?_, hnot⟩
            simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hcv ⊢
            rw [H₀.reach_eq hr₀, hnd]
            exact ⟨Finset.mem_insert_of_mem hcv.1, hcv.2⟩
        cases b with
        | true =>
          simp only [↓reduceIte,
            RTy.toNorm_sum, NormTy.sum.injEq] at ht₀
          simp only [↓reduceIte] at he_b hres_a_sub
          obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
          have hsub_fv : e₁.fv.erase x₁ ∪ e₀.fv ⊆ (Expr.case e₀ x₁ e₁ x₂ e₂).fv := by
            intro y hy; simp only [Finset.mem_union, Finset.mem_erase] at hy
            rcases hy with ⟨hne, h1'⟩ | h0'
            · simp [hne, h1']
            · simp [h0']
          have hugh := Finset.Subset.trans (resVerts_anti_X hsub_fv)
            (lemma_ugh (H := H') (Γ := Γ₀) (θ := θ) (z₁ := x₁) (r₁ := a) (r := r)
              (γ₁ := γ₁) (γ₀ := γ) (X₀ := e₁.fv) (X₁ := e₀.fv))
          have hcard : residualSize H' Γ₀ θ (Expr.case e₀ x₁ e₁ x₂ e₂).fv γ r ≤
              residualSize H' (Γ₀.extend x₁ γ₁) (θ.extend x₁ a) e₁.fv γ r +
              residualSize H' Γ₀ θ e₀.fv γ₁ a :=
            le_trans (Finset.card_le_card hugh) (Finset.card_union_le _ _)
          have hres_a_eq : residualSize H' Γ₀ θ e₀.fv γ₁ a = residualSize H₀ Γ₀ θ e₀.fv γ₁ a := by
            simp only [residualSize_eq_card, resVerts_eq_union_sdiff']
            rw [H₀.cNormSpan_prefix_eq he_b.prefix_le γ₁ ha_ty.lt_len,
              H₀.cNonNormSpan_prefix_eq he_b.prefix_le γ₁ ha_ty.lt_len,
              safeSpanEnv_prefix_eq he_b.prefix_le (hwt.mono he₀.prefix_le)]
          have hres_a_le : residualSize H₀ Γ₀ θ e₀.fv γ₁ a ≤ q₀.eval (varResEnv H Γ₀ θ) :=
            le_trans (Finset.card_le_card hres_a_sub) hbd₀
          have hnorm_a_le : (H₀.cNormSpan γ₁ a).card ≤ q₀.eval (varResEnv H Γ₀ θ) :=
            le_trans (Finset.card_le_card (cNormSpan_subset_resVerts H₀ Γ₀ θ e₀.fv γ₁ a)) hres_a_le
          have hbd₁ := hq₁b ((hwt.mono he₀.prefix_le).extend x₁ ha_ty) he_b
          rw [varResEnv_extend, varResEnv_prefix_eq he₀.prefix_le hwt] at hbd₁
          have hmono : q₁.eval (Function.update (varResEnv H Γ₀ θ) x₁ (H₀.cNormSpan γ₁ a).card) ≤
              (q₁.subst x₁ q₀).eval (varResEnv H Γ₀ θ) := by
            rw [BTerm.eval_subst]; apply BTerm.eval_mono hF; intro y
            by_cases hyx : y = x₁
            · subst hyx; simp [hnorm_a_le]
            · simp [hyx]
          simp only [BTerm.eval_add]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            RTy.toNorm_sum,
            NormTy.sum.injEq] at ht₀
          simp only [Bool.false_eq_true, ↓reduceIte] at he_b hres_a_sub
          obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
          have hsub_fv : e₂.fv.erase x₂ ∪ e₀.fv ⊆ (Expr.case e₀ x₁ e₁ x₂ e₂).fv := by
            intro y hy; simp only [Finset.mem_union, Finset.mem_erase] at hy
            rcases hy with ⟨hne, h2'⟩ | h0'
            · simp [hne, h2']
            · simp [h0']
          have hugh := Finset.Subset.trans (resVerts_anti_X hsub_fv)
            (lemma_ugh (H := H') (Γ := Γ₀) (θ := θ) (z₁ := x₂) (r₁ := a) (r := r)
              (γ₁ := γ₂) (γ₀ := γ) (X₀ := e₂.fv) (X₁ := e₀.fv))
          have hcard : residualSize H' Γ₀ θ (Expr.case e₀ x₁ e₁ x₂ e₂).fv γ r ≤
              residualSize H' (Γ₀.extend x₂ γ₂) (θ.extend x₂ a) e₂.fv γ r +
              residualSize H' Γ₀ θ e₀.fv γ₂ a :=
            le_trans (Finset.card_le_card hugh) (Finset.card_union_le _ _)
          have hres_a_eq : residualSize H' Γ₀ θ e₀.fv γ₂ a = residualSize H₀ Γ₀ θ e₀.fv γ₂ a := by
            simp only [residualSize_eq_card, resVerts_eq_union_sdiff']
            rw [H₀.cNormSpan_prefix_eq he_b.prefix_le γ₂ ha_ty.lt_len,
              H₀.cNonNormSpan_prefix_eq he_b.prefix_le γ₂ ha_ty.lt_len,
              safeSpanEnv_prefix_eq he_b.prefix_le (hwt.mono he₀.prefix_le)]
          have hres_a_le : residualSize H₀ Γ₀ θ e₀.fv γ₂ a ≤ q₀.eval (varResEnv H Γ₀ θ) :=
            le_trans (Finset.card_le_card hres_a_sub) hbd₀
          have hnorm_a_le : (H₀.cNormSpan γ₂ a).card ≤ q₀.eval (varResEnv H Γ₀ θ) :=
            le_trans (Finset.card_le_card (cNormSpan_subset_resVerts H₀ Γ₀ θ e₀.fv γ₂ a)) hres_a_le
          have hbd₂ := hq₂b ((hwt.mono he₀.prefix_le).extend x₂ ha_ty) he_b
          rw [varResEnv_extend, varResEnv_prefix_eq he₀.prefix_le hwt] at hbd₂
          have hmono : q₂.eval (Function.update (varResEnv H Γ₀ θ) x₂ (H₀.cNormSpan γ₂ a).card) ≤
              (q₂.subst x₂ q₀).eval (varResEnv H Γ₀ θ) := by
            rw [BTerm.eval_subst]; apply BTerm.eval_mono hF; intro y
            by_cases hyx : y = x₂
            · subst hyx; simp [hnorm_a_le]
            · simp [hyx]
          simp only [BTerm.eval_add]; omega
  | @constr Γ₀ P e₀ _ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨.add (.const 1) q₀, by simpa using hqv,
      fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @constr _ _ _ _ r₁ H₁ _ h₁ hr₁ =>
      set Hp := H₁.push (.constr P r₁) (children_constr_lt hr₁)
      have hlt := H₁.lt_len_push (.constr P r₁) (children_constr_lt hr₁)
      have hp := H₁.prefix_push (.constr P r₁) (children_constr_lt hr₁)
      have hcv : Hp.cVerts H₁.len = insert H₁.len (H₁.cVerts r₁) := by
        have h1 : Hp.cVerts H₁.len = insert H₁.len (Hp.cVerts r₁) := by
          simp only [Heap.cVerts_eq_filter]
          rw [Hp.reach_eq hlt, Heap.getElem_push_self]; dsimp only
          have his : Hp.isConstr H₁.len = true := by
            simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          simp only [Finset.filter_insert, his, ↓reduceIte]
        rw [h1, H₁.cVerts_prefix_eq hp hr₁]
      have hbd := hqb hwt h₁
      rw [residualSize_eq_card, resVerts_of_isNormal (RTy.isNormal_ofNorm _)] at hbd
      rw [residualSize_eq_card,
        resVerts_of_isNormal (show (RTy.normMu P).isNormal = true from rfl), hcv]
      have hcard := Finset.card_insert_le H₁.len (H₁.cVerts r₁)
      simp only [BTerm.eval_const, BTerm.eval_add]; omega
  | @destr Γ₀ P e₀ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @destr _ _ _ _ r₁ _ _ _ h₁ hnd =>
      have hlt := h₁.root_lt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
      have hsub : H'.cVerts r ⊆ H'.cVerts r₁ := by
        intro u hu; simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
        rw [H'.reach_eq hlt, hnd]; exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
      have hbd := hqb hwt h₁
      rw [residualSize_eq_card,
        resVerts_of_isNormal (show (RTy.normMu P).isNormal = true from rfl)] at hbd
      rw [residualSize_eq_card, resVerts_of_isNormal (RTy.isNormal_ofNorm _)]
      exact le_trans (Finset.card_le_card hsub) hbd
  | @constrS Γ₀ P e₀ _ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨.add (.const 1) q₀, by simpa using hqv,
      fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @constrS _ _ _ _ r₁ H₁ _ h₁ hr₁ =>
      set Hp := H₁.push (.constr P r₁) (children_constr_lt hr₁)
      have hlt := H₁.lt_len_push (.constr P r₁) (children_constr_lt hr₁)
      have hp := H₁.prefix_push (.constr P r₁) (children_constr_lt hr₁)
      have hcv : Hp.cVerts H₁.len = insert H₁.len (H₁.cVerts r₁) := by
        have h1 : Hp.cVerts H₁.len = insert H₁.len (Hp.cVerts r₁) := by
          simp only [Heap.cVerts_eq_filter]
          rw [Hp.reach_eq hlt, Heap.getElem_push_self]; dsimp only
          have his : Hp.isConstr H₁.len = true := by
            simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          simp only [Finset.filter_insert, his, ↓reduceIte]
        rw [h1, H₁.cVerts_prefix_eq hp hr₁]
      have hbd := hqb hwt h₁
      rw [residualSize_eq_card, resVerts_of_isSafe (RTy.isSafe_toSafe _)] at hbd
      rw [residualSize_eq_card, resVerts_of_isSafe (show (RTy.safeMu P).isSafe = true from rfl),
        hcv, safeSpanEnv_prefix_eq hp (hwt.mono h₁.prefix_le)]
      have hsub : insert H₁.len (H₁.cVerts r₁) \ safeSpanEnv H₁ Γ₀ θ e₀.fv ⊆
          insert H₁.len (H₁.cVerts r₁ \ safeSpanEnv H₁ Γ₀ θ e₀.fv) := by
        intro u hu; simp only [Finset.mem_sdiff, Finset.mem_insert] at hu ⊢
        rcases hu.1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hu.2⟩
      have hcard := Finset.card_insert_le H₁.len (H₁.cVerts r₁ \ safeSpanEnv H₁ Γ₀ θ e₀.fv)
      have hle := Finset.card_le_card hsub
      simp only [BTerm.eval_const, BTerm.eval_add,
        Expr.fv_constrS] at hle ⊢
      omega
  | @destrS Γ₀ P e₀ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | @destrS _ _ _ _ r₁ _ _ _ h₁ hnd =>
      have hlt := h₁.root_lt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
      have hsub : H'.cVerts r \ safeSpanEnv H' Γ₀ θ e₀.fv ⊆
          H'.cVerts r₁ \ safeSpanEnv H' Γ₀ θ e₀.fv := by
        intro u hu; simp only [Finset.mem_sdiff] at hu ⊢
        refine ⟨?_, hu.2⟩
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
        rw [H'.reach_eq hlt, hnd]; exact ⟨Finset.mem_insert_of_mem hu.1.1, hu.1.2⟩
      have hbd := hqb hwt h₁
      rw [residualSize_eq_card,
        resVerts_of_isSafe (show (RTy.safeMu P).isSafe = true from rfl)] at hbd
      rw [residualSize_eq_card, resVerts_of_isSafe (RTy.isSafe_toSafe _)]
      exact le_trans (Finset.card_le_card hsub) hbd
  | @fold Γ₀ P z e₀ e₁ γ _ hstep he₁ ih₀ ih₁ =>
    obtain ⟨z', e₀', q₀, heq, hq₀v, hq₀b⟩ := ih₀
    injection heq with hz he₀'
    subst hz; subst he₀'
    obtain ⟨q₁, hq₁v, hq₁b⟩ := ih₁
    refine ⟨.mul q₁ (q₀.subst z q₁), ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_mul,
        Finset.mem_union] at hy
      rcases hy with h1 | hs
      · exact Finset.mem_union_right _ (hq₁v h1)
      · have hsub := BTerm.vars_subst_subset q₀ q₁ z hs
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        rcases hsub with ⟨hne, hv⟩ | h1
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hq₀v hv⟩)
        · exact Finset.mem_union_right _ (hq₁v h1)
    · cases he with
      | @fold _ _ _ _ _ _ _ r₁ H₁ _ memo H₂ _ h₁ hfold hr₁ =>
        have ht₁ := EvalDP.hasType_RS he₁ hwt h₁
        have hspec := H₁.recNodes_spec ht₁
        have hstep_body : HasTypeRSExt I (Γ₀.extend z (P.applyRTy γ.toSafe)) e₀
            (.ground γ.toSafe) := by
          cases hstep with | lam _ hb => exact hb
        have hbd₁ := hq₁b hwt h₁
        rw [residualSize_eq_card,
          resVerts_of_isNormal (show (RTy.normMu P).isNormal = true from rfl)]
          at hbd₁
        -- `hbd₁ : H₁.size r₁ ≤ q₁.eval (varResEnv H Γ₀ θ)`.
        let S := safeSpanEnv H Γ₀ θ (Expr.fold P γ.toNorm (.lam z e₀) e₁).fv
        have hS_eq : ∀ Hc, H.Prefix Hc →
            safeSpanEnv Hc Γ₀ θ (Expr.fold P γ.toNorm (.lam z e₀) e₁).fv = S :=
          fun Hc hp ↦ safeSpanEnv_prefix_eq hp hwt
        let B := (q₀.subst z q₁).eval (varResEnv H Γ₀ θ)
        -- Induct along `ws` maintaining `U(done) := (done.biUnion cVerts(memo)) \ S` with
        -- `card(U(done)) ≤ done.card * B`.
        have hloop : ∀ (ws : List ℕ) (done : Finset ℕ) (Hc H_fin : Heap)
            (memo_i memo_f : ℕ → ℕ) (c₂ : ℕ),
            H₁.Prefix Hc →
            ws.Pairwise (· < ·) →
            (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
            (∀ w ∈ ws, w ∉ done) →
            (∀ u ∈ done, memo_i u < Hc.len) →
            (∀ u ∈ H₁.recNodes P r₁, u ∉ ws → u ∈ done ∧ Hc.HasType (memo_i u) γ.toNorm) →
            ((done.biUnion (fun u ↦ Hc.cVerts (memo_i u))) \ S).card ≤ done.card * B →
            EvalDPFold H₁ P γ.toNorm z e₀ θ ws Hc memo_i memo_f H_fin c₂ →
            ((done ∪ ws.toFinset).biUnion (fun u ↦ H_fin.cVerts (memo_f u)) \ S).card ≤
              (done.card + ws.length) * B := by
          intro ws
          induction ws with
          | nil =>
            intro done Hc H_fin memo_i memo_f c₂ _ _ _ _ _ _ hcard hf
            cases hf with
            | nil => simpa using hcard
          | cons w rest ihws =>
            intro done Hc H_fin memo_i memo_f c₂ hsrc hpw hsub hdisj hdone_lt hinv hcard hf
            rw [List.pairwise_cons] at hpw
            cases hf with
            | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w _ _ _ _ c_w
                hnd happ hst hrest =>
              have hw_mem := hsub w (by simp)
              obtain ⟨hw_ty, c_w', hcw_nd, hch_spec⟩ := hspec w hw_mem
              rw [hnd] at hcw_nd; injection hcw_nd with hcw_eq; injection hcw_eq with _ hcw_eq
              subst hcw_eq
              have hw_lt := hw_ty.lt_len
              have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
                have h := hw_ty; rw [H₁.hasType_eq hw_lt] at h
                rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
                rw [hnd] at h; exact h.2
              have hch_done : ∀ q ∈ H₁.polyIdChildren P c_w,
                  q ∈ done ∧ Hc.HasType (memo_i q) γ.toNorm := by
                intro q hq
                obtain ⟨hqw, hqmem⟩ := hch_spec q hq
                exact hinv q hqmem (by
                  simp only [List.mem_cons, not_or]
                  exact ⟨Nat.ne_of_lt hqw, fun hm ↦ by have := hpw.1 q hm; omega⟩)
              obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, hns_arg, hss_arg⟩ :=
                H₁.applyPHeap_spec hsrc hcw_ty (fun q hq ↦ (hch_done q hq).2)
              rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
              subst hHa; subst hra
              have hp_H_arg := Heap.prefix_trans h₁.prefix_le (Heap.prefix_trans hsrc hp_arg)
              have ht_w := EvalDP.hasType_RS hstep_body
                ((hwt.mono hp_H_arg).extend z (by simpa [PolyF.toNorm_applyRTy] using ht_arg)) hst
              have hns_le : (H_arg.cNormSpan (P.applyRTy γ.toSafe) r_arg).card ≤
                  q₁.eval (varResEnv H Γ₀ θ) := by
                have hcw_sub : H₁.cVerts c_w ⊆ H₁.cVerts r₁ := by
                  have hw_r := (Finset.mem_filter.mp (H₁.recNodes_subset_cVerts P r₁ hw_mem)).1
                  intro x hx; simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hx ⊢
                  have hcr : c_w ∈ H₁.reach w := by
                    rw [H₁.reach_eq hw_lt]
                    rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
                    rw [hnd]; exact Finset.mem_insert_of_mem (H₁.mem_reach_self hcw_ty.lt_len)
                  exact ⟨H₁.reach_trans (H₁.reach_trans hw_r hcr) hx.1, hx.2⟩
                rw [toSafe_ofNorm_toNorm] at hns_arg
                exact le_trans (Finset.card_le_card (Finset.Subset.trans hns_arg hcw_sub)) hbd₁
              have hbd_step := hq₀b (hwt.mono hp_H_arg)
                (by simpa [PolyF.toNorm_applyRTy] using ht_arg) hst
              rw [varResEnv_prefix_eq hp_H_arg hwt] at hbd_step
              rw [residualSize_eq_card, resVerts_of_isSafe (RTy.isSafe_toSafe _)] at hbd_step
              have hstep_le_B :
                  (H_next.cVerts r_w \
                    safeSpanEnv H_next (Γ₀.extend z (P.applyRTy γ.toSafe))
                      (θ.extend z r_arg) e₀.fv).card ≤ B := by
                refine le_trans hbd_step ?_
                dsimp only [B]; rw [BTerm.eval_subst]
                apply BTerm.eval_mono hF; intro y
                by_cases hyz : y = z
                · subst hyz; simp [hns_le]
                · simp [hyz]
              have hp_step := Heap.prefix_trans hp_arg hst.prefix_le
              have hrw_sub : H_next.cVerts r_w \ S ⊆
                  ((done.biUnion (fun u ↦ Hc.cVerts (memo_i u))) \ S) ∪
                  (H_next.cVerts r_w \
                    safeSpanEnv H_next (Γ₀.extend z (P.applyRTy γ.toSafe))
                      (θ.extend z r_arg) e₀.fv) := by
                intro v hv
                simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion] at hv ⊢
                by_cases hss : v ∈ safeSpanEnv H_next (Γ₀.extend z (P.applyRTy γ.toSafe))
                    (θ.extend z r_arg) e₀.fv
                · left
                  have hsub2 := safeSpanEnv_extend_subset H_next Γ₀ θ z
                    (P.applyRTy γ.toSafe) r_arg e₀.fv hss
                  simp only [Finset.mem_union] at hsub2
                  rcases hsub2 with hrest_e | harg_ss
                  · exfalso; apply hv.2
                    rw [← hS_eq H_next (Heap.prefix_trans hp_H_arg hst.prefix_le)]
                    exact safeSpanEnv_mono
                      (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest_e
                  · rw [H_arg.cSafeSpan_prefix_eq hst.prefix_le _ ht_arg.lt_len] at harg_ss
                    rw [toSafe_ofNorm_toNorm] at hss_arg
                    have hmem_ch := hss_arg harg_ss
                    simp only [Finset.mem_biUnion] at hmem_ch
                    obtain ⟨q, hq, hvq⟩ := hmem_ch
                    exact ⟨⟨q, (hch_done q hq).1, hvq⟩, hv.2⟩
                · exact Or.inr ⟨hv.1, hss⟩
              have hU_sub : ((insert w done).biUnion
                  (fun u ↦ H_next.cVerts (Function.update memo_i w r_w u))) \ S ⊆
                  ((done.biUnion (fun u ↦ Hc.cVerts (memo_i u))) \ S) ∪
                  (H_next.cVerts r_w \
                    safeSpanEnv H_next (Γ₀.extend z (P.applyRTy γ.toSafe))
                      (θ.extend z r_arg) e₀.fv) := by
                intro v hv
                simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert] at hv
                obtain ⟨⟨u, hu, hvu⟩, hvnotS⟩ := hv
                rcases hu with rfl | hudone
                · rw [Function.update_self] at hvu
                  exact hrw_sub (Finset.mem_sdiff.mpr ⟨hvu, hvnotS⟩)
                · by_cases huw : u = w
                  · subst huw; rw [Function.update_self] at hvu
                    exact hrw_sub (Finset.mem_sdiff.mpr ⟨hvu, hvnotS⟩)
                  · rw [Function.update_of_ne huw] at hvu
                    rw [Hc.cVerts_prefix_eq hp_step (hdone_lt u hudone)] at hvu
                    exact Finset.mem_union_left _
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hudone, hvu⟩, hvnotS⟩)
              have hwd : w ∉ done := hdisj w (by simp)
              have hU_card : (((insert w done).biUnion
                  (fun u ↦ H_next.cVerts (Function.update memo_i w r_w u))) \ S).card ≤
                  (insert w done).card * B := by
                have h1 := le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le _ _)
                rw [Finset.card_insert_of_notMem hwd]
                have h2 : (done.card + 1) * B = done.card * B + B := by ring
                omega
              have hrec_fin := ihws (insert w done) H_next H_fin
                (Function.update memo_i w r_w) memo_f _
                (Heap.prefix_trans hsrc hp_step) hpw.2 (fun u hu ↦ hsub u (by simp [hu]))
                (fun u hu ↦ by
                  simp only [Finset.mem_insert, not_or]
                  exact ⟨Nat.ne_of_gt (hpw.1 u hu), hdisj u (by simp [hu])⟩)
                (fun u hu ↦ by
                  simp only [Finset.mem_insert] at hu
                  rcases hu with rfl | hud
                  · rw [Function.update_self]; exact ht_w.lt_len
                  · by_cases huw : u = w
                    · subst huw; rw [Function.update_self]; exact ht_w.lt_len
                    · rw [Function.update_of_ne huw]
                      exact Nat.lt_of_lt_of_le (hdone_lt u hud) hp_step.len_le)
                (fun u humem hunot ↦ by
                  by_cases huw : u = w
                  · subst huw; rw [Function.update_self]
                    exact ⟨Finset.mem_insert_self _ _, by simpa [RTy.toNorm_toSafe] using ht_w⟩
                  · rw [Function.update_of_ne huw]
                    obtain ⟨hud, hty⟩ := hinv u humem (by simp [huw, hunot])
                    exact ⟨Finset.mem_insert_of_mem hud, hty.mono hp_step⟩)
                hU_card hrest
              have hun_eq : insert w done ∪ rest.toFinset = done ∪ (w :: rest).toFinset := by
                ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
                  List.mem_cons]; tauto
              rw [hun_eq] at hrec_fin
              have hcard_le :
                  (insert w done).card + rest.length ≤ done.card + (w :: rest).length := by
                have := Finset.card_insert_le w done; simp only [List.length_cons]; omega
              exact le_trans hrec_fin (Nat.mul_le_mul_right B hcard_le)
        have hfin := hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) ∅ H₁ H' (fun _ ↦ 0) memo _
          (Heap.prefix_refl _) (sort_pairwise_lt _) (fun w hw ↦ (Finset.mem_sort _).mp hw)
          (fun _ _ ↦ by simp)
          (fun _ hu ↦ by simp at hu)
          (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot)
          (by simp) hfold
        have hr₁_mem : r₁ ∈ ∅ ∪ ((H₁.recNodes P r₁).sort (· ≤ ·)).toFinset := by
          simp [hr₁]
        have hsub_r₁ : H'.cVerts (memo r₁) \ S ⊆
            ((∅ ∪ ((H₁.recNodes P r₁).sort (· ≤ ·)).toFinset).biUnion
              (fun u ↦ H'.cVerts (memo u))) \ S := by
          intro v hv; simp only [Finset.mem_sdiff, Finset.mem_biUnion] at hv ⊢
          exact ⟨⟨r₁, hr₁_mem, hv.1⟩, hv.2⟩
        have hlen : ((H₁.recNodes P r₁).sort (· ≤ ·)).length = (H₁.recNodes P r₁).card :=
          Finset.length_sort _
        have hrec_le : (H₁.recNodes P r₁).card ≤ q₁.eval (varResEnv H Γ₀ θ) :=
          le_trans (H₁.card_recNodes_le_size P r₁) hbd₁
        rw [residualSize_eq_card, resVerts_of_isSafe (RTy.isSafe_toSafe _),
          hS_eq H' (Heap.prefix_trans h₁.prefix_le (EvalDP.prefix_and_root_mutual.2 hfold).1)]
        simp only [Finset.card_empty, Nat.zero_add, hlen] at hfin
        simp only [BTerm.eval_mul]
        exact le_trans (Finset.card_le_card hsub_r₁)
          (le_trans hfin (Nat.mul_le_mul_right B hrec_le))
  | @toSafe Γ₀ e₀ γ₀ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | toSafe h₀ =>
      have hsub : resVerts H' Γ₀ θ e₀.fv γ₀.toSafe r ⊆ resVerts H' Γ₀ θ e₀.fv γ₀ r := by
        intro u hu
        rw [resVerts_of_isSafe (RTy.isSafe_toSafe _)] at hu
        rw [resVerts_eq_union_sdiff]
        exact Finset.mem_union_right _ hu
      exact le_trans (Finset.card_le_card hsub) (hqb hwt h₀)
  | @toNorm Γ₀ e₀ γ₀ hnorm he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    refine ⟨q₀, by simpa using hqv, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    cases he with
    | toNorm h₀ =>
      have hbd := hqb hwt h₀
      have hss0 : safeSpanEnv H' Γ₀ θ e₀.fv = ∅ := safeSpanEnv_empty_of_all_normal hnorm
      have heq : resVerts H' Γ₀ θ e₀.fv γ₀.toNormRTy r = resVerts H' Γ₀ θ e₀.fv γ₀ r := by
        rw [resVerts_of_isNormal (isNormal_toNormRTy _), resVerts_eq_union_sdiff, hss0,
          Finset.sdiff_empty]
        ext u; simp only [Finset.mem_union]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ H'.cNormSpan_subset_cVerts _ _ h1) id⟩
      simpa [residualSize_eq_card, heq] using hbd
  | @prim Γ₀ op e₀ hop _ he₀ ih =>
    obtain ⟨q₀, hqv, hqb⟩ := ih
    obtain ⟨b, hbv, hbb⟩ := hPB.2 op hop
    refine ⟨b.subst 0 q₀, ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      have hsub := BTerm.vars_subst_subset b q₀ 0 hy
      simp only [Finset.mem_union, Finset.mem_erase] at hsub
      rcases hsub with ⟨hne, hv⟩ | h0
      · exact absurd (Finset.mem_singleton.mp (hbv hv)) hne
      · simpa using hqv h0
    · cases he with
      | @prim _ _ _ _ r₁ H₁ _ h₁ =>
        have ht₁ := EvalDP.hasType_RS he₀ hwt h₁
        have hbd₁ := hqb hwt h₁
        rw [residualSize_eq_card, resVerts_of_isNormal (RTy.isNormal_ofNorm _)] at hbd₁
        have hres_sz : residualSize (H₁.allocTree (op.evalTree (H₁.unfold r₁))).heap Γ₀ θ
            (Expr.prim op e₀).fv (RTy.ofNorm op.codTy)
            (H₁.allocTree (op.evalTree (H₁.unfold r₁))).root =
            (op.evalTree (H₁.unfold r₁)).cSize := by
          rw [residualSize_eq_card, resVerts_of_isNormal (RTy.isNormal_ofNorm _)]
          exact (H₁.allocTree_spec _).2.2.1
        rw [hres_sz]
        have hprim_le := hbb H₁ r₁ (by simpa [RTy.toNorm_ofNorm] using ht₁)
        refine le_trans hprim_le ?_
        rw [BTerm.eval_subst]
        have hcongr : b.eval (fun _ ↦ H₁.size r₁) =
            b.eval (Function.update (varResEnv H Γ₀ θ) 0 (H₁.size r₁)) := by
          apply BTerm.eval_congr; intro y hy
          have hy0 := Finset.mem_singleton.mp (hbv hy); subst hy0; simp
        rw [hcongr]
        apply BTerm.eval_mono hF; intro y
        by_cases hy0 : y = 0
        · subst hy0; simpa [Heap.size_eq_card_cVerts] using hbd₁
        · simp [hy0]

/-- **Theorem `t:sizebnd`** (`ms.tex:3110-3120`): for every `RS₁⁻` judgment `Γ ⊢ e : γ`, there is
a polynomial `q : BTerm ∅` over indeterminates `e.fv` bounding `‖e‖ θ` for all `θ : Γ`. -/
theorem theorem_sizebnd {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeRS1 Γ e (.ground γ)) :
    ∃ q : BTerm ∅, q.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
        Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        residualSize H' Γ θ e.fv γ r ≤ q.eval (varResEnv H Γ θ) :=
  theorem_sizebnd_ext primBound_none ht

/-- **Generalized `B(F)` DP-Cost Bound for `RS₁⁻ + I`** (Appendix A.3, `ms.tex:3615-3689`, and
Scholium `ms.tex:3570-3610`): every judgment `Γ ⊢_{RS₁⁻ + I} e : γ` has a `B(F)` bound on its
DP evaluation cost over indeterminates `e.fv`. -/
theorem theorem_dp_cost_ext {I : PrimOp → Prop} {F : Set (ℕ → ℕ)} (hPB : PrimBound I F)
    {Γ : Ctx RTy} {e : Expr} {γ : RTy} (ht : HasTypeRSExt I Γ e (.ground γ)) :
    ∃ p : BTerm F, p.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
        Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        c ≤ p.eval (varResEnv H Γ θ) := by
  suffices hgen : ∀ {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}, HasTypeRSExt I Γ e τ →
      match τ with
      | .ground _ =>
        ∃ p : BTerm F, p.vars ⊆ e.fv ∧
          ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
            Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
            c ≤ p.eval (varResEnv H Γ θ)
      | .arrow γ₁ _ =>
        ∃ (x : ℕ) (body : Expr) (p : BTerm F), e = .lam x body ∧ p.vars ⊆ body.fv ∧
          ∀ {H H' : Heap} {θ : Env} {r₁ r c : ℕ},
            Env.WellTypedR H Γ θ → H.HasType r₁ γ₁.toNorm →
            EvalDP body (θ.extend x r₁) H r H' c →
            c ≤ p.eval (Function.update (varResEnv H Γ θ) x (H.cNormSpan γ₁ r₁).card) by
    exact hgen ht
  intro Γ e τ hder
  have hF := hPB.1
  induction hder with
  | var _ _ =>
    refine ⟨.const 1, by simp, fun _ he ↦ ?_⟩
    cases he with | var _ _ => simp
  | @lam _ x γ₁ _ body _ _ ih =>
    obtain ⟨p, hpv, hpb⟩ := ih
    refine ⟨x, body, p, rfl, hpv, fun hwt hr₁ he ↦ ?_⟩
    have hbd := hpb (hwt.extend x hr₁) he
    rwa [varResEnv_extend] at hbd
  | @app Γ₀ _ e₁ γ₁ _ _ ha ihf iha =>
    obtain ⟨z, body, p₀, rfl, hp₀v, hp₀b⟩ := ihf
    obtain ⟨p₁, hp₁v, hp₁b⟩ := iha
    obtain ⟨q₁, hq₁v, hq₁b⟩ := theorem_sizebnd_ext hPB ha
    refine ⟨.add (.const 1) (.add p₁ (p₀.subst z q₁)), ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_const, BTerm.vars_add,
        Finset.mem_union, Finset.notMem_empty, false_or] at hy
      rcases hy with h1 | hs
      · exact Finset.mem_union_right _ (hp₁v h1)
      · have hsub := BTerm.vars_subst_subset p₀ q₁ z hs
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        rcases hsub with ⟨hne, hv⟩ | h1
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀v hv⟩)
        · exact Finset.mem_union_right _ (hq₁v h1)
    · cases he with
      | @app _ _ _ _ _ r₁ H₁ c₁ _ H₂ c₂ h₁ h₂ =>
        have ht₁ := EvalDP.hasType_RS ha hwt h₁
        have hc₁ := hp₁b hwt h₁
        have hnorm₁ : (H₁.cNormSpan γ₁ r₁).card ≤ q₁.eval (varResEnv H Γ₀ θ) :=
          le_trans (Finset.card_le_card (cNormSpan_subset_resVerts H₁ Γ₀ θ e₁.fv γ₁ r₁))
            (hq₁b hwt h₁)
        have hc₂ := hp₀b (hwt.mono h₁.prefix_le) ht₁ h₂
        rw [varResEnv_prefix_eq h₁.prefix_le hwt] at hc₂
        have hmono : p₀.eval (Function.update (varResEnv H Γ₀ θ) z (H₁.cNormSpan γ₁ r₁).card) ≤
            (p₀.subst z q₁).eval (varResEnv H Γ₀ θ) := by
          rw [BTerm.eval_subst]; apply BTerm.eval_mono hF; intro y
          by_cases hyz : y = z
          · subst hyz; simp [hnorm₁]
          · simp [hyz]
        simp only [BTerm.eval_const, BTerm.eval_add]; omega
  | unit =>
    refine ⟨.const 1, by simp, fun _ he ↦ ?_⟩
    cases he with | unit => simp
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨p₁, hp₁v, hp₁b⟩ := ih₁
    obtain ⟨p₂, hp₂v, hp₂b⟩ := ih₂
    refine ⟨.add (.const 1) (.add p₁ p₂), ?_, fun hwt he ↦ ?_⟩
    · intro y hy; simp only [BTerm.vars_const, BTerm.vars_add,
                    Finset.mem_union, Finset.notMem_empty, false_or] at hy
      rcases hy with h1 | h2
      · exact Finset.mem_union_left _ (hp₁v h1)
      · exact Finset.mem_union_right _ (hp₂v h2)
    · cases he with
      | pair h₁ h₂ _ _ =>
        have hc₁ := hp₁b hwt h₁
        have hc₂ := hp₂b (hwt.mono h₁.prefix_le) h₂
        rw [varResEnv_prefix_eq h₁.prefix_le hwt] at hc₂
        simp only [BTerm.eval_const, BTerm.eval_add]; omega
  | proj _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | proj h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                       BTerm.eval_add]; omega
  | inj _ _ _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | inj h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                      BTerm.eval_add]; omega
  | constr _ _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | constr h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                         BTerm.eval_add]; omega
  | destr _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | destr h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                        BTerm.eval_add]; omega
  | constrS _ _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | constrS h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                          BTerm.eval_add]; omega
  | destrS _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨.add (.const 1) p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | destrS h₁ _ => have := hpb hwt h₁; simp only [BTerm.eval_const,
                                                         BTerm.eval_add]; omega
  | @case Γ₀ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ _ _ h₀ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨p₀, hp₀v, hp₀b⟩ := ih₀
    obtain ⟨p₁, hp₁v, hp₁b⟩ := ih₁
    obtain ⟨p₂, hp₂v, hp₂b⟩ := ih₂
    obtain ⟨q₀, hq₀v, hq₀b⟩ := theorem_sizebnd_ext hPB h₀
    refine ⟨.add (.const 1) (.add p₀ (.add (p₁.subst x₁ q₀) (p₂.subst x₂ q₀))), ?_,
      fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_const, BTerm.vars_add,
        Finset.mem_union, Finset.notMem_empty, false_or] at hy
      rcases hy with h0 | hs1 | hs2
      · simp [hp₀v h0]
      · have hs := BTerm.vars_subst_subset p₁ q₀ x₁ hs1
        simp only [Finset.mem_union, Finset.mem_erase] at hs
        rcases hs with ⟨hne, hv⟩ | h0'
        · simp [hne, hp₁v hv]
        · simp [hq₀v h0']
      · have hs := BTerm.vars_subst_subset p₂ q₀ x₂ hs2
        simp only [Finset.mem_union, Finset.mem_erase] at hs
        rcases hs with ⟨hne, hv⟩ | h0'
        · simp [hne, hp₂v hv]
        · simp [hq₀v h0']
    · cases he with
      | @case _ _ _ _ _ _ _ r₀ H₀ _ b _ _ a _ H₁ _ he₀ hnd he_b =>
        have ht₀ := EvalDP.hasType_RS h₀ hwt he₀
        have hr₀ := ht₀.lt_len
        rw [H₀.hasType_eq hr₀] at ht₀
        rw [List.getElem?_eq_getElem hr₀, Option.some.injEq] at hnd
        rw [hnd] at ht₀
        have hc₀ := hp₀b hwt he₀
        have hns₀ := H₀.cNormSpan_inj hr₀ hnd (γ₁ := γ₁) (γ₂ := γ₂)
        have hnorm_a_le : (H₀.cNormSpan (if b then γ₁ else γ₂) a).card ≤
            q₀.eval (varResEnv H Γ₀ θ) := by
          rw [← hns₀]
          exact le_trans (Finset.card_le_card (cNormSpan_subset_resVerts H₀ Γ₀ θ e₀.fv _ r₀))
            (hq₀b hwt he₀)
        cases b with
        | true =>
          simp only [↓reduceIte,
            RTy.toNorm_sum, NormTy.sum.injEq] at ht₀
          simp only [↓reduceIte] at he_b hnorm_a_le
          obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
          have hc₁ := hp₁b ((hwt.mono he₀.prefix_le).extend x₁ ha_ty) he_b
          rw [varResEnv_extend, varResEnv_prefix_eq he₀.prefix_le hwt] at hc₁
          have hmono : p₁.eval (Function.update (varResEnv H Γ₀ θ) x₁ (H₀.cNormSpan γ₁ a).card) ≤
              (p₁.subst x₁ q₀).eval (varResEnv H Γ₀ θ) := by
            rw [BTerm.eval_subst]; apply BTerm.eval_mono hF; intro y
            by_cases hyx : y = x₁
            · subst hyx; simp [hnorm_a_le]
            · simp [hyx]
          simp only [BTerm.eval_const, BTerm.eval_add]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            RTy.toNorm_sum,
            NormTy.sum.injEq] at ht₀
          simp only [Bool.false_eq_true, ↓reduceIte] at he_b hnorm_a_le
          obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
          have hc₂ := hp₂b ((hwt.mono he₀.prefix_le).extend x₂ ha_ty) he_b
          rw [varResEnv_extend, varResEnv_prefix_eq he₀.prefix_le hwt] at hc₂
          have hmono : p₂.eval (Function.update (varResEnv H Γ₀ θ) x₂ (H₀.cNormSpan γ₂ a).card) ≤
              (p₂.subst x₂ q₀).eval (varResEnv H Γ₀ θ) := by
            rw [BTerm.eval_subst]; apply BTerm.eval_mono hF; intro y
            by_cases hyx : y = x₂
            · subst hyx; simp [hnorm_a_le]
            · simp [hyx]
          simp only [BTerm.eval_const, BTerm.eval_add]; omega
  | @fold Γ₀ P z e₀ e₁ γ _ hstep he₁ ih₀ ih₁ =>
    obtain ⟨z', e₀', p₀, heq, hp₀v, hp₀b⟩ := ih₀
    injection heq with hz he₀'
    subst hz; subst he₀'
    obtain ⟨p₁, hp₁v, hp₁b⟩ := ih₁
    obtain ⟨q₁, hq₁v, hq₁b⟩ := theorem_sizebnd_ext hPB he₁
    refine ⟨.add (.const 1) (.add p₁ (.mul q₁ (.add (.const 1) (p₀.subst z q₁)))), ?_,
      fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_const, BTerm.vars_add, BTerm.vars_mul,
        Finset.mem_union, Finset.notMem_empty, false_or] at hy
      rcases hy with h1 | h1' | hs
      · exact Finset.mem_union_right _ (hp₁v h1)
      · exact Finset.mem_union_right _ (hq₁v h1')
      · have hsub := BTerm.vars_subst_subset p₀ q₁ z hs
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        rcases hsub with ⟨hne, hv⟩ | h1''
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀v hv⟩)
        · exact Finset.mem_union_right _ (hq₁v h1'')
    · cases he with
      | @fold _ _ _ _ _ _ _ r₁ H₁ c₁ memo H₂ c₂ h₁ hfold _ =>
        have ht₁ := EvalDP.hasType_RS he₁ hwt h₁
        have hspec := H₁.recNodes_spec ht₁
        have hstep_body : HasTypeRSExt I (Γ₀.extend z (P.applyRTy γ.toSafe)) e₀
            (.ground γ.toSafe) := by
          cases hstep with | lam _ hb => exact hb
        have hc₁ := hp₁b hwt h₁
        have hbd₁ := hq₁b hwt h₁
        rw [residualSize_eq_card,
          resVerts_of_isNormal (show (RTy.normMu P).isNormal = true from rfl)]
          at hbd₁
        let B := (p₀.subst z q₁).eval (varResEnv H Γ₀ θ)
        have hloop : ∀ (ws : List ℕ) (Hc H_fin : Heap) (memo_i memo_f : ℕ → ℕ) (cf : ℕ),
            H₁.Prefix Hc →
            ws.Pairwise (· < ·) →
            (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
            (∀ u ∈ H₁.recNodes P r₁, u ∉ ws → Hc.HasType (memo_i u) γ.toNorm) →
            EvalDPFold H₁ P γ.toNorm z e₀ θ ws Hc memo_i memo_f H_fin cf →
            cf ≤ ws.length * (1 + B) := by
          intro ws
          induction ws with
          | nil =>
            intro _ _ _ _ _ _ _ _ _ hf
            cases hf with | nil => simp
          | cons w rest ihws =>
            intro Hc H_fin memo_i memo_f cf hsrc hpw hsub hinv hf
            rw [List.pairwise_cons] at hpw
            cases hf with
            | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w c_step _ _ c_rest c_w
                hnd happ hst hrest =>
              have hw_mem := hsub w (by simp)
              obtain ⟨hw_ty, c_w', hcw_nd, hch_spec⟩ := hspec w hw_mem
              rw [hnd] at hcw_nd; injection hcw_nd with hcw_eq; injection hcw_eq with _ hcw_eq
              subst hcw_eq
              have hw_lt := hw_ty.lt_len
              have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
                have h := hw_ty; rw [H₁.hasType_eq hw_lt] at h
                rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
                rw [hnd] at h; exact h.2
              have hch_ty : ∀ q ∈ H₁.polyIdChildren P c_w, Hc.HasType (memo_i q) γ.toNorm := by
                intro q hq
                obtain ⟨hqw, hqmem⟩ := hch_spec q hq
                exact hinv q hqmem (by
                  simp only [List.mem_cons, not_or]
                  exact ⟨Nat.ne_of_lt hqw, fun hm ↦ by have := hpw.1 q hm; omega⟩)
              obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, hns_arg, _⟩ :=
                H₁.applyPHeap_spec hsrc hcw_ty hch_ty
              rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
              subst hHa; subst hra
              have hp_H_arg := Heap.prefix_trans h₁.prefix_le (Heap.prefix_trans hsrc hp_arg)
              have ht_w := EvalDP.hasType_RS hstep_body
                ((hwt.mono hp_H_arg).extend z (by simpa [PolyF.toNorm_applyRTy] using ht_arg)) hst
              have hns_le : (H_arg.cNormSpan (P.applyRTy γ.toSafe) r_arg).card ≤
                  q₁.eval (varResEnv H Γ₀ θ) := by
                have hcw_sub : H₁.cVerts c_w ⊆ H₁.cVerts r₁ := by
                  have hw_r := (Finset.mem_filter.mp (H₁.recNodes_subset_cVerts P r₁ hw_mem)).1
                  intro x hx; simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hx ⊢
                  have hcr : c_w ∈ H₁.reach w := by
                    rw [H₁.reach_eq hw_lt]
                    rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
                    rw [hnd]; exact Finset.mem_insert_of_mem (H₁.mem_reach_self hcw_ty.lt_len)
                  exact ⟨H₁.reach_trans (H₁.reach_trans hw_r hcr) hx.1, hx.2⟩
                rw [toSafe_ofNorm_toNorm] at hns_arg
                exact le_trans (Finset.card_le_card (Finset.Subset.trans hns_arg hcw_sub)) hbd₁
              have hc_step := hp₀b (hwt.mono hp_H_arg)
                (by simpa [PolyF.toNorm_applyRTy] using ht_arg) hst
              rw [varResEnv_prefix_eq hp_H_arg hwt] at hc_step
              have hc_le_B : c_step ≤ B := by
                refine le_trans hc_step ?_
                dsimp only [B]; rw [BTerm.eval_subst]
                apply BTerm.eval_mono hF; intro y
                by_cases hyz : y = z
                · subst hyz; simp [hns_le]
                · simp [hyz]
              have hp_step := Heap.prefix_trans hp_arg hst.prefix_le
              have hc_rest := ihws H_next H_fin (Function.update memo_i w r_w) memo_f c_rest
                (Heap.prefix_trans hsrc hp_step) hpw.2 (fun u hu ↦ hsub u (by simp [hu]))
                (fun u humem hunot ↦ by
                  by_cases huw : u = w
                  · subst huw; rw [Function.update_self]
                    simpa [RTy.toNorm_toSafe] using ht_w
                  · rw [Function.update_of_ne huw]
                    exact (hinv u humem (by simp [huw, hunot])).mono hp_step) hrest
              simp only [List.length_cons]
              nlinarith
        have hc₂ := hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ H' (fun _ ↦ 0) memo c₂
          (Heap.prefix_refl _) (sort_pairwise_lt _) (fun w hw ↦ (Finset.mem_sort _).mp hw)
          (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot) hfold
        rw [Finset.length_sort] at hc₂
        have hrec_le : (H₁.recNodes P r₁).card ≤ q₁.eval (varResEnv H Γ₀ θ) :=
          le_trans (H₁.card_recNodes_le_size P r₁) hbd₁
        have hmul : (H₁.recNodes P r₁).card * (1 + B) ≤
            q₁.eval (varResEnv H Γ₀ θ) * (1 + (p₀.subst z q₁).eval (varResEnv H Γ₀ θ)) :=
          Nat.mul_le_mul_right (1 + B) hrec_le
        simp only [BTerm.eval_const, BTerm.eval_add, BTerm.eval_mul]
        omega
  | toSafe _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | toSafe h₀ => exact hpb hwt h₀
  | toNorm _ _ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    refine ⟨p₀, by simpa using hpv, fun hwt he ↦ ?_⟩
    cases he with | toNorm h₀ => exact hpb hwt h₀
  | @prim Γ₀ op e₀ hop _ he₀ ih =>
    obtain ⟨p₀, hpv, hpb⟩ := ih
    obtain ⟨q₀, hqv, hqb⟩ := theorem_sizebnd_ext hPB he₀
    obtain ⟨b, hbv, hbb⟩ := hPB.2 op hop
    refine ⟨.add (.const 1) (.add p₀ (b.subst 0 q₀)), ?_, fun {H H'} {θ r c} hwt he ↦ ?_⟩
    · intro y hy
      simp only [BTerm.vars_const, BTerm.vars_add,
        Finset.mem_union, Finset.notMem_empty, false_or] at hy
      rcases hy with h0 | hs
      · simpa using hpv h0
      · have hsub := BTerm.vars_subst_subset b q₀ 0 hs
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        rcases hsub with ⟨hne, hv⟩ | h0'
        · exact absurd (Finset.mem_singleton.mp (hbv hv)) hne
        · simpa using hqv h0'
    · cases he with
      | @prim _ _ _ _ r₁ H₁ _ h₁ =>
        have ht₁ := EvalDP.hasType_RS he₀ hwt h₁
        have hc₁ := hpb hwt h₁
        have hbd₁ := hqb hwt h₁
        rw [residualSize_eq_card, resVerts_of_isNormal (RTy.isNormal_ofNorm _)] at hbd₁
        have hprim_le := hbb H₁ r₁ (by simpa [RTy.toNorm_ofNorm] using ht₁)
        have hcongr : b.eval (fun _ ↦ H₁.size r₁) =
            b.eval (Function.update (varResEnv H Γ₀ θ) 0 (H₁.size r₁)) := by
          apply BTerm.eval_congr; intro y hy
          have hy0 := Finset.mem_singleton.mp (hbv hy); subst hy0; simp
        have hmono : b.eval (fun _ ↦ H₁.size r₁) ≤ (b.subst 0 q₀).eval (varResEnv H Γ₀ θ) := by
          rw [hcongr, BTerm.eval_subst]
          apply BTerm.eval_mono hF; intro y
          by_cases hy0 : y = 0
          · subst hy0; simpa [Heap.size_eq_card_cVerts] using hbd₁
          · simp [hy0]
        simp only [BTerm.eval_const, BTerm.eval_add]; omega

/-- **Appendix A.3 Polynomial DP-Cost Theorem for `RS₁⁻`** (`ms.tex:3615-3626`): every open
`RS₁⁻` judgment has a polynomial DP-cost bound over indeterminates `e.fv`. -/
theorem theorem_dp_cost_RS1 {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeRS1 Γ e (.ground γ)) :
    ∃ p : BTerm ∅, p.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
        Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        c ≤ p.eval (varResEnv H Γ θ) :=
  theorem_dp_cost_ext primBound_none ht

/-- Helper converting any closed `RS₁⁻ + I` arrow judgment with `PrimBound I ∅` into
`IsPolyCostDP`. -/
private theorem isPolyCostDP_of_primBound_empty {I : PrimOp → Prop} (hPB : PrimBound I ∅)
    {f : Expr} {γ₁ : NormTy} {γ₀ : RTy}
    (hf : HasTypeRSExt I [] f (.arrow (RTy.ofNorm γ₁) γ₀)) :
    IsPolyCostDP f γ₁ := by
  cases hf with
  | @lam _ x _ _ body _ hbody =>
    obtain ⟨p, hpv, hpb⟩ := theorem_dp_cost_ext hPB hbody
    have hpvars : p.vars ⊆ {x} := by
      intro y hy
      have hy_fv := hpv hy
      -- Every free variable of `body` is in `Ctx.extend [] x (RTy.ofNorm γ₁)`, so `y = x`.
      have hmem : ∀ {Γ' : Ctx RTy} {e' : Expr} {τ' : RS1Ty},
          HasTypeRSExt I Γ' e' τ' → ∀ z ∈ e'.fv, ∃ σ, Γ'.lookup z = some σ := by
        intro Γ' e' τ' hd
        induction hd with
        | var hlu _ =>
          intro z hz; simp only [Expr.fv_var,
                        Finset.mem_singleton] at hz; subst hz; exact ⟨_, hlu⟩
        | @lam _ w _ _ _ _ _ ih =>
          intro z hz; simp only [Expr.fv_lam,
                        Finset.mem_erase] at hz
          obtain ⟨σ, hσ⟩ := ih z hz.2; rw [Ctx.lookup_extend_ne _ hz.1] at hσ; exact ⟨σ, hσ⟩
        | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
          intro z hz; simp only [Expr.fv_lam, Expr.fv_app,
                        Expr.fv_pair,
                        Expr.fv_fold,
                        Finset.mem_union] at hz
          exact hz.elim (ih₀ z) (ih₁ z)
        | unit => intro z hz; simp at hz
        | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih | constrS _ _ ih | destrS _ ih
        | toSafe _ ih | toNorm _ _ ih | prim _ _ _ ih =>
          intro z hz; exact ih z (by simpa using hz)
        | @case _ _ z₁ _ z₂ _ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
          intro z hz; simp only [
                        Expr.fv_case,
                        Finset.mem_union,
                        Finset.mem_erase] at hz
          rcases hz with (h0 | ⟨hne1, h1⟩) | ⟨hne2, h2⟩
          · exact ih₀ z h0
          · obtain ⟨σ, hσ⟩ := ih₁ z h1; rw [Ctx.lookup_extend_ne _ hne1] at hσ; exact ⟨σ, hσ⟩
          · obtain ⟨σ, hσ⟩ := ih₂ z h2; rw [Ctx.lookup_extend_ne _ hne2] at hσ; exact ⟨σ, hσ⟩
      obtain ⟨σ, hσ⟩ := hmem hbody y hy_fv
      by_cases hyx : y = x
      · exact Finset.mem_singleton.mpr hyx
      · simp [Ctx.lookup_extend_ne _ hyx] at hσ
    refine ⟨Polynomial.C 2 + p.toPoly x, fun H x₁ r₁ hr₁ r₀ H' c he ↦ ?_⟩
    cases he with
    | app he_var he_body =>
      cases he_var with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hwt_b : Env.WellTypedR H (Ctx.extend [] x (RTy.ofNorm γ₁))
            (Env.extend [(x₁, r₁)] x r₁) := by
          intro y τ hlu'
          rw [Ctx.lookup_toNorm] at hlu'
          by_cases hyx : y = x
          · subst hyx
            simp only [Ctx.lookup_extend_self, Option.map_some, Option.some.injEq,
              RTy.toNorm_ofNorm] at hlu'
            subst hlu'; exact ⟨r₁, by simp, hr₁⟩
          · simp [Ctx.lookup_extend_ne _ hyx] at hlu'
        have hc_b := hpb hwt_b he_body
        have hval : (p.toPoly x).eval (H.size r₁) =
            p.eval (varResEnv H (Ctx.extend [] x (RTy.ofNorm γ₁))
              (Env.extend [(x₁, r₁)] x r₁)) := by
          have hρx : varResEnv H (Ctx.extend [] x (RTy.ofNorm γ₁)) (Env.extend [(x₁, r₁)] x r₁) x =
              H.size r₁ := by
            simp [varResEnv_eq_lookup, H.cNormSpan_of_isNormal (RTy.isNormal_ofNorm γ₁),
              Heap.size_eq_card_cVerts]
          rw [← hρx]
          exact BTerm.eval_toPoly hpvars _
        simp only [Polynomial.eval_add, Polynomial.eval_C, hval]
        omega

/-- **Theorem `t:rsmi:sound:1` (Polynomial-time soundness for `RS₁⁻`)** (`ms.tex:1736-1739`):
every closed `RS₁⁻` function `f : γ₁ → γ₀` with normal domain `γ₁` is DP-poly-cost. -/
theorem theorem_rsmi_sound_1 {f : Expr} {γ₁ : NormTy} {γ₀ : RTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) γ₀)) :
    IsPolyCostDP f γ₁ :=
  isPolyCostDP_of_primBound_empty primBound_none hf

/-- Direct soundness proof for `RS₁.₁⁻` via the `B(∅)` Scholium (`ms.tex:3581-3586`,
and Theorem `t:rsmii:sound`, `ms.tex:2703-2713`). -/
theorem theorem_rsmii_sound_direct {f : Expr} {γ₁ : NormTy} {γ₀ : RTy}
    (hf : HasTypeRS11 [] f (.arrow (RTy.ofNorm γ₁) γ₀)) :
    IsPolyCostDP f γ₁ :=
  isPolyCostDP_of_primBound_empty primBound_cs hf

/-- **Scholium for `K = RS₁⁻ + {exp}`** (`ms.tex:3588-3597`): every `K`-judgment is both
residual-size and DP-cost bounded in `B({m ↦ 1 + 2^m})`. -/
theorem theorem_K_elementary_bound {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeK Γ e (.ground γ)) :
    (∃ q : BTerm { fun m ↦ 1 + 2 ^ m }, q.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ}, Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        residualSize H' Γ θ e.fv γ r ≤ q.eval (varResEnv H Γ θ)) ∧
    (∃ p : BTerm { fun m ↦ 1 + 2 ^ m }, p.vars ⊆ e.fv ∧
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ}, Env.WellTypedR H Γ θ → EvalDP e θ H r H' c →
        c ≤ p.eval (varResEnv H Γ θ)) :=
  ⟨theorem_sizebnd_ext primBound_exp ht, theorem_dp_cost_ext primBound_exp ht⟩

end Papers.arxiv_2205_10348
