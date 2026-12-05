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

public import Papers.arxiv_2205_10348.CekSim

/-!
# Sequential `RS₁⁻ → S₁⁻` TD-Poly-Cost Bridge and Safe Scalar Combinators

This module provides:
1. The bridge `rs1_seq_to_s1_td_poly`: any closed `RS₁⁻` function with sequential erased folds
   erases to a closed **TD-poly-cost** `S₁⁻` function computing the same value-tree map
   (combining Theorem `t:rsmi:sound:1` and Lemma `l:costs`(c)).
2. Sequentiality lemmas (`allFoldsSequential = true`) for erased `RS₁⁻` combinators from
   `TreeSize` and `CekGadgets`.
3. The generic clocked safe iterator `eIterCtxS` over `tyNat`.
4. Safe scalar combinators (`ePredS`, `eEqBoolS`, `eAndBoolS`, `eEqNatS`, `eAddNatS`,
   `eStringLitS`, `eEqStringS`) with typing, sequentiality, and exact `EvalVal` semantics.

## Main definitions
- `eIterCtxS`, `ePredS`, `eEqBoolS`, `eAndBoolS`, `eEqNatStep`, `eEqNatS`, `eAddNatStep`,
  `eAddNatS`, `eStringLitS`, `eEqStringStep`, `eEqStringS`.

## Main results
- `rs1_seq_to_s1_td_poly`, `hasTypeRS1_eIterCtxS`, `evalVal_eIterCtxS`, and typing,
  sequentiality, and `EvalVal` specifications for all safe scalar combinators.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Value-Tree Typing Helpers -/

/-- `ValTree.ofBool b` has type `tyBool`. -/
theorem hasType_ofBool (b : Bool) : (ValTree.ofBool b).HasType tyBool := by
  cases b
  · exact .inj_right .unit
  · exact .inj_left .unit

/-- `ValTree.ofBits bs` has type `tyString`. -/
theorem hasType_ofBits (bs : List Bool) : (ValTree.ofBits bs).HasType tyString :=
  hasType_ofList fun u hu ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
    exact hasType_ofBool b

/-- Typed pair evaluation helper eliminating `.tyOf` rewriting boilerplate. -/
theorem evalVal_pair' {e₁ e₂ : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {v₁ v₂ : ValTree}
    (ht₁ : v₁.HasType t₁) (ht₂ : v₂.HasType t₂)
    (h₁ : EvalVal e₁ ρ v₁) (h₂ : EvalVal e₂ ρ v₂) :
    EvalVal (.pair e₁ e₂) ρ (.pair t₁ t₂ v₁ v₂) := by
  have hp := EvalVal.pair h₁ h₂
  rwa [ValTree.tyOf_eq_of_hasType ht₁, ValTree.tyOf_eq_of_hasType ht₂] at hp

/-- First-projection evaluation helper without unreduced `if true = true`. -/
theorem evalVal_proj_true {e : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {v₁ v₂ : ValTree}
    (he : EvalVal e ρ (.pair t₁ t₂ v₁ v₂)) : EvalVal (.proj true e) ρ v₁ :=
  EvalVal.proj (b := true) he

/-- Second-projection evaluation helper without unreduced `if false = true`. -/
theorem evalVal_proj_false {e : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {v₁ v₂ : ValTree}
    (he : EvalVal e ρ (.pair t₁ t₂ v₁ v₂)) : EvalVal (.proj false e) ρ v₂ :=
  EvalVal.proj (b := false) he

/-! ### Sequential `RS₁⁻` to TD-Poly-Cost `S₁⁻` Bridge -/

/-- Any closed `RS₁⁻` function `f : γ₁ → γ₀` whose erased `S₁⁻` form is sequential
erases to a closed TD-poly-cost `S₁⁻` function computing the exact same `ValTree` map. -/
theorem rs1_seq_to_s1_td_poly {f : Expr} {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    (hseq : f.eraseRS1.allFoldsSequential = true)
    (hcomp : ComputesFun f γ₁ γ₀ F) :
    HasTypeS1 [] f.eraseRS1 (.arrow γ₁ γ₀) ∧
    ComputesFun f.eraseRS1 γ₁ γ₀ F ∧
    IsPolyCostTD f.eraseRS1 γ₁ := by
  have hs1 : HasTypeS1 [] f.eraseRS1 (.arrow γ₁ γ₀) := by
    simpa [RTy.toNorm_ofNorm] using hf.erase_hasTypeS1
  have hcomp' : ComputesFun f.eraseRS1 γ₁ γ₀ F := fun H x₁ r₁ hr₁ ↦ by
    obtain ⟨r₀, H', c, hdp, hty, hunf⟩ := hcomp H x₁ r₁ hr₁
    exact ⟨r₀, H', c, hdp.eraseRS1, hty, hunf⟩
  have hdp_poly : IsPolyCostDP f.eraseRS1 γ₁ := by
    obtain ⟨q, hq⟩ := theorem_rsmi_sound_1 hf
    refine ⟨q, fun H x₁ r₁ hr₁ r₀ H' c he ↦ ?_⟩
    obtain ⟨r₀', H'', c', hdp', _, _⟩ := hcomp H x₁ r₁ hr₁
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he hdp'.eraseRS1
    exact hq H x₁ r₁ hr₁ r₀ H' c hdp'
  exact ⟨hs1, hcomp', lemma_costs_c hs1 hseq hdp_poly⟩

/-! ### `allFoldsSequential` Helpers for Erased `RS₁⁻` Combinators -/

/-- `polyNat` is sequential (`degree = 1 ≤ 1`). -/
theorem degree_polyNat : polyNat.degree = 1 := rfl

/-- `polyList α` is sequential (`degree = 1 ≤ 1`). -/
theorem degree_polyList (α : NormTy) : (polyList α).degree = 1 := rfl

/-- `eZero` has sequential folds after erasure. -/
theorem seq_eZero : eZero.eraseRS1.allFoldsSequential = true := rfl

/-- `eSucc e` preserves sequentiality after erasure. -/
theorem seq_eSucc {e : Expr} (h : e.eraseRS1.allFoldsSequential = true) :
    (eSucc e).eraseRS1.allFoldsSequential = true := h

/-- `eSuccS e` preserves sequentiality after erasure. -/
theorem seq_eSuccS {e : Expr} (h : e.eraseRS1.allFoldsSequential = true) :
    (eSuccS e).eraseRS1.allFoldsSequential = true := h

/-- `eNumeral n` has sequential folds after erasure. -/
theorem seq_eNumeral : ∀ n : ℕ, (eNumeral n).eraseRS1.allFoldsSequential = true
  | 0 => rfl
  | n + 1 => seq_eNumeral n

/-- `eConsS α hd tl` preserves sequentiality after erasure. -/
theorem seq_eConsS (α : NormTy) {hd tl : Expr}
    (h₁ : hd.eraseRS1.allFoldsSequential = true) (h₂ : tl.eraseRS1.allFoldsSequential = true) :
    (eConsS α hd tl).eraseRS1.allFoldsSequential = true := by
  simp [h₁, h₂]

/-- `eTailS α` has sequential folds after erasure. -/
theorem seq_eTailS (α : NormTy) : (eTailS α).eraseRS1.allFoldsSequential = true := rfl

/-- `ePow x k` has sequential folds after erasure. -/
theorem seq_ePow (x : ℕ) : ∀ k : ℕ, (ePow x k).eraseRS1.allFoldsSequential = true
  | 0 => seq_eNumeral 1
  | k + 1 => by simp [ePow, Expr.eraseRS1, Expr.allFoldsSequential, seq_eTimes, seq_ePow x k]

/-- `ePolyAux q x k` has sequential folds after erasure. -/
theorem seq_ePolyAux (q : Polynomial ℕ) (x : ℕ) :
    ∀ k : ℕ, (ePolyAux q x k).eraseRS1.allFoldsSequential = true
  | 0 => rfl
  | k + 1 => by
    simp [ePolyAux, Expr.eraseRS1, Expr.allFoldsSequential, seq_ePlus, seq_eTimes, seq_eNumeral,
      seq_ePow, seq_ePolyAux q x k]

/-- `ePoly q` has sequential folds after erasure. -/
theorem seq_ePoly (q : Polynomial ℕ) : (ePoly q).eraseRS1.allFoldsSequential = true :=
  seq_ePolyAux q 0 _

/-- Mutual sequentiality for `eDefaultS` and `eDefaultPolyS`. -/
theorem seq_eDefaultS_mutual :
    (∀ t : NormTy, (eDefaultS t).eraseRS1.allFoldsSequential = true) ∧
    (∀ (P : PolyF) (x : NormTy), (eDefaultPolyS P x).eraseRS1.allFoldsSequential = true) := by
  refine ⟨fun t ↦ ?_, fun P ↦ ?_⟩
  · refine NormTy.rec
      (motive_1 := fun t ↦ (eDefaultS t).eraseRS1.allFoldsSequential = true)
      (motive_2 := fun P ↦ ∀ x, (eDefaultPolyS P x).eraseRS1.allFoldsSequential = true)
      rfl (fun _ ihP ↦ ihP _) (fun _ _ ih₁ _ ↦ ih₁)
      (fun _ _ ih₁ ih₂ ↦ by
        simp [eDefaultS, ih₁, ih₂])
      (fun _ ↦ rfl) (fun _ ih _ ↦ ih)
      (fun _ _ ih₁ ih₂ x ↦ by
        simp only [eDefaultPolyS]
        split_ifs <;> simp [ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x ↦ by
        simp [eDefaultPolyS, ih₁ x, ih₂ x]) t
  · refine PolyF.rec
      (motive_1 := fun t ↦ (eDefaultS t).eraseRS1.allFoldsSequential = true)
      (motive_2 := fun P ↦ ∀ x, (eDefaultPolyS P x).eraseRS1.allFoldsSequential = true)
      rfl (fun _ ihP ↦ ihP _) (fun _ _ ih₁ _ ↦ ih₁)
      (fun _ _ ih₁ ih₂ ↦ by
        simp [eDefaultS, ih₁, ih₂])
      (fun _ ↦ rfl) (fun _ ih _ ↦ ih)
      (fun _ _ ih₁ ih₂ x ↦ by
        simp only [eDefaultPolyS]
        split_ifs <;> simp [ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x ↦ by
        simp [eDefaultPolyS, ih₁ x, ih₂ x]) P

/-- `eDefaultS t` has sequential folds after erasure. -/
theorem seq_eDefaultS (t : NormTy) : (eDefaultS t).eraseRS1.allFoldsSequential = true :=
  seq_eDefaultS_mutual.1 t

/-- `eInjSumListS tys i e` preserves sequentiality after erasure. -/
theorem seq_eInjSumListS : ∀ (tys : List NormTy) (i : ℕ) {e : Expr},
    e.eraseRS1.allFoldsSequential = true →
    (eInjSumListS tys i e).eraseRS1.allFoldsSequential = true
  | [], _, _, _ => rfl
  | [_], _, _, h => h
  | _ :: _ :: _, 0, _, h => h
  | _ :: t :: ts, i + 1, _, h => seq_eInjSumListS (t :: ts) i h

/-- `eCaseSumListS tys z x scrut branches` preserves sequentiality after erasure. -/
theorem seq_eCaseSumListS : ∀ (tys : List NormTy) (z x : ℕ) {scrut : Expr}
    {branches : Fin tys.length → Expr},
    scrut.eraseRS1.allFoldsSequential = true →
    (∀ i, (branches i).eraseRS1.allFoldsSequential = true) →
    (eCaseSumListS tys z x scrut branches).eraseRS1.allFoldsSequential = true
  | [], _, _, _, _, _, _ => rfl
  | [_], _, _, _, branches, hsc, hbr => by
    simp [eCaseSumListS, Expr.eraseRS1, Expr.allFoldsSequential, hsc, hbr 0]
  | _ :: t :: ts, z, x, _, branches, hsc, hbr => by
    simp only [eCaseSumListS, Expr.eraseRS1, Expr.allFoldsSequential, Bool.and_eq_true]
    exact ⟨⟨hsc, hbr 0⟩, seq_eCaseSumListS (t :: ts) z x rfl (fun i ↦ hbr i.succ)⟩

/-- `eExtractSumListS tys i hi` has sequential folds after erasure. -/
theorem seq_eExtractSumListS (tys : List NormTy) (i : ℕ) (hi : i < tys.length) :
    (eExtractSumListS tys i hi).eraseRS1.allFoldsSequential = true := by
  refine seq_eCaseSumListS tys 1 2 rfl fun j ↦ ?_
  split_ifs
  · rfl
  · exact seq_eDefaultS _

/-- `eGrdPair tys` has sequential folds after erasure. -/
theorem seq_eGrdPair (tys : List NormTy) :
    (eGrdPair tys).eraseRS1.allFoldsSequential = true := by
  refine seq_eCaseSumListS tys 1 2 rfl fun i ↦ seq_eCaseSumListS tys 3 4 rfl fun j ↦ ?_
  dsimp only; split_ifs
  · exact seq_eInjSumListS _ _ (by simp)
  · exact seq_eDefaultS _

/-- `eGrdInj tys b t₁ t₂` has sequential folds after erasure. -/
theorem seq_eGrdInj (tys : List NormTy) (b : Bool) (t₁ t₂ : NormTy) :
    (eGrdInj tys b t₁ t₂).eraseRS1.allFoldsSequential = true := by
  by_cases h : t₁.isInhabited = true ∧ t₂.isInhabited = true ∧
      NormTy.sum t₁ t₂ ∈ tys ∧ (if b then t₁ else t₂) ∈ tys
  · rw [eGrdInj_pos tys b t₁ t₂ h]
    refine seq_eInjSumListS _ _ ?_
    simp [seq_eExtractSumListS]
  · rw [eGrdInj_neg tys b t₁ t₂ h]
    exact seq_eDefaultS _

/-- `eGrdConstr tys P` has sequential folds after erasure. -/
theorem seq_eGrdConstr (tys : List NormTy) (P : PolyF) :
    (eGrdConstr tys P).eraseRS1.allFoldsSequential = true := by
  by_cases h : (NormTy.mu P).isInhabited = true ∧
      NormTy.mu P ∈ tys ∧ P.applyNorm (.mu P) ∈ tys
  · rw [eGrdConstr_pos tys P h]
    refine seq_eInjSumListS _ _ ?_
    simp [seq_eExtractSumListS]
  · rw [eGrdConstr_neg tys P h]
    exact seq_eDefaultS _

/-- Mutual sequentiality for `treeSizeExpr`, `tallyPolyNorm`, and `tallyPolySafe`. -/
theorem seq_treeSizeExpr_mutual :
    (∀ t : NormTy, t.isHSeq = true → (treeSizeExpr t).eraseRS1.allFoldsSequential = true) ∧
    (∀ P : PolyF, P.constsHSeq = true →
      (P.degree = 0 → ∀ e, e.eraseRS1.allFoldsSequential = true →
        (tallyPolyNorm P e).eraseRS1.allFoldsSequential = true) ∧
      (P.degree ≤ 1 → ∀ e, e.eraseRS1.allFoldsSequential = true →
        (tallyPolySafe P e).eraseRS1.allFoldsSequential = true)) := by
  refine ⟨fun t ↦ ?_, fun P ↦ ?_⟩
  · refine NormTy.rec
      (motive_1 := fun t ↦
        t.isHSeq = true → (treeSizeExpr t).eraseRS1.allFoldsSequential = true)
      (motive_2 := fun P ↦ P.constsHSeq = true →
        (P.degree = 0 → ∀ e, e.eraseRS1.allFoldsSequential = true →
          (tallyPolyNorm P e).eraseRS1.allFoldsSequential = true) ∧
        (P.degree ≤ 1 → ∀ e, e.eraseRS1.allFoldsSequential = true →
          (tallyPolySafe P e).eraseRS1.allFoldsSequential = true))
      (fun _ ↦ rfl)
      (fun P ihP hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true, decide_eq_true_eq] at hh
        simp [treeSizeExpr, hh.1, seq_eSuccS ((ihP hh.2).2 hh.1 (.var 1) rfl)])
      (fun _ _ ih₁ ih₂ hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
        simp [treeSizeExpr, ih₁ hh.1, ih₂ hh.2])
      (fun _ _ ih₁ ih₂ hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
        simp [treeSizeExpr, seq_ePlus, ih₁ hh.1, ih₂ hh.2])
      (fun _ ↦ ⟨fun h ↦ by simp at h, fun _ _ he ↦ he⟩)
      (fun _ ihc hc ↦ ⟨fun _ _ he ↦ by
        simp [tallyPolyNorm, ihc hc, he],
        fun _ _ he ↦ by
        simp [tallyPolySafe, ihc hc, he]⟩)
      (fun _ _ ih₁ ih₂ hc ↦ by
        simp only [PolyF.constsHSeq, Bool.and_eq_true] at hc
        refine ⟨fun hd _ he ↦ ?_, fun hd _ he ↦ ?_⟩
        · simp only [PolyF.degree_sum,
            Nat.max_eq_zero_iff] at hd
          simp [tallyPolyNorm, he, (ih₁ hc.1).1 hd.1 (.var 2) rfl, (ih₂ hc.2).1 hd.2 (.var 2) rfl]
        · simp only [PolyF.degree_sum,
            Nat.max_le] at hd
          simp [tallyPolySafe, he, (ih₁ hc.1).2 hd.1 (.var 2) rfl, (ih₂ hc.2).2 hd.2 (.var 2) rfl])
      (fun _ _ ih₁ ih₂ hc ↦ by
        simp only [PolyF.constsHSeq, Bool.and_eq_true] at hc
        refine ⟨fun hd e he ↦ ?_, fun hd e he ↦ ?_⟩
        · simp only [PolyF.degree_prod,
            Nat.add_eq_zero_iff] at hd
          simp [tallyPolyNorm, seq_ePlus, (ih₁ hc.1).1 hd.1 (.proj true e) he,
            (ih₂ hc.2).1 hd.2 (.proj false e) he]
        · simp only [PolyF.degree_prod] at hd
          unfold tallyPolySafe; split_ifs with h0
          · simp [seq_ePlus', (ih₁ hc.1).1 h0 (.proj true e) he,
              (ih₂ hc.2).2 (by omega) (.proj false e) he]
          · simp [seq_ePlus', (ih₁ hc.1).2 (by omega) (.proj true e) he,
              (ih₂ hc.2).1 (by omega) (.proj false e) he])
      t
  · refine PolyF.rec
      (motive_1 := fun t ↦
        t.isHSeq = true → (treeSizeExpr t).eraseRS1.allFoldsSequential = true)
      (motive_2 := fun P ↦ P.constsHSeq = true →
        (P.degree = 0 → ∀ e, e.eraseRS1.allFoldsSequential = true →
          (tallyPolyNorm P e).eraseRS1.allFoldsSequential = true) ∧
        (P.degree ≤ 1 → ∀ e, e.eraseRS1.allFoldsSequential = true →
          (tallyPolySafe P e).eraseRS1.allFoldsSequential = true))
      (fun _ ↦ rfl)
      (fun P ihP hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true, decide_eq_true_eq] at hh
        simp [treeSizeExpr, hh.1, seq_eSuccS ((ihP hh.2).2 hh.1 (.var 1) rfl)])
      (fun _ _ ih₁ ih₂ hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
        simp [treeSizeExpr, ih₁ hh.1, ih₂ hh.2])
      (fun _ _ ih₁ ih₂ hh ↦ by
        simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
        simp [treeSizeExpr, seq_ePlus, ih₁ hh.1, ih₂ hh.2])
      (fun _ ↦ ⟨fun h ↦ by simp at h, fun _ _ he ↦ he⟩)
      (fun _ ihc hc ↦ ⟨fun _ _ he ↦ by
        simp [tallyPolyNorm, ihc hc, he],
        fun _ _ he ↦ by
        simp [tallyPolySafe, ihc hc, he]⟩)
      (fun _ _ ih₁ ih₂ hc ↦ by
        simp only [PolyF.constsHSeq, Bool.and_eq_true] at hc
        refine ⟨fun hd _ he ↦ ?_, fun hd _ he ↦ ?_⟩
        · simp only [PolyF.degree_sum,
            Nat.max_eq_zero_iff] at hd
          simp [tallyPolyNorm, he, (ih₁ hc.1).1 hd.1 (.var 2) rfl, (ih₂ hc.2).1 hd.2 (.var 2) rfl]
        · simp only [PolyF.degree_sum,
            Nat.max_le] at hd
          simp [tallyPolySafe, he, (ih₁ hc.1).2 hd.1 (.var 2) rfl, (ih₂ hc.2).2 hd.2 (.var 2) rfl])
      (fun _ _ ih₁ ih₂ hc ↦ by
        simp only [PolyF.constsHSeq, Bool.and_eq_true] at hc
        refine ⟨fun hd e he ↦ ?_, fun hd e he ↦ ?_⟩
        · simp only [PolyF.degree_prod,
            Nat.add_eq_zero_iff] at hd
          simp [tallyPolyNorm, seq_ePlus, (ih₁ hc.1).1 hd.1 (.proj true e) he,
            (ih₂ hc.2).1 hd.2 (.proj false e) he]
        · simp only [PolyF.degree_prod] at hd
          unfold tallyPolySafe; split_ifs with h0
          · simp [seq_ePlus', (ih₁ hc.1).1 h0 (.proj true e) he,
              (ih₂ hc.2).2 (by omega) (.proj false e) he]
          · simp [seq_ePlus', (ih₁ hc.1).2 (by omega) (.proj true e) he,
              (ih₂ hc.2).1 (by omega) (.proj false e) he])
      P

/-- `treeSizeExpr t` has sequential folds after erasure whenever `t` is hereditarily sequential. -/
theorem seq_treeSizeExpr {t : NormTy} (hh : t.isHSeq = true) :
    (treeSizeExpr t).eraseRS1.allFoldsSequential = true :=
  seq_treeSizeExpr_mutual.1 t hh

/-! ### Generic Clocked Safe Iterator `eIterCtxS` -/

/-- Clocked safe iterator `eIterCtxS S step : ((tyNat × safe(C)) × safe(S)) → safe(S)`.
Iterates `step ((b, c), acc)` `b` times starting from `s₀`, keeping the normal clock `b` and safe
read-only context `c` available at every iteration. -/
@[expose] def eIterCtxS (S : NormTy) (step : Expr) : Expr :=
  .lam 0 (.fold polyNat S
    (.lam 1 (.case (.var 1)
      2 (.proj false (.var 0))
      3 (.app step (.pair (.proj true (.var 0)) (.var 3)))))
    (.proj true (.proj true (.var 0))))

/-- `eIterCtxS S step` is closed whenever `step` is closed. -/
theorem fv_eIterCtxS (S : NormTy) {step : Expr} (h : step.fv = ∅) :
    (eIterCtxS S step).fv = ∅ := by
  ext x; simp [eIterCtxS, h]; tauto

/-- `eIterCtxS S step` uses only sequential folds after erasure whenever `step` does. -/
theorem seq_eIterCtxS (S : NormTy) {step : Expr} (h : step.eraseRS1.allFoldsSequential = true) :
    (eIterCtxS S step).eraseRS1.allFoldsSequential = true := by
  simp [eIterCtxS, degree_polyNat, h]

/-- Typing of `eIterCtxS S step`. -/
theorem hasTypeRS1_eIterCtxS {C S : NormTy} {step : Expr}
    (hC : C.isInhabited = true) (hS : S.isInhabited = true)
    (hstep : ∀ Γ, HasTypeRS1 Γ step
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy C)) (safeTy S)) (safeTy S)))
    (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eIterCtxS S step)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy C)) (safeTy S)) (safeTy S)) := by
  have hCtx : (RTy.prod (.normMu polyNat) (safeTy C)).isInhabited = true := by
    simp [hC, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy C)) (safeTy S)).isInhabited = true := by
    simp [hCtx, hS]
  refine .lam hDom ?_
  have hSD : (polyNat.applyRTy (safeTy S)).isInhabited = true := by
    simp [polyNat_applyRTy, hS]
  let Γ₀ := Γ.extend 0 (.prod (.prod (.normMu polyNat) (safeTy C)) (safeTy S))
  change HasTypeRS1 Γ₀ _ _
  have hf : HasTypeRS1 Γ₀ (.fold polyNat (RTy.ofNorm S).toNorm
      (.lam 1 (.case (.var 1) 2 (.proj false (.var 0))
        3 (.app step (.pair (.proj true (.var 0)) (.var 3)))))
      (.proj true (.proj true (.var 0)))) (.ground (RTy.ofNorm S).toSafe) :=
    HasTypeRSExt.fold (I := primNone) (P := polyNat) (γ := RTy.ofNorm S)
      isInhabited_tyNat (.lam hSD (.case (Or.inr (by simp))
        (.var (γ := .sum .normUnit (safeTy S)) (by simp [polyNat_applyRTy]) hSD)
        (.proj (b := false) (.var (by simp [Γ₀]) hDom))
        (.app (hstep _) (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom))
          (.var (by simp) (by simp [hS]))))))
      (.proj (b := true) (.proj (b := true) (.var (by simp [Γ₀]) hDom)))
  simpa [RTy.toNorm_ofNorm] using hf

/-- Exact `EvalVal` specification of `eIterCtxS S step`: given an invariant sequence
`F : ℕ → ValTree` such that `step` advances `F t` to `F (t + 1)` for all `t < b`,
`eIterCtxS S step` on `((b, cV), F 0)` evaluates to `F b`. -/
theorem evalVal_eIterCtxS {C S : NormTy} {step e₀ : Expr} {ρ : ValEnv} {b : ℕ}
    {cV : ValTree} {F : ℕ → ValTree}
    (hcV : cV.HasType C) (hF_ty : ∀ t ≤ b, (F t).HasType S)
    (hstep : ∀ t < b, ∀ e ρ',
      EvalVal e ρ' (.pair (.prod tyNat C) S (.pair tyNat C (ValTree.ofNat b) cV) (F t)) →
      EvalVal (.app step e) ρ' (F (t + 1)))
    (he₀ : EvalVal e₀ ρ (.pair (.prod tyNat C) S (.pair tyNat C (ValTree.ofNat b) cV) (F 0))) :
    EvalVal (.app (eIterCtxS S step) e₀) ρ (F b) := by
  let ctxV : ValTree := .pair tyNat C (ValTree.ofNat b) cV
  let argV : ValTree := .pair (.prod tyNat C) S ctxV (F 0)
  let ρ₀ := ρ.extend 0 argV
  have hctxV_ty : ctxV.HasType (.prod tyNat C) := .pair (ValTree.hasType_ofNat b) hcV
  have hfold : ∀ t ≤ b,
      EvalValFold polyNat S 1
        (.case (.var 1) 2 (.proj false (.var 0))
          3 (.app step (.pair (.proj true (.var 0)) (.var 3))))
        ρ₀ (ValTree.ofNat t) (F t) := by
    intro t ht
    induction t with
    | zero =>
      refine .constr (.sum (b := true) .const) ?_
      refine .case (b := true) (EvalVal.var (x := 1) (v := .inj true
        ((PolyF.const .unit).applyNorm S) (PolyF.id.applyNorm S) .unit) (by simp)) ?_
      exact evalVal_proj_false (EvalVal.var (x := 0) (v := argV) (by simp [ρ₀]))
    | succ t iht =>
      refine .constr (.sum (b := false) (.id (iht (by omega)))) ?_
      refine .case (b := false) (EvalVal.var (x := 1) (v := .inj false
        ((PolyF.const .unit).applyNorm S) (PolyF.id.applyNorm S) (F t)) (by simp)) ?_
      let ρ₂ := (ρ₀.extend 1 (.inj false
        ((PolyF.const .unit).applyNorm S) (PolyF.id.applyNorm S) (F t))).extend 3 (F t)
      change EvalVal _ ρ₂ _
      refine hstep t (by omega) _ ρ₂ ?_
      have hv0 : EvalVal (.var 0) ρ₂ argV := EvalVal.var (by simp [ρ₂, ρ₀])
      exact evalVal_pair' hctxV_ty (hF_ty t (by omega))
        (evalVal_proj_true hv0) (EvalVal.var (x := 3) (ρ := ρ₂) (v := F t) (by simp [ρ₂]))
  refine .app he₀ ?_
  have hb_ev : EvalVal (.proj true (.proj true (.var 0))) ρ₀ (ValTree.ofNat b) :=
    evalVal_proj_true (evalVal_proj_true (EvalVal.var (x := 0) (v := argV) (by simp [ρ₀])))
  exact .fold hb_ev (hfold b (le_refl _))

/-! ### Safe Arithmetic, Boolean, and String Combinators -/

/-- Closed safe predecessor `ePredS : safeTy tyNat → safeTy tyNat`. -/
@[expose] def ePredS : Expr :=
  .lam 0 (.case (.destrS polyNat (.var 0)) 1 eZeroS 2 (.var 2))

/-- `ePredS` has sequential folds after erasure. -/
theorem seq_ePredS : ePredS.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `ePredS`. -/
theorem hasTypeRS1_ePredS (Γ : Ctx RTy) :
    HasTypeRS1 Γ ePredS (.arrow (safeTy tyNat) (safeTy tyNat)) := by
  refine .lam isInhabited_tyNat ?_
  have hd : HasTypeRS1 (Γ.extend 0 (safeTy tyNat)) (.destrS polyNat (.var 0))
      (.ground (.sum (safeTy .unit) (safeTy tyNat))) :=
    HasTypeRSExt.destrS (I := primNone) (P := polyNat)
      (.var (γ := .safeMu polyNat) (by simp [tyNat_eq_mu, safeTy_mu]) isInhabited_tyNat)
  exact .case (Or.inr (by simp)) hd (hasTypeRS1_eZeroS _) (.var (by simp) isInhabited_tyNat)

/-- Exact `EvalVal` semantics of `ePredS`. -/
theorem evalVal_ePredS {e : Expr} {ρ : ValEnv} {n : ℕ}
    (he : EvalVal e ρ (ValTree.ofNat n)) :
    EvalVal (.app ePredS e) ρ (ValTree.ofNat (n - 1)) := by
  refine .app he ?_
  cases n with
  | zero =>
    refine .case (b := true) (.destrS (EvalVal.var (x := 0) (v := ValTree.ofNat 0) (by simp))) ?_
    exact .constrS (.inj (evalVal_eUnitS _))
  | succ k =>
    refine .case (b := false)
      (.destrS (EvalVal.var (x := 0) (v := ValTree.ofNat (k + 1)) (by simp))) ?_
    exact EvalVal.var (x := 2) (v := ValTree.ofNat k) (by simp)

/-- Closed safe Boolean equality `eEqBoolS : safeTy (tyBool × tyBool) → safeTy tyBool`. -/
@[expose] def eEqBoolS : Expr :=
  .lam 0 (.case (.proj true (.var 0))
    1 (.case (.proj false (.var 0)) 2 (eBoolS true) 3 (eBoolS false))
    4 (.case (.proj false (.var 0)) 5 (eBoolS false) 6 (eBoolS true)))

/-- `eEqBoolS` has sequential folds after erasure. -/
theorem seq_eEqBoolS : eEqBoolS.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `eEqBoolS`. -/
theorem hasTypeRS1_eEqBoolS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eEqBoolS (.arrow (safeTy (.prod tyBool tyBool)) (safeTy tyBool)) := by
  refine .lam (by simp) ?_
  have hv : ∀ Γ', Γ'.lookup 0 = some (safeTy (.prod tyBool tyBool)) →
      HasTypeRS1 Γ' (.var 0) (.ground (.prod (safeTy tyBool) (safeTy tyBool))) :=
    fun _ h0 ↦ .var (by simpa [safeTy_prod] using h0) (by simp)
  exact .case (Or.inr (by simp)) (.proj (b := true) (hv _ (by simp)))
    (.case (Or.inr (by simp)) (.proj (b := false) (hv _ (by simp)))
      (hasTypeRS1_eBoolS true _) (hasTypeRS1_eBoolS false _))
    (.case (Or.inr (by simp)) (.proj (b := false) (hv _ (by simp)))
      (hasTypeRS1_eBoolS false _) (hasTypeRS1_eBoolS true _))

/-- Exact `EvalVal` semantics of `eEqBoolS`. -/
theorem evalVal_eEqBoolS {e : Expr} {ρ : ValEnv} {a b : Bool}
    (he : EvalVal e ρ (.pair tyBool tyBool (ValTree.ofBool a) (ValTree.ofBool b))) :
    EvalVal (.app eEqBoolS e) ρ (ValTree.ofBool (a == b)) := by
  refine .app he ?_
  cases a <;> cases b
  · refine .case (b := false) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool false) (ValTree.ofBool false))
        (by simp))) ?_
    refine .case (b := false) (.proj (b := false)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool false) (ValTree.ofBool false))
        (by simp))) ?_
    exact evalVal_eBoolS true _
  · refine .case (b := false) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool false) (ValTree.ofBool true))
        (by simp))) ?_
    refine .case (b := true) (.proj (b := false)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool false) (ValTree.ofBool true))
        (by simp))) ?_
    exact evalVal_eBoolS false _
  · refine .case (b := true) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool false))
        (by simp))) ?_
    refine .case (b := false) (.proj (b := false)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool false))
        (by simp))) ?_
    exact evalVal_eBoolS false _
  · refine .case (b := true) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool true))
        (by simp))) ?_
    refine .case (b := true) (.proj (b := false)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool true))
        (by simp))) ?_
    exact evalVal_eBoolS true _

/-- Closed safe Boolean conjunction `eAndBoolS : safeTy (tyBool × tyBool) → safeTy tyBool`. -/
@[expose] def eAndBoolS : Expr :=
  .lam 0 (.case (.proj true (.var 0)) 1 (.proj false (.var 0)) 2 (eBoolS false))

/-- `eAndBoolS` has sequential folds after erasure. -/
theorem seq_eAndBoolS : eAndBoolS.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `eAndBoolS`. -/
theorem hasTypeRS1_eAndBoolS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eAndBoolS (.arrow (safeTy (.prod tyBool tyBool)) (safeTy tyBool)) := by
  refine .lam (by simp) ?_
  have hv : ∀ Γ', Γ'.lookup 0 = some (safeTy (.prod tyBool tyBool)) →
      HasTypeRS1 Γ' (.var 0) (.ground (.prod (safeTy tyBool) (safeTy tyBool))) :=
    fun _ h0 ↦ .var (by simpa [safeTy_prod] using h0) (by simp)
  exact .case (Or.inr (by simp)) (.proj (b := true) (hv _ (by simp)))
    (.proj (b := false) (hv _ (by simp))) (hasTypeRS1_eBoolS false _)

/-- Exact `EvalVal` semantics of `eAndBoolS`. -/
theorem evalVal_eAndBoolS {e : Expr} {ρ : ValEnv} {a b : Bool}
    (he : EvalVal e ρ (.pair tyBool tyBool (ValTree.ofBool a) (ValTree.ofBool b))) :
    EvalVal (.app eAndBoolS e) ρ (ValTree.ofBool (a && b)) := by
  refine .app he ?_
  cases a
  · refine .case (b := false) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool false) (ValTree.ofBool b))
        (by simp))) ?_
    exact evalVal_eBoolS false _
  · refine .case (b := true) (.proj (b := true)
      (EvalVal.var (x := 0) (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool b))
        (by simp))) ?_
    exact .proj (b := false) (EvalVal.var (x := 0)
      (v := .pair tyBool tyBool (ValTree.ofBool true) (ValTree.ofBool b)) (by simp))

/-- Step function for clocked safe natural-number equality. -/
@[expose] def eEqNatStep : Expr :=
  .lam 0
    (.case (.proj true (.proj false (.var 0)))
      1 (.case (.destrS polyNat (.proj true (.proj false (.proj false (.var 0)))))
          2 (.case (.destrS polyNat (.proj false (.proj false (.proj false (.var 0)))))
              3 (.pair (eBoolS true) (.pair eZeroS eZeroS))
              4 (.pair (eBoolS false) (.pair eZeroS eZeroS)))
          5 (.case (.destrS polyNat (.proj false (.proj false (.proj false (.var 0)))))
              6 (.pair (eBoolS false) (.pair eZeroS eZeroS))
              7 (.pair (eBoolS true) (.pair (.var 5) (.var 7)))))
      8 (.proj false (.var 0)))

/-- Clocked safe natural-number equality `eEqNatS : tyNat × safe(tyNat × tyNat) → safe(tyBool)`.
Exact whenever `a ≤ b ∨ c ≤ b`. -/
@[expose] def eEqNatS : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod tyBool (.prod tyNat tyNat)) eEqNatStep)
    (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
      (.pair (eBoolS true) (.proj false (.var 0))))))

/-- `eEqNatS` has sequential folds after erasure. -/
theorem seq_eEqNatS : eEqNatS.eraseRS1.allFoldsSequential = true := rfl

private theorem hasTypeRS1_iterUnitLam {Γ : Ctx RTy} {S : NormTy} {body : Expr}
    (hS : S.isInhabited = true)
    (hbody : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited = true →
      HasTypeRS1 (Γ.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)))
        body (.ground (safeTy S))) :
    HasTypeRS1 Γ (.lam 0 body)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
  have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited = true :=
    by simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  exact .lam hDom (hbody hDom)

/-- Typing of `eEqNatS`. -/
theorem hasTypeRS1_eEqNatS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eEqNatS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat tyNat))) (safeTy tyBool)) := by
  let S := NormTy.prod tyBool (.prod tyNat tyNat)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eEqNatStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) :=
    fun Γ' ↦ hasTypeRS1_iterUnitLam hS fun hDom ↦ by
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyBool) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    refine .case (Or.inr (by simp)) (.proj (b := true) (hs _ (by simp))) ?_ (hs _ (by simp))
    let Γ₁ := (Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))).extend 1
      (safeTy .unit)
    change HasTypeRS1 Γ₁ _ _
    have hdx : HasTypeRS1 Γ₁ (.destrS polyNat (.proj true (.proj false (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (safeTy tyNat))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyNat)
        (.proj (b := true) (.proj (b := false) (hs Γ₁ (by simp [Γ₁]))))
    have hdy : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.destrS polyNat (.proj false (.proj false (.proj false (.var 0)))))
          (.ground (.sum (safeTy .unit) (safeTy tyNat))) := fun _ h0 ↦
      HasTypeRSExt.destrS (I := primNone) (P := polyNat)
        (.proj (b := false) (.proj (b := false) (hs _ h0)))
    refine .case (Or.inr (by simp)) hdx ?_ ?_
    · exact .case (Or.inr (by simp)) (hdy _ (by simp [Γ₁]))
        (.pair (hasTypeRS1_eBoolS true _) (.pair (hasTypeRS1_eZeroS _) (hasTypeRS1_eZeroS _)))
        (.pair (hasTypeRS1_eBoolS false _) (.pair (hasTypeRS1_eZeroS _) (hasTypeRS1_eZeroS _)))
    · exact .case (Or.inr (by simp)) (hdy _ (by simp [Γ₁]))
        (.pair (hasTypeRS1_eBoolS false _) (.pair (hasTypeRS1_eZeroS _) (hasTypeRS1_eZeroS _)))
        (.pair (hasTypeRS1_eBoolS true _)
          (.pair (.var (by simp) isInhabited_tyNat) (.var (by simp) isInhabited_tyNat)))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyNat tyNat))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyNat tyNat)))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S eEqNatStep)
        (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
          (.pair (eBoolS true) (.proj false (.var 0))))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS hstep Γ₀)
      (.pair (.pair (hasTypeRS1_eSucc (.proj (b := true) (.var (by simp [Γ₀]) hDom)))
        (hasTypeRS1_eUnitS Γ₀))
        (.pair (hasTypeRS1_eBoolS true Γ₀)
          (.proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom))))
  exact .proj (b := true) (γ₁ := safeTy tyBool) (γ₂ := safeTy (.prod tyNat tyNat)) hit

private def eqNatStepFun : (Bool × ℕ × ℕ) → (Bool × ℕ × ℕ)
  | (false, x, y) => (false, x, y)
  | (true, 0, 0) => (true, 0, 0)
  | (true, 0, _ + 1) => (false, 0, 0)
  | (true, _ + 1, 0) => (false, 0, 0)
  | (true, x + 1, y + 1) => (true, x, y)

private theorem eqNatStepFun_iter : ∀ (k a c : ℕ), (a < k ∨ c < k) →
    (eqNatStepFun^[k] (true, a, c)).1 = decide (a = c)
  | 0, _, _, h => by omega
  | k + 1, 0, 0, _ => by
    simp only [Function.iterate_succ_apply, eqNatStepFun, decide_true]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqNatStepFun] using ih
  | k + 1, 0, c + 1, _ => by
    simp only [Function.iterate_succ_apply, eqNatStepFun, Nat.zero_ne_add_one, decide_false]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqNatStepFun] using ih
  | k + 1, a + 1, 0, _ => by
    simp only [Function.iterate_succ_apply, eqNatStepFun, Nat.add_one_ne_zero, decide_false]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqNatStepFun] using ih
  | k + 1, a + 1, c + 1, h => by
    simp only [Function.iterate_succ_apply, eqNatStepFun, Nat.add_right_cancel_iff]
    exact eqNatStepFun_iter k a c (by omega)

/-- Exact `EvalVal` semantics of `eEqNatS`: agrees with `decide (a = c)` whenever
`a ≤ b ∨ c ≤ b`. -/
theorem evalVal_eEqNatS {e : Expr} {ρ : ValEnv} {b a c : ℕ} (hbd : a ≤ b ∨ c ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat tyNat) (ValTree.ofNat b)
      (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat c)))) :
    EvalVal (.app eEqNatS e) ρ (ValTree.ofBool (decide (a = c))) := by
  let S := NormTy.prod tyBool (.prod tyNat tyNat)
  let encS : (Bool × ℕ × ℕ) → ValTree := fun s ↦
    .pair tyBool (.prod tyNat tyNat) (ValTree.ofBool s.1)
      (.pair tyNat tyNat (ValTree.ofNat s.2.1) (ValTree.ofNat s.2.2))
  let F : ℕ → ValTree := fun t ↦ encS (eqNatStepFun^[t] (true, a, c))
  have hF_ty : ∀ t ≤ b + 1, (F t).HasType S := fun t _ ↦
    .pair (hasType_ofBool _) (.pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyNat tyNat) (ValTree.ofNat b)
    (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat c))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eEqNatStep)
        (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
          (.pair (eBoolS true) (.proj false (.var 0))))) ρ0 (F (b + 1)) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b + 1) (cV := .unit) (F := F)
      .unit hF_ty ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : eqNatStepFun^[t] (true, a, c) with ⟨fl, x, y⟩
      have hFt : F t = encS (fl, x, y) := by simp [F, hs]
      have hFt1 : F (t + 1) = encS (eqNatStepFun (fl, x, y)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *
      rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S
        (.pair tyNat .unit (ValTree.ofNat (b + 1)) .unit) (encS (fl, x, y))
      cases fl with
      | false =>
        refine .case (b := false)
          (.proj (b := true) (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | true =>
        refine .case (b := true)
          (.proj (b := true) (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          ?_
        cases x with
        | zero =>
          refine .case (b := true) (.destrS (.proj (b := true) (.proj (b := false)
            (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
          cases y with
          | zero =>
            refine .case (b := true) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS true _)
              (EvalVal.pair (.constrS (.inj (evalVal_eUnitS _)))
                (.constrS (.inj (evalVal_eUnitS _))))
          | succ y' =>
            refine .case (b := false) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS false _)
              (EvalVal.pair (.constrS (.inj (evalVal_eUnitS _)))
                (.constrS (.inj (evalVal_eUnitS _))))
        | succ x' =>
          refine .case (b := false) (.destrS (.proj (b := true) (.proj (b := false)
            (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
          cases y with
          | zero =>
            refine .case (b := true) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS false _)
              (EvalVal.pair (.constrS (.inj (evalVal_eUnitS _)))
                (.constrS (.inj (evalVal_eUnitS _))))
          | succ y' =>
            refine .case (b := false) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            let ρs := (((ρ'.extend 0 v0).extend 1 .unit).extend 5 (ValTree.ofNat x')).extend 7
              (ValTree.ofNat y')
            change EvalVal _ ρs _
            have hp1 := EvalVal.pair
              (EvalVal.var (x := 5) (ρ := ρs) (v := ValTree.ofNat x') (by simp [ρs]))
              (EvalVal.var (x := 7) (ρ := ρs) (v := ValTree.ofNat y') (by simp [ρs]))
            rw [ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat x'),
              ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat y')] at hp1
            exact EvalVal.pair (evalVal_eBoolS true ρs) hp1
    · have hc1 : EvalVal (.pair (eSucc (.proj true (.var 0))) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat (b + 1)) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat (b + 1)) .unit
          (evalVal_eSucc (evalVal_proj_true
            (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))))
          (evalVal_eUnitS ρ0)
      have hs0 : EvalVal (.pair (eBoolS true) (.proj false (.var 0))) ρ0 (F 0) :=
        evalVal_pair' (hasType_ofBool true)
          (.pair (ValTree.hasType_ofNat a) (ValTree.hasType_ofNat c))
          (evalVal_eBoolS true ρ0)
          (evalVal_proj_false (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0])))
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat (b + 1)) .unit) (hF_ty 0 (by omega))
        hc1 hs0
  have hp := evalVal_proj_true hiter
  rwa [eqNatStepFun_iter (b + 1) a c (by omega)] at hp

/-- Step function for clocked safe natural-number addition `a + c`. -/
@[expose] def eAddNatStep : Expr :=
  .lam 0 (.case (.destrS polyNat (.proj false (.proj false (.var 0))))
    1 (.proj false (.var 0))
    2 (.pair (eSuccS (.proj true (.proj false (.var 0)))) (.var 2)))

/-- Clocked safe natural-number addition `eAddNatS : tyNat × safe(tyNat × tyNat) → safe(tyNat)`.
Exact whenever `c ≤ b`. -/
@[expose] def eAddNatS : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod tyNat tyNat) eAddNatStep)
    (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0)))))

/-- `eAddNatS` has sequential folds after erasure. -/
theorem seq_eAddNatS : eAddNatS.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `eAddNatS`. -/
theorem hasTypeRS1_eAddNatS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eAddNatS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat tyNat))) (safeTy tyNat)) := by
  let S := NormTy.prod tyNat tyNat
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eAddNatStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) :=
    fun Γ' ↦ hasTypeRS1_iterUnitLam hS fun hDom ↦ by
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0)) (.ground (.prod (safeTy tyNat) (safeTy tyNat))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    let Γ₁ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₁ _ _
    have hdy : HasTypeRS1 Γ₁ (.destrS polyNat (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (safeTy tyNat))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyNat)
        (.proj (b := false) (hs Γ₁ (by simp [Γ₁])))
    exact .case (Or.inr (by simp)) hdy (hs _ (by simp [Γ₁]))
      (.pair (hasTypeRS1_eSuccS (.proj (b := true) (hs _ (by simp [Γ₁]))))
        (.var (by simp) isInhabited_tyNat))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy S)).isInhabited = true := by
    simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy S))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S eAddNatStep)
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0)))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
        (.proj (b := false) (.var (by simp [Γ₀, S, safeTy_prod]) hDom)))
  exact .proj (b := true) (γ₁ := safeTy tyNat) (γ₂ := safeTy tyNat) hit

private def addNatStepFun : (ℕ × ℕ) → (ℕ × ℕ)
  | (x, 0) => (x, 0)
  | (x, y + 1) => (x + 1, y)

private theorem addNatStepFun_iter : ∀ (k a c : ℕ), c ≤ k →
    (addNatStepFun^[k] (a, c)).1 = a + c
  | 0, a, c, h => by obtain rfl : c = 0 := (by omega); simp
  | k + 1, a, 0, _ => by
    simp only [Function.iterate_succ_apply, addNatStepFun, Nat.add_zero]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, addNatStepFun] using ih
  | k + 1, a, c + 1, h => by
    simp only [Function.iterate_succ_apply, addNatStepFun]
    rw [addNatStepFun_iter k (a + 1) c (by omega)]; omega

/-- Exact `EvalVal` semantics of `eAddNatS`: computes `a + c` whenever `c ≤ b`. -/
theorem evalVal_eAddNatS {e : Expr} {ρ : ValEnv} {b a c : ℕ} (hbd : c ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat tyNat) (ValTree.ofNat b)
      (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat c)))) :
    EvalVal (.app eAddNatS e) ρ (ValTree.ofNat (a + c)) := by
  let S := NormTy.prod tyNat tyNat
  let F : ℕ → ValTree := fun t ↦
    .pair tyNat tyNat (ValTree.ofNat (addNatStepFun^[t] (a, c)).1)
      (ValTree.ofNat (addNatStepFun^[t] (a, c)).2)
  refine .app he ?_
  let arg0 := ValTree.pair tyNat S (ValTree.ofNat b)
    (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat c))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eAddNatStep)
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun _ _ ↦ .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _)) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : addNatStepFun^[t] (a, c) with ⟨x, y⟩
      have hFt : F t = .pair tyNat tyNat (ValTree.ofNat x) (ValTree.ofNat y) := by simp [F, hs]
      have hFt1 : F (t + 1) = .pair tyNat tyNat (ValTree.ofNat (addNatStepFun (x, y)).1)
          (ValTree.ofNat (addNatStepFun (x, y)).2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S (.pair tyNat .unit (ValTree.ofNat b) .unit)
        (.pair tyNat tyNat (ValTree.ofNat x) (ValTree.ofNat y))
      cases y with
      | zero =>
        refine .case (b := true) (.destrS (evalVal_proj_false (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | succ y' =>
        refine .case (b := false) (.destrS (evalVal_proj_false (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        let ρs := (ρ'.extend 0 v0).extend 2 (ValTree.ofNat y')
        change EvalVal _ ρs _
        exact evalVal_pair' (ValTree.hasType_ofNat (x + 1)) (ValTree.hasType_ofNat y')
          (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_false
            (EvalVal.var (x := 0) (ρ := ρs) (v := v0) (by simp [ρs, v0])))))
          (EvalVal.var (x := 2) (ρ := ρs) (v := ValTree.ofNat y') (by simp [ρs]))
    · have hc1 : EvalVal (.pair (.proj true (.var 0)) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat b) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat b) .unit
          (evalVal_proj_true (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0])))
          (evalVal_eUnitS ρ0)
      have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (ValTree.hasType_ofNat a) (ValTree.hasType_ofNat c)) hc1 (evalVal_proj_false hv0)
  have hp := evalVal_proj_true hiter
  rwa [addNatStepFun_iter b a c hbd] at hp

/-- Closed safe string literal `eStringLitS bs : safeTy tyString`. -/
@[expose] def eStringLitS : List Bool → Expr
  | [] => eNilS tyBool
  | b :: rest => eConsS tyBool (eBoolS b) (eStringLitS rest)

/-- `eStringLitS bs` has sequential folds after erasure. -/
theorem seq_eStringLitS : ∀ bs : List Bool, (eStringLitS bs).eraseRS1.allFoldsSequential = true
  | [] => rfl
  | _ :: rest => seq_eConsS tyBool rfl (seq_eStringLitS rest)

/-- Typing of `eStringLitS bs`. -/
theorem hasTypeRS1_eStringLitS (Γ : Ctx RTy) :
    ∀ bs : List Bool, HasTypeRS1 Γ (eStringLitS bs) (.ground (safeTy tyString))
  | [] => hasTypeRS1_eNilS isInhabited_tyBool Γ
  | b :: rest => hasTypeRS1_eConsS isInhabited_tyBool (hasTypeRS1_eBoolS b Γ)
      (hasTypeRS1_eStringLitS Γ rest)

/-- Exact `EvalVal` semantics of `eStringLitS bs`. -/
theorem evalVal_eStringLitS (ρ : ValEnv) :
    ∀ bs : List Bool, EvalVal (eStringLitS bs) ρ (ValTree.ofBits bs)
  | [] => evalVal_eNilS tyBool ρ
  | b :: rest =>
    evalVal_eConsS (hasType_ofBool b)
      (fun u hu ↦ by
        obtain ⟨b', _, rfl⟩ := List.mem_map.mp hu
        exact hasType_ofBool b')
      (evalVal_eBoolS b ρ) (evalVal_eStringLitS ρ rest)

/-- Step function for clocked safe string equality. -/
@[expose] def eEqStringStep : Expr :=
  .lam 0
    (.case (.proj true (.proj false (.var 0)))
      1 (.case (.destrS (polyList tyBool) (.proj true (.proj false (.proj false (.var 0)))))
          2 (.case (.destrS (polyList tyBool) (.proj false (.proj false (.proj false (.var 0)))))
              3 (.pair (eBoolS true) (.pair (eNilS tyBool) (eNilS tyBool)))
              4 (.pair (eBoolS false) (.pair (eNilS tyBool) (eNilS tyBool))))
          5 (.case (.destrS (polyList tyBool) (.proj false (.proj false (.proj false (.var 0)))))
              6 (.pair (eBoolS false) (.pair (eNilS tyBool) (eNilS tyBool)))
              7 (.pair (.app eEqBoolS (.pair (.proj true (.var 5)) (.proj true (.var 7))))
                  (.pair (.proj false (.var 5)) (.proj false (.var 7))))))
      8 (.proj false (.var 0)))

/-- Clocked safe string equality
`eEqStringS : tyNat × safe(tyString × tyString) → safe(tyBool)`.
Exact whenever `s₁.length ≤ b ∨ s₂.length ≤ b`. -/
@[expose] def eEqStringS : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod tyBool (.prod tyString tyString)) eEqStringStep)
    (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
      (.pair (eBoolS true) (.proj false (.var 0))))))

/-- `eEqStringS` has sequential folds after erasure. -/
theorem seq_eEqStringS : eEqStringS.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `eEqStringS`. -/
theorem hasTypeRS1_eEqStringS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eEqStringS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyString tyString))) (safeTy tyBool)) := by
  let S := NormTy.prod tyBool (.prod tyString tyString)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eEqStringStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) :=
    fun Γ' ↦ hasTypeRS1_iterUnitLam hS fun hDom ↦ by
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyBool) (.prod (safeTy tyString) (safeTy tyString)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    refine .case (Or.inr (by simp)) (.proj (b := true) (hs _ (by simp))) ?_ (hs _ (by simp))
    let Γ₁ := (Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))).extend 1
      (safeTy .unit)
    change HasTypeRS1 Γ₁ _ _
    have hdx : HasTypeRS1 Γ₁ (.destrS (polyList tyBool)
          (.proj true (.proj false (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyBool) (safeTy tyString)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyBool)
        (.proj (b := true) (.proj (b := false) (hs Γ₁ (by simp [Γ₁]))))
    have hdy : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.destrS (polyList tyBool)
          (.proj false (.proj false (.proj false (.var 0)))))
          (.ground (.sum (safeTy .unit) (.prod (safeTy tyBool) (safeTy tyString)))) :=
      fun _ h0 ↦ HasTypeRSExt.destrS (I := primNone) (P := polyList tyBool)
        (.proj (b := false) (.proj (b := false) (hs _ h0)))
    refine .case (Or.inr (by simp)) hdx ?_ ?_
    · exact .case (Or.inr (by simp)) (hdy _ (by simp [Γ₁]))
        (.pair (hasTypeRS1_eBoolS true _)
          (.pair (hasTypeRS1_eNilS isInhabited_tyBool _) (hasTypeRS1_eNilS isInhabited_tyBool _)))
        (.pair (hasTypeRS1_eBoolS false _)
          (.pair (hasTypeRS1_eNilS isInhabited_tyBool _) (hasTypeRS1_eNilS isInhabited_tyBool _)))
    · refine .case (Or.inr (by simp)) (hdy _ (by simp [Γ₁]))
        (.pair (hasTypeRS1_eBoolS false _)
          (.pair (hasTypeRS1_eNilS isInhabited_tyBool _) (hasTypeRS1_eNilS isInhabited_tyBool _)))
        ?_
      let Γ₂ := (Γ₁.extend 5 (.prod (safeTy tyBool) (safeTy tyString))).extend 7
        (.prod (safeTy tyBool) (safeTy tyString))
      change HasTypeRS1 Γ₂ _ _
      have hv5 : HasTypeRS1 Γ₂ (.var 5) (.ground (.prod (safeTy tyBool) (safeTy tyString))) :=
        .var (by simp [Γ₂]) (by simp)
      have hv7 : HasTypeRS1 Γ₂ (.var 7) (.ground (.prod (safeTy tyBool) (safeTy tyString))) :=
        .var (by simp [Γ₂]) (by simp)
      exact .pair (.app (hasTypeRS1_eEqBoolS Γ₂)
        (.pair (.proj (b := true) hv5) (.proj (b := true) hv7)))
        (.pair (.proj (b := false) hv5) (.proj (b := false) hv7))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyString tyString))).isInhabited =
      true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyString tyString)))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S eEqStringStep)
        (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
          (.pair (eBoolS true) (.proj false (.var 0))))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS hstep Γ₀)
      (.pair (.pair (hasTypeRS1_eSucc (.proj (b := true) (.var (by simp [Γ₀]) hDom)))
        (hasTypeRS1_eUnitS Γ₀))
        (.pair (hasTypeRS1_eBoolS true Γ₀)
          (.proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom))))
  exact .proj (b := true) (γ₁ := safeTy tyBool) (γ₂ := safeTy (.prod tyString tyString)) hit

private def eqStrStepFun : (Bool × List Bool × List Bool) → (Bool × List Bool × List Bool)
  | (false, xs, ys) => (false, xs, ys)
  | (true, [], []) => (true, [], [])
  | (true, [], _ :: _) => (false, [], [])
  | (true, _ :: _, []) => (false, [], [])
  | (true, x :: xs, y :: ys) => (x == y, xs, ys)

private theorem eqStrStepFun_iter : ∀ (k : ℕ) (xs ys : List Bool),
    (xs.length < k ∨ ys.length < k) → (eqStrStepFun^[k] (true, xs, ys)).1 = decide (xs = ys)
  | 0, _, _, h => by omega
  | k + 1, [], [], _ => by
    simp only [Function.iterate_succ_apply, eqStrStepFun, decide_true]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqStrStepFun] using ih
  | k + 1, [], _ :: _, _ => by
    simp only [Function.iterate_succ_apply, eqStrStepFun, reduceCtorEq, decide_false]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqStrStepFun] using ih
  | k + 1, _ :: _, [], _ => by
    simp only [Function.iterate_succ_apply, eqStrStepFun, reduceCtorEq, decide_false]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, eqStrStepFun] using ih
  | k + 1, x :: xs, y :: ys, h => by
    simp only [Function.iterate_succ_apply, eqStrStepFun]
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, List.cons.injEq, true_and]
      exact eqStrStepFun_iter k xs ys (by simp at h; omega)
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      rw [hbeq, decide_eq_false (by simp [hxy])]
      clear h hbeq hxy
      induction k with
      | zero => rfl
      | succ k ih => simpa [Function.iterate_succ_apply, eqStrStepFun] using ih

/-- Exact `EvalVal` semantics of `eEqStringS`. -/
theorem evalVal_eEqStringS {e : Expr} {ρ : ValEnv} {b : ℕ} {xs ys : List Bool}
    (hbd : xs.length ≤ b ∨ ys.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyString tyString) (ValTree.ofNat b)
      (.pair tyString tyString (ValTree.ofBits xs) (ValTree.ofBits ys)))) :
    EvalVal (.app eEqStringS e) ρ (ValTree.ofBool (decide (xs = ys))) := by
  let S := NormTy.prod tyBool (.prod tyString tyString)
  let encS : (Bool × List Bool × List Bool) → ValTree := fun s ↦
    .pair tyBool (.prod tyString tyString) (ValTree.ofBool s.1)
      (.pair tyString tyString (ValTree.ofBits s.2.1) (ValTree.ofBits s.2.2))
  let F : ℕ → ValTree := fun t ↦ encS (eqStrStepFun^[t] (true, xs, ys))
  have hF_ty : ∀ t ≤ b + 1, (F t).HasType S := fun t _ ↦
    .pair (hasType_ofBool _) (.pair (hasType_ofBits _) (hasType_ofBits _))
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyString tyString) (ValTree.ofNat b)
    (.pair tyString tyString (ValTree.ofBits xs) (ValTree.ofBits ys))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eEqStringStep)
        (.pair (.pair (eSucc (.proj true (.var 0))) eUnitS)
          (.pair (eBoolS true) (.proj false (.var 0))))) ρ0 (F (b + 1)) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b + 1) (cV := .unit) (F := F)
      .unit hF_ty ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : eqStrStepFun^[t] (true, xs, ys) with ⟨fl, as, cs⟩
      have hFt : F t = encS (fl, as, cs) := by simp [F, hs]
      have hFt1 : F (t + 1) = encS (eqStrStepFun (fl, as, cs)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S
        (.pair tyNat .unit (ValTree.ofNat (b + 1)) .unit) (encS (fl, as, cs))
      cases fl with
      | false =>
        refine .case (b := false)
          (.proj (b := true) (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | true =>
        refine .case (b := true)
          (.proj (b := true) (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          ?_
        cases as with
        | nil =>
          refine .case (b := true) (.destrS (.proj (b := true) (.proj (b := false)
            (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
          cases cs with
          | nil =>
            refine .case (b := true) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS true _)
              (EvalVal.pair (evalVal_eNilS tyBool _) (evalVal_eNilS tyBool _))
          | cons c cs' =>
            refine .case (b := false) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS false _)
              (EvalVal.pair (evalVal_eNilS tyBool _) (evalVal_eNilS tyBool _))
        | cons a as' =>
          refine .case (b := false) (.destrS (.proj (b := true) (.proj (b := false)
            (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
          cases cs with
          | nil =>
            refine .case (b := true) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            exact EvalVal.pair (evalVal_eBoolS false _)
              (EvalVal.pair (evalVal_eNilS tyBool _) (evalVal_eNilS tyBool _))
          | cons c cs' =>
            refine .case (b := false) (.destrS (.proj (b := false) (.proj (b := false)
              (.proj (b := false) (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
            let pa := ValTree.pair tyBool tyString (ValTree.ofBool a) (ValTree.ofBits as')
            let pc := ValTree.pair tyBool tyString (ValTree.ofBool c) (ValTree.ofBits cs')
            let ρs := (((ρ'.extend 0 v0).extend 1 .unit).extend 5 pa).extend 7 pc
            change EvalVal _ ρs _
            have heq_b : EvalVal (.app eEqBoolS (.pair (.proj true (.var 5)) (.proj true (.var 7))))
                ρs (ValTree.ofBool (a == c)) :=
              evalVal_eEqBoolS (evalVal_pair' (hasType_ofBool a) (hasType_ofBool c)
                (evalVal_proj_true
                  (EvalVal.var (x := 5) (ρ := ρs) (v := pa) (by simp [ρs, pa])))
                (evalVal_proj_true
                  (EvalVal.var (x := 7) (ρ := ρs) (v := pc) (by simp [ρs, pc]))))
            have hp_tl := evalVal_pair' (hasType_ofBits as') (hasType_ofBits cs')
              (evalVal_proj_false (EvalVal.var (x := 5) (ρ := ρs) (v := pa) (by simp [ρs, pa])))
              (evalVal_proj_false (EvalVal.var (x := 7) (ρ := ρs) (v := pc) (by simp [ρs, pc])))
            exact evalVal_pair' (hasType_ofBool (a == c))
              (.pair (hasType_ofBits as') (hasType_ofBits cs')) heq_b hp_tl
    · have hc1 : EvalVal (.pair (eSucc (.proj true (.var 0))) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat (b + 1)) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat (b + 1)) .unit
          (evalVal_eSucc (evalVal_proj_true
            (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))))
          (evalVal_eUnitS ρ0)
      have hs0 : EvalVal (.pair (eBoolS true) (.proj false (.var 0))) ρ0 (F 0) :=
        evalVal_pair' (hasType_ofBool true) (.pair (hasType_ofBits xs) (hasType_ofBits ys))
          (evalVal_eBoolS true ρ0)
          (evalVal_proj_false (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0])))
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat (b + 1)) .unit) (hF_ty 0 (by omega))
        hc1 hs0
  have hp := evalVal_proj_true hiter
  rwa [eqStrStepFun_iter (b + 1) xs ys (by omega)] at hp

/-- Sequentiality of `(eIterCtxS S step).eraseRS1`. -/
@[simp] theorem seq_eIterCtxS_eq (S : NormTy) (step : Expr) :
    (eIterCtxS S step).eraseRS1.allFoldsSequential = step.eraseRS1.allFoldsSequential := by
  simp [eIterCtxS, degree_polyNat]

end Papers.arxiv_2205_10348
