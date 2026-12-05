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

public import Papers.arxiv_2205_10348.VtgRep

/-!
# Deserialization (`deserialize_γ`, Lemma `l:deser`)

This module formalizes **Lemma `l:deser`** (`ms.tex:2437-2452`): for every inhabited ground type
`γ`, we construct a closed sequential `RS₁⁻` deserializer `deserializeRS1 γ : tyVtg → γ` and its
erasure `deserializeExpr γ`, and prove that `deserializeExpr γ` is a closed TD-poly-cost `S₁⁻`
function decoding any `tyVtg` representation `L` of a type-`γ` value `v` back to a value
bisimilar to `v`.

## Main definitions
- `eMatchSumInj`, `eMatchMuConstr`, `eDecodeVertexBody`, `eDeserStep`.
- `deserializeRS1`, `deserializeExpr`.

## Main results
- `seq_deserializeRS1`, `hasTypeRS1_deserializeRS1`, `evalVal_deserializeRS1`.
- `lemma_deser` (Lemma `l:deser`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Lemma `l:deser`: Sequential `RS₁⁻` and TD-Poly-Cost `S₁⁻` Deserialization -/

/-- String-dispatching sum-injection decoder walking candidate types `ts`. -/
@[expose] def eMatchSumInj (tys : List NormTy) (b : Bool) (bE sE cValE : Expr) :
    List NormTy → Expr
  | [] => eDefaultS (tySumList tys)
  | (.sum t₁ t₂) :: rest =>
    .case (.app eEqStringS (.pair bE (.pair sE (eStringLitS (NormTy.sum t₁ t₂).encodeBits))))
      40 (.app (eGrdInj tys b t₁ t₂) cValE)
      41 (eMatchSumInj tys b bE sE cValE rest)
  | _ :: rest => eMatchSumInj tys b bE sE cValE rest

/-- String-dispatching `μ`-constructor decoder walking candidate types `ts`. -/
@[expose] def eMatchMuConstr (tys : List NormTy) (bE sE cValE : Expr) : List NormTy → Expr
  | [] => eDefaultS (tySumList tys)
  | (.mu P) :: rest =>
    .case (.app eEqStringS (.pair bE (.pair sE (eStringLitS (NormTy.mu P).encodeBits))))
      42 (.app (eGrdConstr tys P) cValE)
      43 (eMatchMuConstr tys bE sE cValE rest)
  | _ :: rest => eMatchMuConstr tys bE sE cValE rest

/-- Decode one `tyVertex` (`vExpr`) into `tySumList tys` by looking up child values in `table`. -/
@[expose] def eDecodeVertexBody (tys : List NormTy) (vExpr : Expr) : Expr :=
  let U := tySumList tys
  let bE := Expr.proj true (.proj true (.var 0))
  let tabE := Expr.proj false (.proj false (.proj false (.var 0)))
  let lu := fun cE ↦ Expr.proj false (.app (eLookupNatS U) (.pair bE (.pair cE tabE)))
  let unitE := if _ : NormTy.unit ∈ tys then eInjSumListS tys (idxOfTy tys .unit) eUnitS
    else eDefaultS U
  .case (.destrS (.const tyVertexBody) vExpr)
    10 unitE
    11 (.case (.var 11)
      12 (eMatchSumInj tys true bE (.proj true (.var 12)) (lu (.proj false (.var 12))) tys)
      13 (.case (.var 13)
        14 (eMatchSumInj tys false bE (.proj true (.var 14)) (lu (.proj false (.var 14))) tys)
        15 (.case (.var 15)
          16 (.app (eGrdPair tys) (.pair (lu (.proj true (.proj false (.var 16))))
            (lu (.proj false (.proj false (.var 16))))))
          17 (eMatchMuConstr tys bE (.proj true (.var 17)) (lu (.proj false (.var 17))) tys))))

/-- Step function for 1-pass bottom-up deserialization.
State `S = (tyNat × tyVtg) × (U × tyList (tyNat × U))` = `((idx, rem), (lastVal, table))`. -/
@[expose] def eDeserStep (tys : List NormTy) : Expr :=
  let U := tySumList tys
  let stE := Expr.proj false (.var 0)
  let idxE := Expr.proj true (.proj true stE)
  let remE := Expr.proj false (.proj true stE)
  let tabE := Expr.proj false (.proj false stE)
  .lam 0 (.case (.destrS (polyList tyVertex) remE)
    1 stE
    2 (.app (.lam 30
        (.pair (.pair (eSuccS idxE) (.proj false (.var 2)))
          (.pair (.var 30) (eConsS (.prod tyNat U) (.pair idxE (.var 30)) tabE))))
      (eDecodeVertexBody tys (.proj true (.var 2)))))

/-- Closed sequential `RS₁⁻` deserializer `deserializeRS1 γ : tyVtg → γ` (Lemma `l:deser`). -/
noncomputable def deserializeRS1 (γ : NormTy) : Expr :=
  let tys := (tyFinset γ).toList
  let U := tySumList tys
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod U (tyList (.prod tyNat U)))
  let hγ : γ ∈ tys := Finset.mem_toList.mpr (mem_tyFinset_self γ)
  let bE := Expr.app (treeSizeExpr tyVtg) (.var 0)
  .lam 0 (.toNorm (.app (eExtractSumListS tys (idxOfTy tys γ) (idxOfTy_spec hγ).1)
    (.proj true (.proj false (.app (eIterCtxS S (eDeserStep tys))
      (.pair (.pair bE eUnitS)
        (.pair (.pair eZeroS (.app (eRevS tyVertex) (.pair bE (.toSafe (.var 0)))))
          (.pair (eDefaultS U) (eNilS (.prod tyNat U))))))))))

/-- Closed TD-poly-cost `S₁⁻` deserializer `deserializeExpr γ : tyVtg → γ` (Lemma `l:deser`). -/
noncomputable def deserializeExpr (γ : NormTy) : Expr :=
  (deserializeRS1 γ).eraseRS1

private theorem seq_eMatchSumInj (tys : List NormTy) (b : Bool) (bE sE cValE : Expr)
    (hb : bE.eraseRS1.allFoldsSequential = true)
    (hs : sE.eraseRS1.allFoldsSequential = true)
    (hc : cValE.eraseRS1.allFoldsSequential = true) :
    ∀ ts : List NormTy, (eMatchSumInj tys b bE sE cValE ts).eraseRS1.allFoldsSequential = true
  | [] => by simp [eMatchSumInj, seq_eDefaultS]
  | (.sum t₁ t₂) :: rest => by
    simp [eMatchSumInj, Expr.eraseRS1, Expr.allFoldsSequential, seq_eEqStringS,
      seq_eStringLitS, seq_eGrdInj, hb, hs, hc, seq_eMatchSumInj tys b bE sE cValE hb hs hc rest]
  | .unit :: rest | .mu _ :: rest | .prod _ _ :: rest =>
    seq_eMatchSumInj tys b bE sE cValE hb hs hc rest

private theorem seq_eMatchMuConstr (tys : List NormTy) (bE sE cValE : Expr)
    (hb : bE.eraseRS1.allFoldsSequential = true)
    (hs : sE.eraseRS1.allFoldsSequential = true)
    (hc : cValE.eraseRS1.allFoldsSequential = true) :
    ∀ ts : List NormTy, (eMatchMuConstr tys bE sE cValE ts).eraseRS1.allFoldsSequential = true
  | [] => by simp [eMatchMuConstr, seq_eDefaultS]
  | (.mu P) :: rest => by
    simp [eMatchMuConstr, Expr.eraseRS1, Expr.allFoldsSequential, seq_eEqStringS,
      seq_eStringLitS, seq_eGrdConstr, hb, hs, hc, seq_eMatchMuConstr tys bE sE cValE hb hs hc rest]
  | .unit :: rest | .sum _ _ :: rest | .prod _ _ :: rest =>
    seq_eMatchMuConstr tys bE sE cValE hb hs hc rest

/-- `deserializeRS1 γ` has sequential folds after erasure. -/
theorem seq_deserializeRS1 (γ : NormTy) :
    (deserializeRS1 γ).eraseRS1.allFoldsSequential = true := by
  have hunit : ∀ tys : List NormTy,
      (if _ : NormTy.unit ∈ tys then eInjSumListS tys (idxOfTy tys .unit) eUnitS
        else eDefaultS (tySumList tys)).eraseRS1.allFoldsSequential = true := by
    intro tys; split_ifs
    · exact seq_eInjSumListS tys _ (by simp)
    · exact seq_eDefaultS _
  have hdec : ∀ tys : List NormTy,
      (eDecodeVertexBody tys (.proj true (.var 2))).eraseRS1.allFoldsSequential = true := by
    intro tys
    simp only [eDecodeVertexBody, Expr.eraseRS1_var, Expr.eraseRS1_app,
      Expr.eraseRS1_pair, Expr.eraseRS1_proj,
      Expr.eraseRS1_case,
      Expr.eraseRS1_destrS,
      Expr.allFoldsSequential_var,
      Expr.allFoldsSequential_app, Expr.allFoldsSequential_pair,
      Expr.allFoldsSequential_proj, Expr.allFoldsSequential_case,
      Expr.allFoldsSequential_destr,
      Bool.and_eq_true, true_and,
      and_true]
    refine ⟨hunit tys, ?_, ?_, ?_, ?_⟩
    · exact seq_eMatchSumInj tys true _ _ _ (by simp)
        (by simp)
        (by simp [seq_eLookupNatS]) tys
    · exact seq_eMatchSumInj tys false _ _ _ (by simp)
        (by simp)
        (by simp [seq_eLookupNatS]) tys
    · simp [seq_eGrdPair, seq_eLookupNatS]
    · exact seq_eMatchMuConstr tys _ _ _ (by simp)
        (by simp)
        (by simp [seq_eLookupNatS]) tys
  simp [deserializeRS1, eDeserStep, seq_eExtractSumListS, seq_eDefaultS, seq_eRevS,
    seq_treeSizeExpr isHSeq_tyVtg, hdec]

private theorem hasTypeRS1_eMatchSumInj {tys : List NormTy}
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (b : Bool) {P : Ctx RTy → Prop}
    (hP40 : ∀ Γ, P Γ → P (Γ.extend 40 (safeTy .unit)))
    (hP41 : ∀ Γ, P Γ → P (Γ.extend 41 (safeTy .unit)))
    {bE sE cValE : Expr}
    (hb : ∀ Γ, P Γ → HasTypeRS1 Γ bE (.ground (.normMu polyNat)))
    (hs : ∀ Γ, P Γ → HasTypeRS1 Γ sE (.ground (safeTy tyString)))
    (hc : ∀ Γ, P Γ → HasTypeRS1 Γ cValE (.ground (safeTy (tySumList tys)))) :
    ∀ (ts : List NormTy) (Γ : Ctx RTy), P Γ →
      HasTypeRS1 Γ (eMatchSumInj tys b bE sE cValE ts) (.ground (safeTy (tySumList tys)))
  | [], Γ, _ => hasTypeRS1_eDefaultS (isInhabited_tySumList tys hinh) Γ
  | (.sum t₁ t₂) :: rest, Γ, hP =>
    .case (Or.inr (by simp))
      (.app (hasTypeRS1_eEqStringS Γ)
        (.pair (hb Γ hP) (.pair (hs Γ hP) (hasTypeRS1_eStringLitS Γ _))))
      (.app (hasTypeRS1_eGrdInj tys hinh b t₁ t₂ _) (hc _ (hP40 Γ hP)))
      (hasTypeRS1_eMatchSumInj hinh b hP40 hP41 hb hs hc rest _ (hP41 Γ hP))
  | .unit :: rest, Γ, hP | .mu _ :: rest, Γ, hP | .prod _ _ :: rest, Γ, hP =>
    hasTypeRS1_eMatchSumInj hinh b hP40 hP41 hb hs hc rest Γ hP

private theorem hasTypeRS1_eMatchMuConstr {tys : List NormTy}
    (hinh : ∀ t ∈ tys, t.isInhabited = true) {P : Ctx RTy → Prop}
    (hP42 : ∀ Γ, P Γ → P (Γ.extend 42 (safeTy .unit)))
    (hP43 : ∀ Γ, P Γ → P (Γ.extend 43 (safeTy .unit)))
    {bE sE cValE : Expr}
    (hb : ∀ Γ, P Γ → HasTypeRS1 Γ bE (.ground (.normMu polyNat)))
    (hs : ∀ Γ, P Γ → HasTypeRS1 Γ sE (.ground (safeTy tyString)))
    (hc : ∀ Γ, P Γ → HasTypeRS1 Γ cValE (.ground (safeTy (tySumList tys)))) :
    ∀ (ts : List NormTy) (Γ : Ctx RTy), P Γ →
      HasTypeRS1 Γ (eMatchMuConstr tys bE sE cValE ts) (.ground (safeTy (tySumList tys)))
  | [], Γ, _ => hasTypeRS1_eDefaultS (isInhabited_tySumList tys hinh) Γ
  | (.mu Q) :: rest, Γ, hP =>
    .case (Or.inr (by simp))
      (.app (hasTypeRS1_eEqStringS Γ)
        (.pair (hb Γ hP) (.pair (hs Γ hP) (hasTypeRS1_eStringLitS Γ _))))
      (.app (hasTypeRS1_eGrdConstr tys hinh Q _) (hc _ (hP42 Γ hP)))
      (hasTypeRS1_eMatchMuConstr hinh hP42 hP43 hb hs hc rest _ (hP43 Γ hP))
  | .unit :: rest, Γ, hP | .sum _ _ :: rest, Γ, hP | .prod _ _ :: rest, Γ, hP =>
    hasTypeRS1_eMatchMuConstr hinh hP42 hP43 hb hs hc rest Γ hP

/-- Typing of `deserializeRS1 γ` at `.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm γ)`. -/
theorem hasTypeRS1_deserializeRS1 {γ : NormTy} (hγ : γ.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (deserializeRS1 γ) (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm γ)) := by
  let tys := (tyFinset γ).toList
  have hγ_mem : γ ∈ tys := Finset.mem_toList.mpr (mem_tyFinset_self γ)
  have hne : tys ≠ [] := fun h ↦ by simp [h] at hγ_mem
  have hinh : ∀ t ∈ tys, t.isInhabited = true := fun t ht ↦
    isInhabited_of_mem_subTypes.1 γ hγ t (Finset.mem_toList.mp ht)
  let U := tySumList tys
  have hU : U.isInhabited = true := isInhabited_tySumList tys hinh
  have hNU : (NormTy.prod tyNat U).isInhabited = true := by simp [NormTy.isInhabited, hU]
  have hLNU := isInhabited_tyList hNU
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod U (tyList (.prod tyNat U)))
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hU, hLNU]
  have hstep : ∀ Γ', HasTypeRS1 Γ' (eDeserStep tys)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
        true := by
      simp [hS,
        show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (.prod (safeTy tyNat) (safeTy tyVtg))
            (.prod (safeTy U) (safeTy (tyList (.prod tyNat U)))))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hb0 : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj true (.var 0))) (.ground (.normMu polyNat)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := true) (.var h0 hDom))
    have hidx : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj true (.proj false (.var 0)))) (.ground (safeTy tyNat)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := true) (hs _ h0))
    have htab : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.proj false (.proj false (.var 0))))
          (.ground (safeTy (tyList (.prod tyNat U)))) :=
      fun _ h0 ↦ .proj (b := false) (.proj (b := false) (hs _ h0))
    have hlu : ∀ {Γ'' : Ctx RTy} {ec : Expr},
        Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' ec (.ground (safeTy tyNat)) →
        HasTypeRS1 Γ'' (.proj false (.app (eLookupNatS U)
          (.pair (.proj true (.proj true (.var 0)))
            (.pair ec (.proj false (.proj false (.proj false (.var 0))))))))
          (.ground (safeTy U)) := fun {Γ'' ec} h0 hec ↦
      .proj (b := false) (γ₁ := safeTy tyBool) (γ₂ := safeTy U)
        (.app (hasTypeRS1_eLookupNatS hU Γ'') (.pair (hb0 Γ'' h0) (.pair hec (htab Γ'' h0))))
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList tyVertex)
          (.proj false (.proj true (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := false) (.proj (b := true) (hs Γ₀ (by simp [Γ₀]))))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : ∀ Γ'', Γ''.lookup 2 = some (.prod (safeTy tyVertex) (safeTy tyVtg)) →
        HasTypeRS1 Γ'' (.var 2) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      fun _ h2 ↦ .var h2 (by simp)
    have hdecode : HasTypeRS1 Γ₂ (eDecodeVertexBody tys (.proj true (.var 2)))
        (.ground (safeTy U)) := by
      have hdv : HasTypeRS1 Γ₂ (.destrS (.const tyVertexBody) (.proj true (.var 2)))
          (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
        HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody)
          (.proj (b := true) (hv2 Γ₂ (by simp [Γ₂])))
      have hunit : ∀ Γ'', HasTypeRS1 Γ''
          (if _ : NormTy.unit ∈ tys then eInjSumListS tys (idxOfTy tys .unit) eUnitS
            else eDefaultS U) (.ground (safeTy U)) := by
        intro Γ''; split_ifs with hu
        · obtain ⟨hlt, hget⟩ := idxOfTy_spec hu
          exact hasTypeRS1_eInjSumListS tys (idxOfTy tys .unit) hlt hinh
            (by rw [hget]; exact hasTypeRS1_eUnitS Γ'')
        · exact hasTypeRS1_eDefaultS hU Γ''
      refine .case (Or.inr (by simp)) hdv (hunit _) ?_
      refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
          (by simp [tyVertT1_eq, safeTy_sum]) (by simp)) ?_ ?_
      · refine hasTypeRS1_eMatchSumInj hinh true
          (P := fun Γ'' ↦ Γ''.lookup 0 =
              some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) ∧
            Γ''.lookup 12 = some (safeTy (.prod tyString tyNat)))
          (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
          (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
          (fun Γ'' h ↦ hb0 Γ'' h.1)
          (fun Γ'' h ↦ .proj (b := true) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
            (by simpa [safeTy_prod] using h.2) (by simp)))
          (fun Γ'' h ↦ hlu h.1 (.proj (b := false) (.var
            (γ := .prod (safeTy tyString) (safeTy tyNat))
            (by simpa [safeTy_prod] using h.2) (by simp))))
          tys _ ⟨by simp [Γ₂, Γ₀], by simp⟩
      · refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
            (by simp [tyVertT2_eq, safeTy_sum]) (by simp)) ?_ ?_
        · refine hasTypeRS1_eMatchSumInj hinh false
            (P := fun Γ'' ↦ Γ''.lookup 0 =
                some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) ∧
              Γ''.lookup 14 = some (safeTy (.prod tyString tyNat)))
            (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
            (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
            (fun Γ'' h ↦ hb0 Γ'' h.1)
            (fun Γ'' h ↦ .proj (b := true) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
              (by simpa [safeTy_prod] using h.2) (by simp)))
            (fun Γ'' h ↦ hlu h.1 (.proj (b := false) (.var
              (γ := .prod (safeTy tyString) (safeTy tyNat))
              (by simpa [safeTy_prod] using h.2) (by simp))))
            tys _ ⟨by simp [Γ₂, Γ₀], by simp⟩
        · refine .case (Or.inr (by simp))
            (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
                (safeTy (.prod tyString tyNat)))
              (by simp [tyVertT3_eq, safeTy_sum]) (by simp)) ?_ ?_
          · have h16 : ∀ {Γ'' : Ctx RTy},
                Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
                Γ''.lookup 16 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
                HasTypeRS1 Γ'' (.app (eGrdPair tys) (.pair
                  (.proj false (.app (eLookupNatS U) (.pair (.proj true (.proj true (.var 0)))
                    (.pair (.proj true (.proj false (.var 16)))
                      (.proj false (.proj false (.proj false (.var 0))))))))
                  (.proj false (.app (eLookupNatS U) (.pair (.proj true (.proj true (.var 0)))
                    (.pair (.proj false (.proj false (.var 16)))
                      (.proj false (.proj false (.proj false (.var 0))))))))))
                  (.ground (safeTy U)) := fun {Γ''} h0 h16 ↦ by
              have hv16 : HasTypeRS1 Γ'' (.var 16)
                  (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
                .var (by simpa [safeTy_prod] using h16) (by simp)
              exact .app (hasTypeRS1_eGrdPair tys hne hinh Γ'')
                (.pair (hlu h0 (.proj (b := true) (.proj (b := false) hv16)))
                  (hlu h0 (.proj (b := false) (.proj (b := false) hv16))))
            exact h16 (by simp [Γ₂, Γ₀]) (by simp)
          · refine hasTypeRS1_eMatchMuConstr hinh
              (P := fun Γ'' ↦ Γ''.lookup 0 =
                  some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) ∧
                Γ''.lookup 17 = some (safeTy (.prod tyString tyNat)))
              (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
              (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
              (fun Γ'' h ↦ hb0 Γ'' h.1)
              (fun Γ'' h ↦ .proj (b := true) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
                (by simpa [safeTy_prod] using h.2) (by simp)))
              (fun Γ'' h ↦ hlu h.1 (.proj (b := false) (.var
                (γ := .prod (safeTy tyString) (safeTy tyNat))
                (by simpa [safeTy_prod] using h.2) (by simp))))
              tys _ ⟨by simp [Γ₂, Γ₀], by simp⟩
    refine .app (.lam (by simp [hU]) ?_) hdecode
    let Γ30 := Γ₂.extend 30 (safeTy U)
    change HasTypeRS1 Γ30 _ _
    exact .pair
      (.pair (hasTypeRS1_eSuccS (hidx Γ30 (by simp [Γ30, Γ₂, Γ₀])))
        (.proj (b := false) (hv2 Γ30 (by simp [Γ30, Γ₂]))))
      (.pair (.var (by simp [Γ30]) (by simp [hU]))
        (hasTypeRS1_eConsS hNU
          (.pair (hidx Γ30 (by simp [Γ30, Γ₂, Γ₀])) (.var (by simp [Γ30]) (by simp [hU])))
          (htab Γ30 (by simp [Γ30, Γ₂, Γ₀]))))
  have hbody_gen : ∀ Γ' : Ctx RTy, Γ'.lookup 0 = some (RTy.ofNorm tyVtg) →
      HasTypeRS1 Γ'
        (.app (eExtractSumListS tys (idxOfTy tys γ) (idxOfTy_spec hγ_mem).1)
          (.proj true (.proj false (.app (eIterCtxS S (eDeserStep tys))
            (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
              (.pair (.pair eZeroS (.app (eRevS tyVertex)
                  (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0)))))
                (.pair (eDefaultS U) (eNilS (.prod tyNat U)))))))))
        (.ground (safeTy γ)) := by
    intro Γ' h0
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (RTy.ofNorm tyVtg)) :=
      .var h0 (by simp)
    have hbE : HasTypeRS1 Γ' (.app (treeSizeExpr tyVtg) (.var 0)) (.ground (.normMu polyNat)) :=
      .app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg) hv0
    have hit : HasTypeRS1 Γ'
        (.app (eIterCtxS S (eDeserStep tys))
          (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
            (.pair (.pair eZeroS (.app (eRevS tyVertex)
                (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0)))))
              (.pair (eDefaultS U) (eNilS (.prod tyNat U))))))
        (.ground (safeTy S)) :=
      .app (hasTypeRS1_eIterCtxS (by simp [NormTy.isInhabited]) hS hstep Γ')
        (.pair (.pair hbE (hasTypeRS1_eUnitS Γ'))
          (.pair (.pair (hasTypeRS1_eZeroS Γ') (.app (hasTypeRS1_eRevS isInhabited_tyVertex Γ')
              (.pair hbE (.toSafe hv0))))
            (.pair (hasTypeRS1_eDefaultS hU Γ') (hasTypeRS1_eNilS hNU Γ'))))
    have hp1 : HasTypeRS1 Γ' (.proj false (.app (eIterCtxS S (eDeserStep tys)) _))
        (.ground (safeTy (.prod U (tyList (.prod tyNat U))))) :=
      .proj (b := false) (γ₁ := safeTy (.prod tyNat tyVtg))
        (γ₂ := safeTy (.prod U (tyList (.prod tyNat U)))) hit
    have hp2 : HasTypeRS1 Γ' (.proj true (.proj false (.app (eIterCtxS S (eDeserStep tys)) _)))
        (.ground (safeTy U)) :=
      .proj (b := true) (γ₁ := safeTy U) (γ₂ := safeTy (tyList (.prod tyNat U))) hp1
    have h1 := HasTypeRSExt.app
      (hasTypeRS1_eExtractSumListS tys (idxOfTy tys γ) (idxOfTy_spec hγ_mem).1 hinh Γ') hp2
    rw [(idxOfTy_spec hγ_mem).2] at h1
    exact h1
  refine .lam (by simp) ?_
  let Γ₀ := Γ.extend 0 (RTy.ofNorm tyVtg)
  change HasTypeRS1 Γ₀ _ _
  have htn : (safeTy γ).toNormRTy = RTy.ofNorm γ := by simp
  rw [← htn]
  refine .toNorm ?_ (hbody_gen Γ₀ (by simp [Γ₀]))
  intro x hfv
  obtain ⟨τx, hlu⟩ := hasTypeRS1_fv_mem (hbody_gen [(0, RTy.ofNorm tyVtg)] (by simp))
    x hfv
  simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
  split_ifs at hlu with hx0
  subst hx0; exact ⟨RTy.ofNorm tyVtg, by simp [Γ₀], by simp⟩

private theorem evalVal_eMatchSumInj {tys : List NormTy}
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (b : Bool)
    {t₁ t₂ : NormTy} {bN : ℕ} {v : ValTree}
    (hs_mem : NormTy.sum t₁ t₂ ∈ tys)
    (ha_mem : (if b then t₁ else t₂) ∈ tys)
    (hbd : (NormTy.sum t₁ t₂).encodeBits.length ≤ bN)
    (hv : v.HasType (if b then t₁ else t₂))
    {P : ValEnv → Prop}
    (hP40 : ∀ ρ, P ρ → P (ρ.extend 40 .unit))
    (hP41 : ∀ ρ, P ρ → P (ρ.extend 41 .unit))
    {bE sE cValE : Expr}
    (hb : ∀ ρ, P ρ → EvalVal bE ρ (ValTree.ofNat bN))
    (hs : ∀ ρ, P ρ → EvalVal sE ρ (ValTree.ofBits (NormTy.sum t₁ t₂).encodeBits))
    (hc : ∀ ρ, P ρ → EvalVal cValE ρ (encVal tys v)) :
    ∀ (ts : List NormTy), NormTy.sum t₁ t₂ ∈ ts → ∀ (ρ : ValEnv), P ρ →
      EvalVal (eMatchSumInj tys b bE sE cValE ts) ρ (encVal tys (.inj b t₁ t₂ v))
  | [], hmem, _, _ => by simp at hmem
  | (.sum s₁ s₂) :: rest, hmem, ρ, hP => by
    have heq_ev := evalVal_eEqStringS (Or.inl hbd)
      (evalVal_pair' (ValTree.hasType_ofNat bN)
        (.pair (hasType_ofBits _) (hasType_ofBits (NormTy.sum s₁ s₂).encodeBits))
        (hb ρ hP)
        (evalVal_pair' (hasType_ofBits _) (hasType_ofBits (NormTy.sum s₁ s₂).encodeBits)
          (hs ρ hP) (evalVal_eStringLitS ρ (NormTy.sum s₁ s₂).encodeBits)))
    by_cases heq : NormTy.sum t₁ t₂ = NormTy.sum s₁ s₂
    · injection heq with h1 h2; subst h1; subst h2
      refine evalVal_case_true (by simpa [ValTree.ofBool_eq] using heq_ev) ?_
      have hi_sum := hinh (.sum t₁ t₂) hs_mem
      simp only [NormTy.isInhabited, Bool.and_eq_true] at hi_sum
      exact evalVal_eGrdInj tys hinh b hi_sum.1 hi_sum.2 hs_mem ha_mem hv (hc _ (hP40 ρ hP))
    · have hne : (NormTy.sum t₁ t₂).encodeBits ≠ (NormTy.sum s₁ s₂).encodeBits :=
        fun h ↦ heq (NormTy.encodeBits_injective h)
      refine evalVal_case_false (by simpa [hne, ValTree.ofBool_eq] using heq_ev) ?_
      have hrest : NormTy.sum t₁ t₂ ∈ rest := by
        simp only [List.mem_cons] at hmem; rcases hmem with h | h
        · exact absurd h heq
        · exact h
      exact evalVal_eMatchSumInj hinh b hs_mem ha_mem hbd hv hP40 hP41 hb hs hc
        rest hrest _ (hP41 ρ hP)
  | .unit :: rest, hmem, ρ, hP | .mu _ :: rest, hmem, ρ, hP
  | .prod _ _ :: rest, hmem, ρ, hP => by
    simp only [List.mem_cons] at hmem
    exact evalVal_eMatchSumInj hinh b hs_mem ha_mem hbd hv hP40 hP41 hb hs hc
      rest (hmem.resolve_left (by intro h; cases h)) ρ hP

private theorem evalVal_eMatchMuConstr {tys : List NormTy}
    (hinh : ∀ t ∈ tys, t.isInhabited = true) {Q : PolyF} {bN : ℕ} {v : ValTree}
    (hm_mem : NormTy.mu Q ∈ tys) (hu_mem : Q.applyNorm (.mu Q) ∈ tys)
    (hbd : (NormTy.mu Q).encodeBits.length ≤ bN) (hv : v.HasType (Q.applyNorm (.mu Q)))
    {P : ValEnv → Prop}
    (hP42 : ∀ ρ, P ρ → P (ρ.extend 42 .unit))
    (hP43 : ∀ ρ, P ρ → P (ρ.extend 43 .unit))
    {bE sE cValE : Expr}
    (hb : ∀ ρ, P ρ → EvalVal bE ρ (ValTree.ofNat bN))
    (hs : ∀ ρ, P ρ → EvalVal sE ρ (ValTree.ofBits (NormTy.mu Q).encodeBits))
    (hc : ∀ ρ, P ρ → EvalVal cValE ρ (encVal tys v)) :
    ∀ (ts : List NormTy), NormTy.mu Q ∈ ts → ∀ (ρ : ValEnv), P ρ →
      EvalVal (eMatchMuConstr tys bE sE cValE ts) ρ (encVal tys (.constr Q v))
  | [], hmem, _, _ => by simp at hmem
  | (.mu Q') :: rest, hmem, ρ, hP => by
    have heq_ev := evalVal_eEqStringS (Or.inl hbd)
      (evalVal_pair' (ValTree.hasType_ofNat bN)
        (.pair (hasType_ofBits _) (hasType_ofBits (NormTy.mu Q').encodeBits))
        (hb ρ hP)
        (evalVal_pair' (hasType_ofBits _) (hasType_ofBits (NormTy.mu Q').encodeBits)
          (hs ρ hP) (evalVal_eStringLitS ρ (NormTy.mu Q').encodeBits)))
    by_cases heq : NormTy.mu Q = NormTy.mu Q'
    · injection heq with hQ; subst hQ
      refine evalVal_case_true (by simpa [ValTree.ofBool_eq] using heq_ev) ?_
      exact evalVal_eGrdConstr tys hinh Q (hinh (.mu Q) hm_mem) hm_mem hu_mem hv
        (hc _ (hP42 ρ hP))
    · have hne : (NormTy.mu Q).encodeBits ≠ (NormTy.mu Q').encodeBits :=
        fun h ↦ heq (NormTy.encodeBits_injective h)
      refine evalVal_case_false (by simpa [hne, ValTree.ofBool_eq] using heq_ev) ?_
      have hrest : NormTy.mu Q ∈ rest := by
        simp only [List.mem_cons] at hmem; rcases hmem with h | h
        · exact absurd h heq
        · exact h
      exact evalVal_eMatchMuConstr hinh hm_mem hu_mem hbd hv hP42 hP43 hb hs hc
        rest hrest _ (hP43 ρ hP)
  | .unit :: rest, hmem, ρ, hP | .sum _ _ :: rest, hmem, ρ, hP
  | .prod _ _ :: rest, hmem, ρ, hP => by
    simp only [List.mem_cons] at hmem
    exact evalVal_eMatchMuConstr hinh hm_mem hu_mem hbd hv hP42 hP43 hb hs hc
      rest (hmem.resolve_left (by intro h; cases h)) ρ hP

/-- Exact `EvalVal` semantics of `deserializeRS1 γ` on any `tyVtg` representation `L` of a
type-`γ` VTG `v`. -/
theorem evalVal_deserializeRS1 {γ : NormTy} (hγ : γ.isInhabited = true)
    {v : Vtg} (hv : v.ty = γ) {L : ValTree} (hrep : VtgRepresents L v)
    {e : Expr} {ρ : ValEnv} (he : EvalVal e ρ L) :
    EvalVal (.app (deserializeRS1 γ) e) ρ v.unfold := by
  subst hv
  obtain ⟨H, rfl, hpos, _, hunf_root, hty_root, hall_reach⟩ := hrep.heap_spec
  let tys := (tyFinset v.ty).toList
  have hγ_mem : v.ty ∈ tys := Finset.mem_toList.mpr (mem_tyFinset_self v.ty)
  have hinh : ∀ t ∈ tys, t.isInhabited = true := fun t ht ↦
    isInhabited_of_mem_subTypes.1 v.ty hγ t (Finset.mem_toList.mp ht)
  let U := tySumList tys
  have hU : U.isInhabited = true := isInhabited_tySumList tys hinh
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod U (tyList (.prod tyNat U)))
  let b := (encVtgNodes H.nodes).cSize
  have hbd_len : H.len ≤ b := by
    have := cSize_encVtgNodes_ge_two_mul H.nodes; simp only [Heap.len_eq_length]; omega
  have hty_of : ∀ i (hi : i < H.len),
      (H.unfold i).tyOf ∈ tys ∧ (H.unfold i).HasType (H.unfold i).tyOf := by
    intro i hi
    obtain ⟨σ, hσ_fin, hσ_ty⟩ := H.reach_hasType_tyFinset hty_root i (hall_reach i hi)
    have ht := H.hasType_unfold hσ_ty
    have hteq : (H.unfold i).tyOf = σ := ValTree.tyOf_eq_of_hasType ht
    rw [hteq]
    exact ⟨Finset.mem_toList.mpr hσ_fin, ht⟩
  have hty_enc : ∀ i (hi : i < H.len), (encVal tys (H.unfold i)).HasType U := fun i hi ↦ by
    obtain ⟨hmem, ht⟩ := hty_of i hi
    obtain ⟨hlt, hget⟩ := idxOfTy_spec hmem
    exact hasType_valSumList tys _ hlt (by rw [hget]; exact ht)
  let mkTab : ℕ → List (ℕ × ValTree) := fun t ↦
    (List.range (min t H.len)).reverse.map fun i ↦ (i, encVal tys (H.unfold i))
  have htab_len : ∀ t, (mkTab t).length = min t H.len := by intro t; simp [mkTab]
  have htab_ty : ∀ t, ∀ p ∈ mkTab t, p.2.HasType U := by
    intro t p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hilt : i < min t H.len := List.mem_range.mp (List.mem_reverse.mp hi)
    exact hty_enc i (by omega)
  have htab_find : ∀ t i, i < min t H.len →
      (mkTab t).find? (fun p ↦ p.1 == i) = some (i, encVal tys (H.unfold i)) := by
    intro t i hi
    have haux : ∀ m, i < m →
        ((List.range m).reverse.map fun j ↦ (j, encVal tys (H.unfold j))).find?
          (fun p ↦ p.1 == i) = some (i, encVal tys (H.unfold i)) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.find?_cons]
        by_cases him : m = i
        · subst him; simp
        · have hbeq : (m == i) = false := beq_false_of_ne him
          simp only [hbeq]
          exact ih (by omega)
    exact haux (min t H.len) hi
  let lastV : ℕ → ValTree := fun t ↦
    if t = 0 then defaultValS U else encVal tys (H.unfold (min t H.len - 1))
  have hlast_ty : ∀ t, (lastV t).HasType U := by
    intro t; simp only [lastV]; split_ifs with ht0
    · exact hasType_defaultValS hU
    · exact hty_enc (min t H.len - 1) (by omega)
  have hty_v : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd
  let F : ℕ → ValTree := fun t ↦
    .pair (.prod tyNat tyVtg) (.prod U (tyList (.prod tyNat U)))
      (.pair tyNat tyVtg (ValTree.ofNat (min t H.len))
        (ValTree.ofList tyVertex ((H.nodes.drop (min t H.len)).map encVNode)))
      (.pair U (tyList (.prod tyNat U)) (lastV t) (encNatAlist U (mkTab t)))
  refine .app he ?_
  let ρ0 := ρ.extend 0 (encVtgNodes H.nodes)
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 (encVtgNodes H.nodes) := EvalVal.var (by simp [ρ0])
  have hb_ev : EvalVal (.app (treeSizeExpr tyVtg) (.var 0)) ρ0 (ValTree.ofNat b) :=
    evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes H.nodes) hv0
  have hiter : EvalVal
      (.app (eIterCtxS S (eDeserStep tys))
        (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
          (.pair (.pair eZeroS (.app (eRevS tyVertex)
              (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0)))))
            (.pair (eDefaultS U) (eNilS (.prod tyNat U))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun t _ ↦ .pair (.pair (ValTree.hasType_ofNat _) (hty_v _))
        (.pair (hlast_ty t) (hasType_encNatAlist (htab_ty t)))) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      let v0 := ValTree.pair (.prod tyNat .unit) S
        (.pair tyNat .unit (ValTree.ofNat b) .unit) (F t)
      by_cases ht : t < H.len
      · have hmin_t : min t H.len = t := Nat.min_eq_left (by omega)
        have hmin_t1 : min (t + 1) H.len = t + 1 := Nat.min_eq_left (by omega)
        have hdrop : H.nodes.drop t = H.nodes[t]'ht :: H.nodes.drop (t + 1) :=
          List.drop_eq_getElem_cons ht
        let nd := H.nodes[t]'ht
        let rem' := H.nodes.drop (t + 1)
        have hcons_eq : ValTree.ofList tyVertex ((H.nodes.drop (min t H.len)).map encVNode) =
            .constr (polyList tyVertex) (.inj false .unit (.prod tyVertex tyVtg)
              (.pair tyVertex tyVtg (encVNode nd)
                (ValTree.ofList tyVertex (rem'.map encVNode)))) := by
          rw [hmin_t, hdrop]; rfl
        have hrem_ev : EvalVal (.proj false (.proj true (.proj false (.var 0)))) (ρ'.extend 0 v0)
            (.constr (polyList tyVertex) (.inj false .unit (.prod tyVertex tyVtg)
              (.pair tyVertex tyVtg (encVNode nd)
                (ValTree.ofList tyVertex (rem'.map encVNode))))) := by
          rw [← hcons_eq]
          exact evalVal_proj_false (evalVal_proj_true (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
        refine evalVal_case_false (.destrS hrem_ev) ?_
        let p2 := ValTree.pair tyVertex tyVtg (encVNode nd)
          (ValTree.ofList tyVertex (rem'.map encVNode))
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have hlu_ev : ∀ {ρ'' : ValEnv} {ec : Expr} {c : ℕ},
            ρ''.lookup 0 = some v0 → c < t → EvalVal ec ρ'' (ValTree.ofNat c) →
            EvalVal (.proj false (.app (eLookupNatS U)
              (.pair (.proj true (.proj true (.var 0)))
                (.pair ec (.proj false (.proj false (.proj false (.var 0))))))))
              ρ'' (encVal tys (H.unfold c)) := by
          intro ρ'' ec c h0 hct hec
          have hev := evalVal_eLookupNatS hU (b := b) (k := c) (as := mkTab t)
            (by omega) (by rw [htab_len]; omega) (htab_ty t)
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (ValTree.hasType_ofNat c) (hasType_encNatAlist (htab_ty t)))
              (evalVal_proj_true (evalVal_proj_true (.var h0)))
              (evalVal_pair' (ValTree.hasType_ofNat c) (hasType_encNatAlist (htab_ty t))
                hec (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false (.var h0))))))
          rw [htab_find t c (by omega)] at hev
          exact evalVal_proj_false hev
        have hdec_ev : EvalVal (eDecodeVertexBody tys (.proj true (.var 2))) ρs
            (encVal tys (H.unfold t)) := by
          have hv2_nd : EvalVal (.proj true (.var 2)) ρs (encVNode nd) :=
            evalVal_proj_true (EvalVal.var (x := 2) (v := p2) (by simp [ρs, p2]))
          have hnd_bd : nd.boundSize ≤ b :=
            boundSize_le_cSize_encVtgNodes (List.getElem_mem ht)
          obtain ⟨σ, hσ_fin, hσ_ty⟩ := H.reach_hasType_tyFinset hty_root t (hall_reach t ht)
          have hσ_mem : σ ∈ tys := Finset.mem_toList.mpr hσ_fin
          rw [H.hasType_eq ht] at hσ_ty
          rw [H.unfold_eq ht]
          cases hnd : nd with
          | unit =>
            have hget : H.nodes[t]'ht = .unit := hnd
            rw [hget] at hσ_ty ⊢; subst hσ_ty
            rw [hnd] at hv2_nd
            refine evalVal_case_true (.destrS hv2_nd) ?_
            simp only [hσ_mem, ↓reduceDIte]
            exact evalVal_eInjSumListS tys _ (idxOfTy_spec hσ_mem).1 (evalVal_eUnitS _)
          | inj b₁ t₁ t₂ c =>
            have hget : H.nodes[t]'ht = .inj b₁ t₁ t₂ c := hnd
            rw [hget] at hσ_ty ⊢; obtain ⟨rfl, hc_ty⟩ := hσ_ty
            have hct : c < t := H.acyclic t ht c (by simp [hget])
            have ha_mem : (if b₁ then t₁ else t₂) ∈ tys := by
              have hsub : (if b₁ then t₁ else t₂) ∈ tyFinset (.sum t₁ t₂) := by
                cases b₁ <;> simp [tyFinset, mem_tyFinset_self]
              exact Finset.mem_toList.mpr (tyFinset_subset_of_mem v.ty (.sum t₁ t₂) hσ_fin hsub)
            rw [hnd] at hv2_nd hnd_bd
            simp only [VNode.boundSize_inj,
              max_le_iff] at hnd_bd
            cases b₁ with
            | true =>
              refine evalVal_case_false (.destrS hv2_nd) ?_
              refine evalVal_case_true (.var rfl) ?_
              refine evalVal_eMatchSumInj hinh true hσ_mem ha_mem hnd_bd.1
                (H.hasType_unfold hc_ty)
                (P := fun ρ'' ↦ ρ''.lookup 0 = some v0 ∧
                  ρ''.lookup 12 = some (.pair tyString tyNat
                    (ValTree.ofBits (NormTy.sum t₁ t₂).encodeBits) (ValTree.ofNat c)))
                (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
                (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
                (fun _ h ↦ evalVal_proj_true (evalVal_proj_true (.var h.1)))
                (fun _ h ↦ evalVal_proj_true (.var h.2))
                (fun _ h ↦ hlu_ev h.1 hct (evalVal_proj_false (.var h.2)))
                tys hσ_mem _ ⟨by simp [ρs, v0], rfl⟩
            | false =>
              refine evalVal_case_false (.destrS hv2_nd) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_true (.var rfl) ?_
              refine evalVal_eMatchSumInj hinh false hσ_mem ha_mem hnd_bd.1
                (H.hasType_unfold hc_ty)
                (P := fun ρ'' ↦ ρ''.lookup 0 = some v0 ∧
                  ρ''.lookup 14 = some (.pair tyString tyNat
                    (ValTree.ofBits (NormTy.sum t₁ t₂).encodeBits) (ValTree.ofNat c)))
                (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
                (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
                (fun _ h ↦ evalVal_proj_true (evalVal_proj_true (.var h.1)))
                (fun _ h ↦ evalVal_proj_true (.var h.2))
                (fun _ h ↦ hlu_ev h.1 hct (evalVal_proj_false (.var h.2)))
                tys hσ_mem _ ⟨by simp [ρs, v0], rfl⟩
          | pair t₁ t₂ c₁ c₂ =>
            have hget : H.nodes[t]'ht = .pair t₁ t₂ c₁ c₂ := hnd
            rw [hget] at hσ_ty ⊢; obtain ⟨rfl, hc₁_ty, hc₂_ty⟩ := hσ_ty
            have hc₁t : c₁ < t := H.acyclic t ht c₁ (by simp [hget])
            have hc₂t : c₂ < t := H.acyclic t ht c₂ (by simp [hget])
            have ht₁_eq : (H.unfold c₁).tyOf = t₁ :=
              ValTree.tyOf_eq_of_hasType (H.hasType_unfold hc₁_ty)
            have ht₂_eq : (H.unfold c₂).tyOf = t₂ :=
              ValTree.tyOf_eq_of_hasType (H.hasType_unfold hc₂_ty)
            have ht₁_mem : (H.unfold c₁).tyOf ∈ tys := by
              rw [ht₁_eq]; exact Finset.mem_toList.mpr (tyFinset_subset_of_mem v.ty (.prod t₁ t₂)
                hσ_fin (by simp [tyFinset, mem_tyFinset_self]))
            have ht₂_mem : (H.unfold c₂).tyOf ∈ tys := by
              rw [ht₂_eq]; exact Finset.mem_toList.mpr (tyFinset_subset_of_mem v.ty (.prod t₁ t₂)
                hσ_fin (by simp [tyFinset, mem_tyFinset_self]))
            have hp_mem : NormTy.prod (H.unfold c₁).tyOf (H.unfold c₂).tyOf ∈ tys := by
              rw [ht₁_eq, ht₂_eq]; exact hσ_mem
            rw [hnd] at hv2_nd
            refine evalVal_case_false (.destrS hv2_nd) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_true (.var rfl) ?_
            have hpair_goal : encVal tys (.pair t₁ t₂ (H.unfold c₁) (H.unfold c₂)) =
                encVal tys (.pair (H.unfold c₁).tyOf (H.unfold c₂).tyOf
                  (H.unfold c₁) (H.unfold c₂)) := by
              rw [ht₁_eq, ht₂_eq]
            rw [hpair_goal]
            exact evalVal_eGrdPair tys hinh ht₁_mem ht₂_mem hp_mem
              (evalVal_pair' (hty_enc c₁ (by omega)) (hty_enc c₂ (by omega))
                (hlu_ev (by simp [ρs, v0]) hc₁t (evalVal_proj_true (evalVal_proj_false (.var rfl))))
                (hlu_ev (by simp [ρs, v0]) hc₂t
                  (evalVal_proj_false (evalVal_proj_false (.var rfl)))))
          | constr Q c =>
            have hget : H.nodes[t]'ht = .constr Q c := hnd
            rw [hget] at hσ_ty ⊢; obtain ⟨rfl, hc_ty⟩ := hσ_ty
            have hct : c < t := H.acyclic t ht c (by simp [hget])
            have hu_mem : Q.applyNorm (.mu Q) ∈ tys := Finset.mem_toList.mpr
              (tyFinset_subset_of_mem v.ty (.mu Q) hσ_fin
                (by simp [tyFinset, applyNorm_mem_polyFinset]))
            rw [hnd] at hv2_nd hnd_bd
            simp only [
              VNode.boundSize_constr, max_le_iff] at hnd_bd
            refine evalVal_case_false (.destrS hv2_nd) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_eMatchMuConstr hinh hσ_mem hu_mem hnd_bd.1
              (H.hasType_unfold hc_ty)
              (P := fun ρ'' ↦ ρ''.lookup 0 = some v0 ∧
                ρ''.lookup 17 = some (.pair tyString tyNat
                  (ValTree.ofBits (NormTy.mu Q).encodeBits) (ValTree.ofNat c)))
              (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
              (fun _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
              (fun _ h ↦ evalVal_proj_true (evalVal_proj_true (.var h.1)))
              (fun _ h ↦ evalVal_proj_true (.var h.2))
              (fun _ h ↦ hlu_ev h.1 hct (evalVal_proj_false (.var h.2)))
              tys hσ_mem _ ⟨by simp [ρs, v0], rfl⟩
        refine .app hdec_ev ?_
        let ρ30 := ρs.extend 30 (encVal tys (H.unfold t))
        change EvalVal _ ρ30 _
        have hv0_30 : EvalVal (.var 0) ρ30 v0 := EvalVal.var (by simp [ρ30, ρs, v0])
        have hv2_30 : EvalVal (.var 2) ρ30 p2 := EvalVal.var (by simp [ρ30, ρs, p2])
        have hv30 : EvalVal (.var 30) ρ30 (encVal tys (H.unfold t)) := EvalVal.var (by simp [ρ30])
        have hidx_30 : EvalVal (.proj true (.proj true (.proj false (.var 0)))) ρ30
            (ValTree.ofNat t) := by
          have h := evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0_30))
          simpa [F, hmin_t] using h
        have htab_cons : mkTab (t + 1) = (t, encVal tys (H.unfold t)) :: mkTab t := by
          simp only [mkTab, hmin_t, hmin_t1, List.range_succ, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.map_cons]
        have hlast_t1 : lastV (t + 1) = encVal tys (H.unfold t) := by
          simp [lastV, hmin_t1]
        have hcons_tab : EvalVal (eConsS (.prod tyNat U) (.pair
              (.proj true (.proj true (.proj false (.var 0)))) (.var 30))
              (.proj false (.proj false (.proj false (.var 0)))))
            ρ30 (encNatAlist U (mkTab (t + 1))) := by
          rw [htab_cons]
          exact evalVal_eConsS (.pair (ValTree.hasType_ofNat t) (hty_enc t ht))
            (fun u hu ↦ by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
              exact .pair (ValTree.hasType_ofNat p.1) (htab_ty t p hp))
            (evalVal_pair' (ValTree.hasType_ofNat t) (hty_enc t ht) hidx_30 hv30)
            (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0_30)))
        have hpair_res := evalVal_pair'
          (.pair (ValTree.hasType_ofNat (t + 1)) (hty_v rem'))
          (.pair (hty_enc t ht) (hasType_encNatAlist (htab_ty (t + 1))))
          (evalVal_pair' (ValTree.hasType_ofNat (t + 1)) (hty_v rem')
            (evalVal_eSuccS hidx_30) (evalVal_proj_false hv2_30))
          (evalVal_pair' (hty_enc t ht) (hasType_encNatAlist (htab_ty (t + 1)))
            hv30 hcons_tab)
        simpa [F, hmin_t1, rem', hlast_t1] using hpair_res
      · have hmin_t : min t H.len = H.len := Nat.min_eq_right (by omega)
        have hmin_t1 : min (t + 1) H.len = H.len := Nat.min_eq_right (by omega)
        have hdrop_nil : H.nodes.drop (min t H.len) = [] := by rw [hmin_t]; exact List.drop_length
        have hFt_eq : F (t + 1) = F t := by
          have ht_ne : t ≠ 0 := by omega
          simp [F, hmin_t, hmin_t1, lastV, mkTab, ht_ne]
        rw [hFt_eq]
        have hv0_nil : EvalVal (.var 0) (ρ'.extend 0 v0) v0 :=
          EvalVal.var (x := 0) (v := v0) (by simp [v0])
        have hnil_ev : EvalVal (.proj false (.proj true (.proj false (.var 0)))) (ρ'.extend 0 v0)
            (.constr (polyList tyVertex) (.inj true .unit (.prod tyVertex tyVtg) .unit)) := by
          have h := evalVal_proj_false (evalVal_proj_true (evalVal_proj_false hv0_nil))
          simpa [F, hdrop_nil, ValTree.ofList_nil, ValTree.ofList_cons, tyVtg_eq_tyList] using h
        refine evalVal_case_true (.destrS hnil_ev) ?_
        exact evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))
    · have hrev_ev : EvalVal (.app (eRevS tyVertex)
            (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0))))
          ρ0 (ValTree.ofList tyVertex (H.nodes.map encVNode)) := by
        have h1 : EvalVal (.app (eRevS tyVertex)
            (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0))))
            ρ0 (ValTree.ofList tyVertex (H.nodes.reverse.map encVNode).reverse) :=
          evalVal_eRevS (fun u hu ↦ by
              obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
            (by simpa [Heap.len_eq_length] using hbd_len)
            (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H.nodes)
              hb_ev (.toSafe hv0))
        simpa [List.map_reverse] using h1
      have hnil_tab : EvalVal (eNilS (.prod tyNat U)) ρ0 (encNatAlist U (mkTab 0)) := by
        simpa [mkTab, encNatAlist_eq] using evalVal_eNilS (.prod tyNat U) ρ0
      have hF0 := evalVal_pair' (.pair (ValTree.hasType_ofNat 0) (hty_v H.nodes))
        (.pair (hasType_defaultValS hU) (hasType_encNatAlist (htab_ty 0)))
        (evalVal_pair' (ValTree.hasType_ofNat 0) (hty_v H.nodes) (evalVal_eZeroS ρ0) hrev_ev)
        (evalVal_pair' (hasType_defaultValS hU) (hasType_encNatAlist (htab_ty 0))
          (evalVal_eDefaultS hU ρ0) hnil_tab)
      have hall0 := evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (.pair (ValTree.hasType_ofNat 0) (hty_v H.nodes))
          (.pair (hasType_defaultValS hU) (hasType_encNatAlist (htab_ty 0))))
        (evalVal_pair' (ValTree.hasType_ofNat b) .unit hb_ev (evalVal_eUnitS ρ0)) hF0
      simpa [F, lastV, mkTab] using hall0
  have hb_ne : b ≠ 0 := by omega
  have hmin_b : min b H.len = H.len := Nat.min_eq_right hbd_len
  have hlast_b : lastV b = encVal tys v.unfold := by
    simp only [lastV, hb_ne, ↓reduceIte, hmin_b, hunf_root]
  have hp_last := evalVal_proj_true (evalVal_proj_false hiter)
  have hty_u : v.unfold.tyOf = v.ty :=
    ValTree.tyOf_eq_of_hasType (v.heap.hasType_unfold v.well_typed)
  simp only [hlast_b, encVal_eq, hty_u] at hp_last
  exact .toNorm
    (evalVal_eExtractSumListS tys (idxOfTy tys v.ty) (idxOfTy_spec hγ_mem).1 hinh hp_last)

/-- **Lemma `l:deser`** (`ms.tex:2437-2444`): for every inhabited ground type `γ`,
`deserializeExpr γ : tyVtg → γ` is a closed, TD-poly-cost `S₁⁻`-function such that whenever
`e : tyVtg` evaluates (under `EvalDP`) to a VTG unfolding to `L` representing a type-`γ` value `v`,
`deserializeExpr γ (e)` evaluates to a value bisimilar to `v`. -/
theorem lemma_deser {γ : NormTy} (hγ : γ.isInhabited = true) :
    HasTypeS1 [] (deserializeExpr γ) (.arrow tyVtg γ) ∧
    IsPolyCostTD (deserializeExpr γ) tyVtg ∧
    (∃ F : ValTree → ValTree,
      ComputesFun (deserializeExpr γ) tyVtg γ F ∧
      ∀ (v : Vtg), v.ty = γ → ∀ (L : ValTree), VtgRepresents L v → F L = v.unfold) ∧
    (∀ {Γ : Ctx NormTy} {e : Expr} {H H₁ : Heap} {θ : Env} {r₁ c₁ : ℕ} {v : Vtg},
      v.ty = γ →
      HasTypeS1 Γ e (.ground tyVtg) →
      Env.WellTyped H Γ θ →
      EvalDP e θ H r₁ H₁ c₁ →
      H₁.HasType r₁ tyVtg →
      VtgRepresents (H₁.unfold r₁) v →
      ∃ r₂ H₂ c₂, EvalDP (.app (deserializeExpr γ) e) θ H r₂ H₂ c₂ ∧
        H₂.unfold r₂ = v.unfold ∧ H₂.HasType r₂ γ) := by
  have hty_rs := hasTypeRS1_deserializeRS1 hγ []
  obtain ⟨hty_s1, hcomp, hpoly⟩ := rs1_seq_td_poly_of_typed hty_rs (seq_deserializeRS1 γ)
  have hF_eq : ∀ (v : Vtg), v.ty = γ → ∀ (L : ValTree), VtgRepresents L v →
      evalFunOfRS1 (deserializeRS1 γ) tyVtg γ hty_rs L = v.unfold := by
    intro v hv L hrep
    obtain ⟨H, rfl, _, _, _, _, _⟩ := hrep.heap_spec
    exact evalFunOfRS1_eq_of_evalVal hty_rs (hasType_encVtgNodes H.nodes)
      (evalVal_deserializeRS1 hγ hv hrep (EvalVal.var (by simp)))
  refine ⟨hty_s1, hpoly, ⟨evalFunOfRS1 (deserializeRS1 γ) tyVtg γ hty_rs, hcomp, hF_eq⟩, ?_⟩
  intro Γ e H H₁ θ r₁ c₁ v hv he hθ hdp hr₁ hrep
  have hdes_Γ : HasTypeS1 Γ (deserializeExpr γ) (.arrow tyVtg γ) := by
    refine HasTypeS1.ctx_congr hty_s1 fun x hx ↦ ?_
    obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem hty_s1 x hx
    simp at hlu
  have happ : HasTypeS1 Γ (.app (deserializeExpr γ) e) (.ground γ) := .app hdes_Γ he
  obtain ⟨r₂, H₂, c₂, hdp₂, hr₂⟩ := EvalDP.totality_and_hasType_S1 happ hθ
  have hev_e := hdp.toEvalVal_S1 he hθ
  have hev_app := hdp₂.toEvalVal_S1 happ hθ
  obtain ⟨r₃, H₃, c₃, hdp₃, _, hunf₃⟩ := hcomp H₁ 0 r₁ hr₁
  have hdes_0 : HasTypeS1 [(0, tyVtg)] (.app (deserializeExpr γ) (.var 0)) (.ground γ) :=
    .app (HasTypeS1.ctx_congr hty_s1 fun x hx ↦ by
        obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem hty_s1 x hx; simp at hlu)
      (.var (by simp) isInhabited_tyVtg)
  have hwt_0 : Env.WellTyped H₁ [(0, tyVtg)] [(0, r₁)] := by
    intro x τ hlu
    simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
    split_ifs at hlu with hx
    subst hx; injection hlu with hτ; subst hτ; exact ⟨r₁, by simp, hr₁⟩
  have hev_tmp := hdp₃.toEvalVal_S1 hdes_0 hwt_0
  have heq_tmp : H₃.unfold r₃ = v.unfold := by
    rw [hunf₃, hF_eq v hv (H₁.unfold r₁) hrep]
  obtain ⟨z, body, hlam, _⟩ := HasTypeS1.arrow_eq_lam hty_s1
  change deserializeExpr γ = .lam z body at hlam
  rw [hlam] at hev_app hev_tmp
  cases hev_app with
  | app he₁ hbody₁ =>
    cases hev_tmp with
    | app he₂ hbody₂ =>
      have hv1 : _ = H₁.unfold r₁ := EvalVal.det he₁ hev_e
      cases he₂ with
      | var hlu =>
        simp only [Env.unfold_nil, Env.unfold_cons,
          ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hfv_body : ∀ x ∈ body.fv, x = z := by
          intro x hx
          by_contra hne
          have hx' : x ∈ (deserializeExpr γ).fv := by simp [hlam, hx, hne]
          obtain ⟨_, hlu'⟩ := hasTypeS1_fv_mem hty_s1 x hx'
          simp at hlu'
        have hcongr : EvalVal body (ValEnv.extend (θ.unfold H) z (H₁.unfold r₁))
            (H₃.unfold r₃) :=
          EvalVal.env_congr hbody₂ fun x hx ↦ by
            have hxz := hfv_body x hx; subst hxz; simp
        rw [hv1] at hbody₁
        have hdet_v := EvalVal.det hbody₁ hcongr
        exact ⟨r₂, H₂, c₂, hdp₂, hdet_v.trans heq_tmp, hr₂⟩

end Papers.arxiv_2205_10348
