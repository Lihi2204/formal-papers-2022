module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperAutBase

/-!
# Bit-Vector NFA Edge Helpers and Walk Summaries (Part 1)

Defines bit-vector NFA edges, the four walk summaries (`downLoopB`, `subToRootB`,
`rootToSubB`, `rootToRootB`), and exact correctness for `downLoopB` and `subToRootB`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Bit-Vector NFA Edge Helpers -/

/-- Decidable `EdgeDown`: `(p₁, some r, p₂) ∈ A.edges` with `jr ∈ R`. -/
@[expose] def edgeDownB (T' : HornALCHOIQTBox) (A : RoleNFA) (R p₁ p₂ : ℕ) : Bool :=
  A.edges.any fun e =>
    (e.1 == p₁) && (e.2.2 == p₂) &&
    match e.2.1 with
    | none => false
    | some r =>
      match T'.roles.idxOf? r with
      | none => false
      | some jr => maskBit R jr

/-- Decidable `EdgeUp`: `(p₁, some r, p₂) ∈ A.edges` with `inv(jr) ∈ R`. -/
@[expose] def edgeUpB (T' : HornALCHOIQTBox) (invTbl : List ℕ) (A : RoleNFA)
    (R p₁ p₂ : ℕ) : Bool :=
  A.edges.any fun e =>
    (e.1 == p₁) && (e.2.2 == p₂) &&
    match e.2.1 with
    | none => false
    | some r =>
      match T'.roles.idxOf? r with
      | none => false
      | some jr => maskBit R (invTbl.getD jr 0)

/-- Decidable `EdgeNamed` between canonical roots `u₁, u₂`. -/
@[expose] def edgeNamedB (T' : HornALCHOIQTBox) (U : ℕ) (st : List Bool) (A : RoleNFA)
    (u₁ u₂ p₁ p₂ : ℕ) : Bool :=
  let m := T'.concepts.length
  A.edges.any fun e =>
    (e.1 == p₁) && (e.2.2 == p₂) &&
    match e.2.1 with
    | none => false
    | some r =>
      match T'.roles.idxOf? r with
      | none => false
      | some jr => satGetRol U m st jr u₁ u₂

/-- Decidable `EdgeNamedToAnon` using `invTbl`: `SatFact (.role (inv jr) (kO+Y) u₁)`. -/
@[expose] def edgeNamedToAnonB (T' : HornALCHOIQTBox) (kO U : ℕ) (invTbl : List ℕ)
    (st : List Bool) (A : RoleNFA) (u₁ Y p₁ p₂ : ℕ) : Bool :=
  let m := T'.concepts.length
  A.edges.any fun e =>
    (e.1 == p₁) && (e.2.2 == p₂) &&
    match e.2.1 with
    | none => false
    | some r =>
      match T'.roles.idxOf? r with
      | none => false
      | some jr => satGetRol U m st (invTbl.getD jr 0) (kO + Y) u₁

private theorem any_roleEdge_iff (T' : HornALCHOIQTBox) (A : RoleNFA) (p₁ p₂ : ℕ)
    (check : ℕ → Bool) :
    (A.edges.any fun e =>
      (e.1 == p₁) && (e.2.2 == p₂) &&
      match e.2.1 with
      | none => false
      | some r =>
        match T'.roles.idxOf? r with
        | none => false
        | some jr => check jr) = true ↔
    ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧ check jr.1 = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, lbl, b⟩, hmem, ⟨rfl, rfl⟩, hlbl⟩
    cases lbl with
    | none => simp at hlbl
    | some r =>
      cases hidx : T'.roles.idxOf? r with
      | none => simp [hidx] at hlbl
      | some jr =>
        simp only [hidx] at hlbl
        obtain ⟨hjr_lt, hj⟩ := rIdx_eq_some_iff_idxOf?.mpr hidx
        exact ⟨r, ⟨jr, hjr_lt⟩, hmem, hj, hlbl⟩
  · rintro ⟨r, jr, hmem, hr, hchk⟩
    refine ⟨(p₁, some r, p₂), hmem, ⟨rfl, rfl⟩, ?_⟩
    dsimp only
    rw [rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩]
    exact hchk

theorem edgeDownB_iff (T' : HornALCHOIQTBox) (A : RoleNFA) (R p₁ p₂ : ℕ) :
    edgeDownB T' A R p₁ p₂ = true ↔ EdgeDown T' A (maskToFinset T'.roles.length R) p₁ p₂ := by
  dsimp only [edgeDownB, EdgeDown_def]
  rw [any_roleEdge_iff]
  constructor
  · rintro ⟨r, jr, hmem, hr, hchk⟩
    exact ⟨r, jr, hmem, hr, mem_maskToFinset.mpr (by rw [← maskBit_eq_testBit]; exact hchk)⟩
  · rintro ⟨r, jr, hmem, hr, hjr⟩
    exact ⟨r, jr, hmem, hr, by rw [maskBit_eq_testBit]; exact mem_maskToFinset.mp hjr⟩

theorem edgeUpB_iff (T' : HornALCHOIQTBox) (A : RoleNFA) (R p₁ p₂ : ℕ) :
    edgeUpB T' (satInvTbl T') A R p₁ p₂ = true ↔
      EdgeUp T' A (maskToFinset T'.roles.length R) p₁ p₂ := by
  dsimp only [edgeUpB, EdgeUp_def]
  rw [any_roleEdge_iff]
  constructor
  · rintro ⟨r, jr, hmem, hr, hchk⟩
    refine ⟨r, jr, hmem, hr, mem_maskToFinset.mpr ?_⟩
    rw [← maskBit_eq_testBit, ← satInvTbl_getD T' jr]; exact hchk
  · rintro ⟨r, jr, hmem, hr, hjr⟩
    exact ⟨r, jr, hmem, hr, by
      rw [satInvTbl_getD T' jr, maskBit_eq_testBit]; exact mem_maskToFinset.mp hjr⟩

theorem edgeNamedB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (A : RoleNFA) {u₁ u₂ p₁ p₂ : ℕ}
    (hu₁ : u₁ < satU OList.length T'.concepts.length P)
    (hu₂ : u₂ < satU OList.length T'.concepts.length P) :
    edgeNamedB T' (satU OList.length T'.concepts.length P) (satClosureB T' s OList P) A
        u₁ u₂ p₁ p₂ = true ↔
      ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧
        SatFact T' s OList.toFinset
          (.role jr (decodeSatNode OList T'.concepts.length u₁)
            (decodeSatNode OList T'.concepts.length u₂)) := by
  unfold edgeNamedB
  rw [any_roleEdge_iff]
  constructor
  · rintro ⟨r, jr, hmem, hr, hchk⟩
    exact ⟨r, jr, hmem, hr, (satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hu₁ hu₂).mp hchk⟩
  · rintro ⟨r, jr, hmem, hr, hrol⟩
    exact ⟨r, jr, hmem, hr, (satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hu₁ hu₂).mpr hrol⟩

theorem edgeNamedToAnonB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (A : RoleNFA) {r₁ Y p₁ p₂ : ℕ}
    (hr₁ : r₁ < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length)
    (hY : Y < 2 ^ T'.concepts.length) :
    edgeNamedToAnonB T' OList.length (satU OList.length T'.concepts.length P) (satInvTbl T')
        (satClosureB T' s OList P) A
        ((canonRootsB (satU OList.length T'.concepts.length P)
          (satClosureB T' s OList P)).getD r₁ 0) Y p₁ p₂ = true ↔
      EdgeNamedToAnon T' s OList.toFinset A
        (decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁)
        (maskToFinset T'.concepts.length Y) p₁ p₂ := by
  let U := satU OList.length T'.concepts.length P
  have hu₁ := canonRootsB_getD_lt hr₁
  have hkY : OList.length + Y < U := by
    dsimp only [U, satU_def, satTwoM_def]; rw [min_eq_right hPm]; omega
  have hdecY : decodeSatNode OList T'.concepts.length (OList.length + Y) =
      .anon (maskToFinset T'.concepts.length Y) := by simp [decodeSatNode_def]
  have heq1 := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₁
  dsimp only [edgeNamedToAnonB, EdgeNamedToAnon_def]
  rw [any_roleEdge_iff]
  constructor
  · rintro ⟨r, jr, hmem, hr, hchk⟩
    rw [satInvTbl_getD T' jr] at hchk
    have hrol := (satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hkY hu₁).mp hchk
    rw [hdecY] at hrol
    exact ⟨r, jr, hmem, hr, satFact_rol_nodeEq_r hrol heq1⟩
  · rintro ⟨r, jr, hmem, hr, hrol⟩
    refine ⟨r, jr, hmem, hr, ?_⟩
    rw [satInvTbl_getD T' jr]
    refine (satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hkY hu₁).mpr ?_
    rw [hdecY]
    exact satFact_rol_nodeEq_r hrol (nodeEq_symm heq1)

/-! ### Four Finite NFA Walk Summary Bit-Vectors -/

/-- Bit-vector fixpoint computing `DownLoop` for NFA `A`.
Indexed by `(idx * q + p₁) * q + p₂` where `q := A.numStates`. -/
@[expose] def downLoopB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (A : RoleNFA) : List Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let q := A.numStates
  let V := M * q * q
  boolFixpoint V fun cur =>
    (List.range V).map fun code =>
      let idx := code / (q * q)
      let p₁ := (code % (q * q)) / q
      let p₂ := code % q
      (p₁ == p₂) ||
      A.edges.contains (p₁, none, p₂) ||
      (List.range q).any (fun pm =>
        cur.getD ((idx * q + p₁) * q + pm) false && cur.getD ((idx * q + pm) * q + p₂) false) ||
      (List.range M).any (fun idx₂ =>
        mStepB T' kO P invTbl st roots idx idx₂ &&
        let R' := msRMask numR twoM twoN idx₂
        (List.range q).any fun q₁ =>
          edgeDownB T' A R' p₁ q₁ &&
          (List.range q).any fun q₂ =>
            cur.getD ((idx₂ * q + q₁) * q + q₂) false && edgeUpB T' invTbl A R' q₂ p₂)

/-- Bit-vector fixpoint computing `SubToRoot` for NFA `A` using precomputed `dl := downLoopB ...`.
Indexed by `((idx * q + p₁) * numR + r₂) * q + p₂`. -/
@[expose] def subToRootB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (A : RoleNFA) (dl : List Bool) : List Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let U := satU kO T'.concepts.length P
  let M := numMS numR twoM twoN
  let q := A.numStates
  let V := M * q * numR * q
  boolFixpoint V fun cur =>
    (List.range V).map fun code =>
      let p₂ := code % q
      let c1 := code / q
      let r₂ := c1 % numR
      let c2 := c1 / numR
      let p₁ := c2 % q
      let idx := c2 / q
      ((idx == r₂) && dl.getD ((idx * q + p₁) * q + p₂) false) ||
      (decide (numR ≤ idx) &&
        (List.range q).any fun p' =>
          dl.getD ((idx * q + p₁) * q + p') false &&
          edgeNamedB T' U st A (kO + msYMask numR twoM idx) (roots.getD r₂ 0) p' p₂) ||
      ((List.range M).any fun idx₂ =>
        mStepB T' kO P invTbl st roots idx idx₂ &&
        let R' := msRMask numR twoM twoN idx₂
        (List.range q).any fun p' =>
          dl.getD ((idx * q + p₁) * q + p') false &&
          (List.range q).any fun q₁ =>
            edgeDownB T' A R' p' q₁ &&
            cur.getD (((idx₂ * q + q₁) * numR + r₂) * q + p₂) false) ||
      (List.range q).any fun p' =>
        cur.getD (((idx * q + p₁) * numR + r₂) * q + p') false && A.edges.contains (p', none, p₂)

/-- Bit-vector fixpoint computing `RootToSub` for NFA `A` using precomputed `dl := downLoopB ...`.
Indexed by `((r₁ * q + p₁) * M + idx) * q + p₂`. -/
@[expose] def rootToSubB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (A : RoleNFA) (dl : List Bool) : List Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let U := satU kO T'.concepts.length P
  let M := numMS numR twoM twoN
  let q := A.numStates
  let V := numR * q * M * q
  boolFixpoint V fun cur =>
    (List.range V).map fun code =>
      let p₂ := code % q
      let c1 := code / q
      let idx := c1 % M
      let c2 := c1 / M
      let p₁ := c2 % q
      let r₁ := c2 / q
      ((idx == r₁) && dl.getD ((idx * q + p₁) * q + p₂) false) ||
      ((List.range q).any fun p' =>
        A.edges.contains (p₁, none, p') &&
        cur.getD (((r₁ * q + p') * M + idx) * q + p₂) false) ||
      (decide (numR ≤ idx) &&
        (List.range q).any fun p' =>
          edgeNamedToAnonB T' kO U invTbl st A (roots.getD r₁ 0) (msYMask numR twoM idx) p₁ p' &&
          dl.getD ((idx * q + p') * q + p₂) false) ||
      (List.range M).any fun idx₂ =>
        mStepB T' kO P invTbl st roots idx idx₂ &&
        let R' := msRMask numR twoM twoN idx₂
        (List.range q).any fun q₂ =>
          cur.getD (((r₁ * q + p₁) * M + idx₂) * q + q₂) false &&
          (List.range q).any fun p' =>
            edgeUpB T' invTbl A R' q₂ p' && dl.getD ((idx * q + p') * q + p₂) false

/-- Bit-vector fixpoint computing `RootToRoot` for NFA `A`.
Indexed by `((r₁ * q + p₁) * numR + r₂) * q + p₂`. -/
@[expose] def rootToRootB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (A : RoleNFA) (dl s2r r2s reach : List Bool) : List Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let U := satU kO T'.concepts.length P
  let M := numMS numR twoM twoN
  let q := A.numStates
  let V := numR * q * numR * q
  boolFixpoint V fun cur =>
    (List.range V).map fun code =>
      let p₂ := code % q
      let c1 := code / q
      let r₂ := c1 % numR
      let c2 := c1 / numR
      let p₁ := c2 % q
      let r₁ := c2 / q
      ((r₁ == r₂) && dl.getD ((r₁ * q + p₁) * q + p₂) false) ||
      edgeNamedB T' U st A (roots.getD r₁ 0) (roots.getD r₂ 0) p₁ p₂ ||
      ((List.range M).any fun idx₂ =>
        mStepB T' kO P invTbl st roots r₁ idx₂ &&
        let R' := msRMask numR twoM twoN idx₂
        (List.range q).any fun q' =>
          edgeDownB T' A R' p₁ q' &&
          s2r.getD (((idx₂ * q + q') * numR + r₂) * q + p₂) false) ||
      ((List.range M).any fun idx₂ =>
        mStepB T' kO P invTbl st roots r₂ idx₂ &&
        let R' := msRMask numR twoM twoN idx₂
        (List.range q).any fun q' =>
          r2s.getD (((r₁ * q + p₁) * M + idx₂) * q + q') false &&
          edgeUpB T' invTbl A R' q' p₂) ||
      ((List.range M).any fun idx =>
        reach.getD idx false &&
        (List.range q).any fun p' =>
          r2s.getD (((r₁ * q + p₁) * M + idx) * q + p') false &&
          s2r.getD (((idx * q + p') * numR + r₂) * q + p₂) false) ||
      (List.range numR).any fun r' =>
        (List.range q).any fun p' =>
          cur.getD (((r₁ * q + p₁) * numR + r') * q + p') false &&
          cur.getD (((r' * q + p') * numR + r₂) * q + p₂) false

/-! ### Exact Soundness & Completeness of the Four Walk Summaries -/

theorem mStepB_target_ge {T' : HornALCHOIQTBox} {kO P : ℕ} {invTbl : List ℕ} {st : List Bool}
    {roots : List ℕ} {idx₁ idx₂ : ℕ}
    (h : mStepB T' kO P invTbl st roots idx₁ idx₂ = true) : ¬ (idx₂ < roots.length) := by
  intro hlt; dsimp only [mStepB_def] at h; simp only [hlt,
    ↓reduceIte] at h; cases h

theorem div_mod_triple {B C a b c : ℕ} (hb : b < B) (hc : c < C) :
    ((a * B + b) * C + c) / (B * C) = a ∧
    (((a * B + b) * C + c) % (B * C)) / C = b ∧
    ((a * B + b) * C + c) % C = c := by
  have h1 : (a * B + b) * C + c = a * (B * C) + (b * C + c) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hrem : b * C + c < B * C := by
    have : (b + 1) * C ≤ B * C := Nat.mul_le_mul_right C hb
    rw [Nat.add_mul, one_mul] at this; omega
  have hCpos : 0 < C := by omega
  have hBCpos : 0 < B * C := by omega
  refine ⟨by
      rw [h1, Nat.mul_comm a, Nat.mul_add_div hBCpos, Nat.div_eq_of_lt hrem, add_zero],
    by
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem, Nat.mul_comm b C,
        Nat.mul_add_div hCpos, Nat.div_eq_of_lt hc, add_zero],
    by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]⟩

theorem div_mod_quad {B C D a b c d : ℕ} (hb : b < B) (hc : c < C) (hd : d < D) :
    let code := ((a * B + b) * C + c) * D + d
    code % D = d ∧ (code / D) % C = c ∧ ((code / D) / C) % B = b ∧ ((code / D) / C) / B = a := by
  have hD : 0 < D := by omega
  have hC : 0 < C := by omega
  have hB : 0 < B := by omega
  have hc1 : (((a * B + b) * C + c) * D + d) / D = (a * B + b) * C + c := by
    rw [Nat.mul_comm _ D, Nat.mul_add_div hD, Nat.div_eq_of_lt hd, add_zero]
  have hc2 : ((a * B + b) * C + c) / C = a * B + b := by
    rw [Nat.mul_comm _ C, Nat.mul_add_div hC, Nat.div_eq_of_lt hc, add_zero]
  exact ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd],
    by rw [hc1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc],
    by rw [hc1, hc2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb],
    by rw [hc1, hc2, Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, add_zero]⟩

theorem triple_lt {A B C a b c : ℕ} (ha : a < A) (hb : b < B) (hc : c < C) :
    (a * B + b) * C + c < A * B * C := by
  have h1 : a * B + b + 1 ≤ A * B := by
    have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
    rw [Nat.add_mul, one_mul] at this; omega
  have h2 : (a * B + b + 1) * C ≤ A * B * C := Nat.mul_le_mul_right C h1
  rw [Nat.add_mul, one_mul] at h2; omega

theorem quad_lt {A B C D a b c d : ℕ}
    (ha : a < A) (hb : b < B) (hc : c < C) (hd : d < D) :
    ((a * B + b) * C + c) * D + d < A * B * C * D := by
  have h1 := triple_lt ha hb hc
  have h2 : (((a * B + b) * C + c) + 1) * D ≤ A * B * C * D := Nat.mul_le_mul_right D h1
  rw [Nat.add_mul, one_mul] at h2; omega

theorem downLoopB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {A : RoleNFA} (hAWF : A.WellFormed) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    let dl := downLoopB T' OList.length P (satInvTbl T') st roots A
    ∀ idx < M, ∀ p₁ < A.numStates, ∀ p₂ < A.numStates,
      dl.getD ((idx * A.numStates + p₁) * A.numStates + p₂) false = true ↔
        DownLoop T' s OList.toFinset A
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx) p₁ p₂ := by
  intro U st roots M dl
  let q := A.numStates; let V := M * q * q
  have hsound : ∀ code < V, dl.getD code false = true →
      DownLoop T' s OList.toFinset A
        (decodeMS hwf hnodup hsO hnomO hPm hPn (code / (q * q)))
        ((code % (q * q)) / q) (code % q) := by
    refine boolFixpoint_sound (V := V) (P := fun code =>
      DownLoop T' s OList.toFinset A
        (decodeMS hwf hnodup hsO hnomO hPm hPn (code / (q * q)))
        ((code % (q * q)) / q) (code % q)) ?_
    intro cur _hlen hcur code hcode hstep
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcode, Option.map_some,
      Option.getD_some] at hstep
    have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      simp [V, this] at hcode
    have hidx_lt : code / (q * q) < M := by
      dsimp only [V] at hcode
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_assoc] at hcode; rw [Nat.mul_comm]; exact hcode)
    have hp1_lt : (code % (q * q)) / q < q :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hqpos hqpos))
    have hp2_lt : code % q < q := Nat.mod_lt _ hqpos
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, Bool.and_eq_true] at hstep
    rcases hstep with ((h1 | h2) | ⟨pm, hpm, hc1, hc2⟩) |
        ⟨idx₂, h2M, hmst, q₁, hq1, hdn, q₂, hq2, hcur2, hup⟩
    · rw [h1]; exact DownLoop.refl _ hp2_lt
    · exact DownLoop.eps _ h2
    · have hc1_lt := triple_lt hidx_lt hp1_lt hpm
      have hc2_lt := triple_lt hidx_lt hpm hp2_lt
      have d1 := div_mod_triple hp1_lt hpm (a := code / (q * q))
      have d2 := div_mod_triple hpm hp2_lt (a := code / (q * q))
      have hdl1 := hcur _ hc1_lt hc1; rw [d1.1, d1.2.1, d1.2.2] at hdl1
      have hdl2 := hcur _ hc2_lt hc2; rw [d2.1, d2.2.1, d2.2.2] at hdl2
      exact DownLoop.trans hdl1 hdl2
    · have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hidx_lt h2M hmst
      have h2ge : ¬ (idx₂ < roots.length) := mStepB_target_ge hmst
      obtain ⟨_, hdec2⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ =
          .anon p (maskToFinset T'.roles.length
            (msRMask roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) idx₂))
            (maskToFinset T'.concepts.length
              (msYMask roots.length (satTwoM T'.concepts.length P) idx₂)) :=
        ⟨_, by dsimp only [decodeMS_def]; dsimp only [roots, U, st] at h2ge
               simp only [h2ge, ↓reduceDIte]; rfl⟩
      have hc_lt := triple_lt h2M hq1 hq2
      have d := div_mod_triple hq1 hq2 (a := idx₂)
      have hdl2 := hcur _ hc_lt hcur2; rw [d.1, d.2.1, d.2.2, hdec2] at hdl2
      rw [hdec2] at hmstep
      exact DownLoop.child hmstep ((edgeDownB_iff _ _ _ _ _).mp hdn) hdl2
        ((edgeUpB_iff _ _ _ _ _).mp hup)
  have hcomp : ∀ ms p₁ p₂, DownLoop T' s OList.toFinset A ms p₁ p₂ →
      ∀ idx < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx = ms →
        dl.getD ((idx * q + p₁) * q + p₂) false = true := by
    intro ms p₁ p₂ hdl
    induction hdl with
    | refl _ hp =>
      intro idx hidx _
      have hc := triple_lt hidx hp hp
      have d := div_mod_triple hp hp (a := idx)
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some, d.1, d.2.1, d.2.2]
      simp
    | eps _ he =>
      intro idx hidx _
      have ⟨hp1, hp2⟩ := hAWF.2 _ he
      have hc := triple_lt hidx hp1 hp2
      have d := div_mod_triple hp1 hp2 (a := idx)
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some, d.1, d.2.1, d.2.2]
      simp [he]
    | trans h1 h2 ih1 ih2 =>
      intro idx hidx hdec
      have hp1 := h1.start_lt hAWF; have hpm := h1.end_lt hAWF; have hp2 := h2.end_lt hAWF
      have hc := triple_lt hidx hp1 hp2
      have d := div_mod_triple hp1 hp2 (a := idx)
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some, d.1, d.2.1, d.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨_, hpm, ih1 idx hidx hdec, ih2 idx hidx hdec⟩)
    | child hmstep hdn hsub hup ih =>
      intro idx hidx hdec
      rw [← hdec] at hmstep
      obtain ⟨idx₂, h2M, hdec2, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hidx hmstep
      have h2ge : ¬ (idx₂ < roots.length) := mStepB_target_ge hmst
      have hdec2' := hdec2
      dsimp only [decodeMS_def] at hdec2'; dsimp only [roots, U, st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at hdec2'
      have hR_eq := hdec2'.2.1
      have ⟨_, _, he1, _, _⟩ := hdn; have ⟨_, _, he2, _, _⟩ := hup
      have hp1 := (hAWF.2 _ he1).1; have hq1 := (hAWF.2 _ he1).2
      have hq2 := (hAWF.2 _ he2).1; have hp2 := (hAWF.2 _ he2).2
      have hc := triple_lt hidx hp1 hp2
      have d := div_mod_triple hp1 hp2 (a := idx)
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some, d.1, d.2.1, d.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      refine Or.inr ⟨idx₂, h2M, hmst, _, hq1,
        (edgeDownB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hdn), _, hq2, ih idx₂ h2M hdec2,
        (edgeUpB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hup)⟩
  intro idx hidx p₁ hp1 p₂ hp2
  constructor
  · intro h
    have h1 := hsound _ (triple_lt hidx hp1 hp2) h
    have d := div_mod_triple hp1 hp2 (a := idx)
    rwa [d.1, d.2.1, d.2.2] at h1
  · exact fun h => hcomp _ _ _ h idx hidx rfl

theorem subToRootB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {A : RoleNFA} (hAWF : A.WellFormed) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    let dl := downLoopB T' OList.length P (satInvTbl T') st roots A
    let s2r := subToRootB T' OList.length P (satInvTbl T') st roots A dl
    ∀ idx < M, ∀ p₁ < A.numStates, ∀ (r₂ : ℕ) (hr₂ : r₂ < roots.length), ∀ p₂ < A.numStates,
      s2r.getD (((idx * A.numStates + p₁) * roots.length + r₂) * A.numStates + p₂) false = true ↔
        SubToRoot T' s OList.toFinset A
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx) p₁
          (decodeRoot hwf hnodup hsO hnomO hPm hPn r₂ hr₂) p₂ := by
  intro U st roots M dl s2r
  let q := A.numStates; let numR := roots.length; let V := M * q * numR * q
  have hdl_iff := downLoopB_iff hwf hnodup hsO hnomO hPm hPn hAWF
  have htwoM : satTwoM T'.concepts.length P = 2 ^ T'.concepts.length := min_eq_right hPm
  have hMpos : 0 < satTwoM T'.concepts.length P := by
    rw [htwoM]; exact Nat.pos_of_ne_zero (by positivity)
  have hsound : ∀ code < V, s2r.getD code false = true →
      ∀ (hr₂ : (code / q) % numR < numR),
        SubToRoot T' s OList.toFinset A
          (decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q))
          (((code / q) / numR) % q)
          (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) (code % q) := by
    refine boolFixpoint_sound (V := V) (P := fun code =>
      ∀ (hr₂ : (code / q) % numR < numR),
        SubToRoot T' s OList.toFinset A
          (decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q))
          (((code / q) / numR) % q)
          (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) (code % q)) ?_
    intro cur _hlen hcur code hcode hstep hr₂
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcode, Option.map_some,
      Option.getD_some] at hstep
    have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      simp [V, this] at hcode
    have hRpos : 0 < numR := by omega
    have hp2 : code % q < q := Nat.mod_lt _ hqpos
    have hc1 : code / q < M * q * numR := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc2 : (code / q) / numR < M * q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hp1 : ((code / q) / numR) % q < q := Nat.mod_lt _ hqpos
    have hidx : ((code / q) / numR) / q < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, List.contains_eq_mem] at hstep
    rcases hstep with ((⟨heq, hdl1⟩ | ⟨hge, p', hp', hdl1, hjmp⟩) |
        ⟨idx₂, h2M, hmst, p', hp', hdl1, q₁, hq1, hdn, hrec⟩) | ⟨p', hp', hrec, heps⟩
    · have hdl' := (hdl_iff _ hidx _ hp1 _ hp2).mp hdl1
      have hdec : decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) := by
        dsimp only [decodeMS_def]
        have hlt' : ((code / q) / numR) / q < numR := heq ▸ hr₂
        dsimp only [q, numR, roots, U, st] at hlt' ⊢
        simp only [hlt', ↓reduceDIte, MState.root.injEq]
        congr 1
      rw [hdec] at hdl' ⊢
      exact SubToRoot.root_self hdl'
    · have hdl' := (hdl_iff _ hidx _ hp1 _ hp').mp hdl1
      have hnotlt : ¬ (((code / q) / numR) / q < numR) := by dsimp only [q, numR]; omega
      obtain ⟨_, _, hdec⟩ : ∃ p R, decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) =
          .anon p R (maskToFinset T'.concepts.length
            (msYMask numR (satTwoM T'.concepts.length P) (((code / q) / numR) / q))) :=
        ⟨_, _, by dsimp only [decodeMS_def]; dsimp only [q, numR, roots, U, st] at hnotlt ⊢
                  simp only [hnotlt, ↓reduceDIte]; rfl⟩
      have hYlt : msYMask numR (satTwoM T'.concepts.length P) (((code / q) / numR) / q) <
          2 ^ T'.concepts.length := lt_of_lt_of_eq (Nat.mod_lt _ hMpos) htwoM
      have hkY : OList.length + msYMask numR (satTwoM T'.concepts.length P)
          (((code / q) / numR) / q) < U := by
        change OList.length + _ < OList.length + satTwoM T'.concepts.length P
        exact Nat.add_lt_add_left (Nat.mod_lt _ hMpos) _
      have hur2 := canonRootsB_getD_lt hr₂
      obtain ⟨r, jr, hre, hr, hrol⟩ :=
        (edgeNamedB_iff hwf hnodup hsO hnomO hPm hPn A hkY hur2).mp hjmp
      have hdecY : decodeSatNode OList T'.concepts.length
          (OList.length + msYMask numR (satTwoM T'.concepts.length P) (((code / q) / numR) / q)) =
          .anon (maskToFinset T'.concepts.length
            (msYMask numR (satTwoM T'.concepts.length P) (((code / q) / numR) / q))) := by
        simp [decodeSatNode_def]
      rw [hdecY] at hrol
      have heq2 := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₂
      rw [hdec] at hdl' ⊢
      exact SubToRoot.direct_jump hdl' ⟨r, jr, hre, hr, satFact_rol_nodeEq_r hrol heq2⟩
    · have hdl' := (hdl_iff _ hidx _ hp1 _ hp').mp hdl1
      have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hidx h2M hmst
      have h2ge : ¬ (idx₂ < numR) := mStepB_target_ge hmst
      obtain ⟨_, hdec2⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ =
          .anon p (maskToFinset T'.roles.length
            (msRMask numR (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) idx₂))
            (maskToFinset T'.concepts.length
              (msYMask numR (satTwoM T'.concepts.length P) idx₂)) :=
        ⟨_, by dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at h2ge
               simp only [h2ge, ↓reduceDIte]; rfl⟩
      have hrec_lt := quad_lt h2M hq1 hr₂ hp2
      have d := div_mod_quad hq1 hr₂ hp2 (a := idx₂)
      dsimp only [q, numR] at d
      have hs2r := hcur _ hrec_lt hrec (by dsimp only [q, numR]; rw [d.2.1]; exact hr₂)
      dsimp only [q, numR] at hs2r
      simp only [d.1, d.2.1, d.2.2.1, d.2.2.2, hdec2] at hs2r
      rw [hdec2] at hmstep
      exact SubToRoot.via_child hdl' hmstep ((edgeDownB_iff _ _ _ _ _).mp hdn) hs2r
    · have hrec_lt := quad_lt hidx hp1 hr₂ hp'
      have d := div_mod_quad hp1 hr₂ hp' (a := ((code / q) / numR) / q)
      dsimp only [q, numR] at d
      have hs2r := hcur _ hrec_lt hrec (by dsimp only [q, numR]; rw [d.2.1]; exact hr₂)
      dsimp only [q, numR] at hs2r
      simp only [d.1, d.2.1, d.2.2.1, d.2.2.2] at hs2r
      exact SubToRoot.eps_r hs2r heps
  have hcomp : ∀ ms p₁ q₂ p₂, SubToRoot T' s OList.toFinset A ms p₁ q₂ p₂ →
      ∀ idx < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx = ms →
      ∀ (r₂ : ℕ) (hr₂ : r₂ < numR),
        decodeRoot hwf hnodup hsO hnomO hPm hPn r₂ hr₂ = q₂ →
        s2r.getD (((idx * q + p₁) * numR + r₂) * q + p₂) false = true := by
    intro ms p₁ q₂ p₂ hsr
    induction hsr with
    | root_self hdl1 =>
      intro idx hidx hdec r₂ hr₂ hdecR
      have hp1 := hdl1.start_lt hAWF; have hp2 := hdl1.end_lt hAWF
      have hidx_eq : idx = r₂ := by
        dsimp only [decodeMS_def] at hdec
        split_ifs at hdec with hlt
        exact decodeRoot_injective hwf hnodup hsO hnomO hPm hPn hlt hr₂
          (MState.root.inj hdec |>.trans hdecR.symm)
      have hc := quad_lt hidx hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := idx)
      dsimp only [q, numR] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inl
        ⟨hidx_eq, (hdl_iff idx hidx _ hp1 _ hp2).mpr (hdec.symm ▸ hdl1)⟩))
    | direct_jump hdl1 hjmp =>
      intro idx hidx hdec r₂ hr₂ hdecR
      obtain ⟨r, jr, hre, hr, hrol⟩ := hjmp
      have hp1 := hdl1.start_lt hAWF; have hp' := hdl1.end_lt hAWF; have hp2 := (hAWF.2 _ hre).2
      have hge : numR ≤ idx := by
        by_contra hlt; push Not at hlt
        dsimp only [decodeMS_def] at hdec; dsimp only [numR, roots, U,
          st] at hlt
        simp only [hlt, ↓reduceDIte] at hdec; cases hdec
      have hnotlt : ¬ (idx < numR) := by omega
      have hdec' := hdec
      dsimp only [decodeMS_def] at hdec'; dsimp only [numR, roots, U,
        st] at hnotlt
      simp only [hnotlt, ↓reduceDIte, MState.anon.injEq] at hdec'
      have hY_eq := hdec'.2.2
      have hc := quad_lt hidx hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := idx)
      dsimp only [q, numR] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range]
      refine Or.inl (Or.inl (Or.inr ⟨hge, _, hp',
        (hdl_iff idx hidx _ hp1 _ hp').mpr (hdec.symm ▸ hdl1), ?_⟩))
      have hkY : OList.length + msYMask numR (satTwoM T'.concepts.length P) idx < U := by
        change OList.length + _ < OList.length + satTwoM T'.concepts.length P
        exact Nat.add_lt_add_left (Nat.mod_lt (idx - numR) hMpos) _
      have hdecY : decodeSatNode OList T'.concepts.length
          (OList.length + msYMask numR (satTwoM T'.concepts.length P) idx) =
          .anon (maskToFinset T'.concepts.length
            (msYMask numR (satTwoM T'.concepts.length P) idx)) := by simp [decodeSatNode_def]
      refine (edgeNamedB_iff hwf hnodup hsO hnomO hPm hPn A hkY (canonRootsB_getD_lt hr₂)).mpr ?_
      refine ⟨r, jr, hre, hr, ?_⟩
      rw [hdecY, hY_eq]
      exact satFact_rol_nodeEq_r (hdecR ▸ hrol)
        (nodeEq_symm (decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₂))
    | via_child hdl1 hmstep hdn hrest ih =>
      intro idx hidx hdec r₂ hr₂ hdecR
      have hp1 := hdl1.start_lt hAWF; have hp' := hdl1.end_lt hAWF
      have ⟨_, _, he1, _, _⟩ := hdn; have hq1 := (hAWF.2 _ he1).2
      have hlt_sub : ∀ ms p₁ q₂ p₂, SubToRoot T' s OList.toFinset A ms p₁ q₂ p₂ → p₂ < q := by
        intro _ _ _ _ h; induction h with
        | root_self hdl => exact hdl.end_lt hAWF
        | direct_jump _ h => obtain ⟨_, _, he, _, _⟩ := h; exact (hAWF.2 _ he).2
        | via_child _ _ _ _ ih' => exact ih'
        | eps_r _ he => exact (hAWF.2 _ he).2
      have hp2 := hlt_sub _ _ _ _ hrest
      rw [← hdec] at hmstep
      obtain ⟨idx₂, h2M, hdec2, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hidx hmstep
      have h2ge : ¬ (idx₂ < numR) := mStepB_target_ge hmst
      have hdec2' := hdec2
      dsimp only [decodeMS_def] at hdec2'; dsimp only [numR, roots, U,
        st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at hdec2'
      have hR_eq := hdec2'.2.1
      have hc := quad_lt hidx hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := idx)
      dsimp only [q, numR] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨idx₂, h2M, hmst, _, hp',
        (hdl_iff idx hidx _ hp1 _ hp').mpr (hdec.symm ▸ hdl1), _, hq1,
        (edgeDownB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hdn), ih idx₂ h2M hdec2 r₂ hr₂ hdecR⟩)
    | eps_r hprev heps ih =>
      intro idx hidx hdec r₂ hr₂ hdecR
      have hlt_s : ∀ ms p₁ q₂ p₂, SubToRoot T' s OList.toFinset A ms p₁ q₂ p₂ → p₁ < q := by
        intro _ _ _ _ h; induction h with
        | root_self hdl => exact hdl.start_lt hAWF
        | direct_jump hdl _ => exact hdl.start_lt hAWF
        | via_child hdl _ _ _ _ => exact hdl.start_lt hAWF
        | eps_r _ _ ih' => exact ih'
      have hp1 := hlt_s _ _ _ _ hprev
      have hp' := (hAWF.2 _ heps).1; have hp2 := (hAWF.2 _ heps).2
      have hc := quad_lt hidx hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := idx)
      dsimp only [q, numR] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq]
      exact Or.inr ⟨_, hp', ih idx hidx hdec r₂ hr₂ hdecR, heps⟩
  intro idx hidx p₁ hp1 r₂ hr₂ p₂ hp2
  constructor
  · intro h
    have hc := quad_lt hidx hp1 hr₂ hp2
    have d := div_mod_quad hp1 hr₂ hp2 (a := idx)
    dsimp only [q, numR] at d
    have h1 := hsound _ hc h (by dsimp only [q, numR]; rw [d.2.1]; exact hr₂)
    dsimp only [q, numR] at h1
    simpa only [d.1, d.2.1, d.2.2.1, d.2.2.2] using h1
  · exact fun h => hcomp _ _ _ _ h idx hidx rfl r₂ hr₂ rfl

end Papers.arxiv_2203_09361
