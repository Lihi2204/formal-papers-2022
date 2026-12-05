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

public import Papers.arxiv_2203_09361.HornSROIQForest
public import Papers.arxiv_2203_09361.HornSROIQUpperSatCorrect
public import Papers.arxiv_2203_09361.HornSROIQUpperSat
public import Papers.arxiv_2203_09361.HornSROIQUpperUnfold

/-!
# Bit-Vector Automaton Summaries and Compressed-Edge Reachability

This module builds computable bit-vector implementations of:
1. Canonical named roots `canonRootsB` and noncomputable bijection `decodeRoot` with `NamedRoot`.
2. Finite Markov-state indexing (`numMS`, `decodeMS`), `mStepB`, and `reachMSB`.
3. The four finite NFA walk summaries: `downLoopB`, `subToRootB`, `rootToSubB`, `rootToRootB`.
4. Simultaneous compressed-edge reachability `chainEdgeCheckB` via `boolFixpoint` over base-`maxQ`
   vectors, capped by `P`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Capped Powers and Base-`b` Vector Encoding -/

/-- `P`-capped power `min P (b ^ e)`. -/
@[expose] def powCapP (P b : ℕ) : ℕ → ℕ
  | 0 => min P 1
  | e + 1 => min P (powCapP P b e * b)

theorem powCapP_le (P b e : ℕ) : powCapP P b e ≤ P := by
  cases e <;> simp [powCapP]

theorem powCapP_eq {P b e : ℕ} (hb : 0 < b) (h : b ^ e ≤ P) : powCapP P b e = b ^ e := by
  induction e with
  | zero => simp [powCapP, min_eq_right (by simpa using h)]
  | succ e ih =>
    have hle : b ^ e ≤ b ^ (e + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hb
    rw [powCapP, ih (le_trans hle h), ← pow_succ, min_eq_right h]

/-- Read the `k`-th digit of a base-`b` integer `v` using `powCapP P b k`. -/
@[expose] def vecGet (P b v k : ℕ) : ℕ :=
  (v / powCapP P b k) % b

/-- Encode a list of digits `< b` in base `b` (least-significant digit first). -/
@[expose] def vecEncode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * vecEncode b xs

/-- Decode a length-`len` list of digits `< b` from `v`. -/
@[expose] def vecDecode (P b len v : ℕ) : List ℕ :=
  (List.range len).map fun k => vecGet P b v k

theorem vecEncode_lt {b : ℕ} {xs : List ℕ} (_hb : 0 < b) (h : ∀ x ∈ xs, x < b) :
    vecEncode b xs < b ^ xs.length := by
  induction xs with
  | nil => simp [vecEncode]
  | cons x tl ih =>
    simp only [vecEncode, List.length_cons, pow_succ']
    have hx : x < b := h x List.mem_cons_self
    have htl : vecEncode b tl < b ^ tl.length := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 : b * (vecEncode b tl + 1) ≤ b * b ^ tl.length := Nat.mul_le_mul_left b htl
    rw [Nat.mul_add, mul_one] at h1
    omega

theorem vecGet_lt {P b v k : ℕ} (hb : 0 < b) : vecGet P b v k < b :=
  Nat.mod_lt _ hb

theorem vecGet_vecEncode {P b : ℕ} (hb : 0 < b) {xs : List ℕ} (h : ∀ x ∈ xs, x < b)
    (hP : b ^ xs.length ≤ P) {k : ℕ} (hk : k < xs.length) :
    vecGet P b (vecEncode b xs) k = xs.getD k 0 := by
  have hpow : powCapP P b k = b ^ k :=
    powCapP_eq hb (le_trans (Nat.pow_le_pow_right hb (Nat.le_of_lt hk)) hP)
  rw [vecGet, hpow]
  clear hpow hP
  induction xs generalizing k with
  | nil => cases hk
  | cons x tl ih =>
    have hx : x < b := h x List.mem_cons_self
    cases k with
    | zero =>
      simp only [vecEncode, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ k' =>
      simp only [vecEncode, pow_succ', List.getD_cons_succ]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hk)

theorem vecDecode_length (P b len v : ℕ) : (vecDecode P b len v).length = len := by
  simp [vecDecode]

theorem vecDecode_getD {P b len v k : ℕ} (hk : k < len) :
    (vecDecode P b len v).getD k 0 = vecGet P b v k := by
  simp [vecDecode, List.getD_eq_getElem?_getD, hk]

theorem vecDecode_vecEncode {P b : ℕ} (hb : 0 < b) {xs : List ℕ} (h : ∀ x ∈ xs, x < b)
    (hP : b ^ xs.length ≤ P) : vecDecode P b xs.length (vecEncode b xs) = xs := by
  apply List.ext_getElem (by simp [vecDecode])
  intro k hk1 hk2
  have hget := vecGet_vecEncode hb h hP hk2
  simp only [vecDecode, List.getElem_map, List.getElem_range]
  rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]

/-! ### `NodeEq` Invariance Helpers -/

theorem satFact_con_nodeEq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {i u v} (h : SatFact T s O' (.concept i u)) (heq : NodeEq T s O' u v) :
    SatFact T s O' (.concept i v) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.concept_eq h heq

theorem satFact_rol_nodeEq_l {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j u v w} (h : SatFact T s O' (.role j u v)) (heq : NodeEq T s O' u w) :
    SatFact T s O' (.role j w v) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.role_of_roles (SatFact.roles_eq_l (SatFact.roles_of_role h) heq)
      (T.mem_supClosure_self j)

theorem satFact_rol_nodeEq_r {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j u v w} (h : SatFact T s O' (.role j u v)) (heq : NodeEq T s O' v w) :
    SatFact T s O' (.role j u w) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.role_of_roles (SatFact.roles_eq_r (SatFact.roles_of_role h) heq)
      (T.mem_supClosure_self j)

theorem satFact_rls_nodeEq_l {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {R u v w} (h : SatFact T s O' (.roles R u v)) (heq : NodeEq T s O' u w) :
    SatFact T s O' (.roles R w v) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.roles_eq_l h heq

theorem isMaxChild_nodeEq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {u v R Y} (heq : NodeEq T s O' u v) :
    IsMaxChild T s O' u R Y ↔ IsMaxChild T s O' v R Y := by
  constructor <;> intro ⟨h1, h2, h3⟩
  · exact ⟨satFact_rls_nodeEq_l h1 heq, h2, fun R' Y' hR' =>
      h3 R' Y' (satFact_rls_nodeEq_l hR' (nodeEq_symm heq))⟩
  · exact ⟨satFact_rls_nodeEq_l h1 (nodeEq_symm heq), h2, fun R' Y' hR' =>
      h3 R' Y' (satFact_rls_nodeEq_l hR' heq)⟩

theorem notBlockedByNamed_nodeEq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {u v R Y} (heq : NodeEq T s O' u v) :
    NotBlockedByNamed T s O' u R Y ↔ NotBlockedByNamed T s O' v R Y := by
  constructor <;> intro h c r d ic jr id w hax hc hr hd hcu hjr hdY hrol hdw
  · exact h c r d ic jr id w hax hc hr hd (satFact_con_nodeEq hcu (nodeEq_symm heq)) hjr hdY
      (satFact_rol_nodeEq_l hrol (nodeEq_symm heq)) hdw
  · exact h c r d ic jr id w hax hc hr hd (satFact_con_nodeEq hcu heq) hjr hdY
      (satFact_rol_nodeEq_l hrol heq) hdw

theorem notBlockedByParent_nodeEq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {p₁ p₂ R_par u R Y} (heq : NodeEq T s O' p₁ p₂) :
    NotBlockedByParent T s O' p₁ R_par u R Y ↔ NotBlockedByParent T s O' p₂ R_par u R Y := by
  constructor <;> intro h c r d ic jr id hax hc hr hd hcu hinv hdp hjr
  · exact h c r d ic jr id hax hc hr hd hcu hinv (satFact_con_nodeEq hdp (nodeEq_symm heq)) hjr
  · exact h c r d ic jr id hax hc hr hd hcu hinv (satFact_con_nodeEq hdp heq) hjr

/-! ### Canonical Named Roots (`canonRootsB`) -/

/-- Canonical list of smallest `NodeEq`-representatives among named nodes `< U`. -/
@[expose] def canonRootsB (U : ℕ) (st : List Bool) : List ℕ :=
  (List.range U).filter fun u =>
    satGetNam U st u && !(List.range u).any fun v => satGetNam U st v && satGetEq U st v u

theorem canonRootsB_mem_lt {U : ℕ} {st : List Bool} {u : ℕ} (h : u ∈ canonRootsB U st) :
    u < U :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem canonRootsB_getD_lt {U : ℕ} {st : List Bool} {i : ℕ}
    (hi : i < (canonRootsB U st).length) : (canonRootsB U st).getD i 0 < U := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact canonRootsB_mem_lt (List.getElem_mem hi)

theorem canonRootsB_pairwise_lt (U : ℕ) (st : List Bool) :
    (canonRootsB U st).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem canonRootsB_strictMono {U : ℕ} {st : List Bool} {i j : ℕ}
    (hi : i < (canonRootsB U st).length) (hj : j < (canonRootsB U st).length) (hij : i < j) :
    (canonRootsB U st).getD i 0 < (canonRootsB U st).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.pairwise_iff_getElem.mp (canonRootsB_pairwise_lt U st) i j hi hj hij

theorem canonRootsB_named {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {i : ℕ} (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length) :
    SatFact T' s OList.toFinset
      (.named (decodeSatNode OList T'.concepts.length
        ((canonRootsB (satU OList.length T'.concepts.length P)
          (satClosureB T' s OList P)).getD i 0))) := by
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  have hmem : (canonRootsB U st).getD i 0 ∈ canonRootsB U st := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hfilt := (List.mem_filter.mp hmem).2
  simp only [Bool.and_eq_true] at hfilt
  exact (satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn (canonRootsB_mem_lt hmem)).mp hfilt.1

/-- Noncomputable decoding of canonical root index `i` to `NamedRoot T' s OList.toFinset`. -/
@[expose] noncomputable def decodeRoot {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (i : ℕ) (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length) : NamedRoot T' s OList.toFinset :=
  Quotient.mk (namedSetoid T' s OList.toFinset)
    ⟨decodeSatNode OList T'.concepts.length
      ((canonRootsB (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)).getD i 0),
     canonRootsB_named hwf hnodup hsO hnomO hPm hPn hi⟩

theorem decodeRoot_rep_nodeEq {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {i : ℕ} (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length) :
    NodeEq T' s OList.toFinset
      (decodeSatNode OList T'.concepts.length
        ((canonRootsB (satU OList.length T'.concepts.length P)
          (satClosureB T' s OList P)).getD i 0))
      (decodeRoot hwf hnodup hsO hnomO hPm hPn i hi).rep :=
  NamedRoot.mk_rep_eq _ _

theorem decodeRoot_injective {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {i j : ℕ} (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length)
    (hj : j < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length)
    (heq : decodeRoot hwf hnodup hsO hnomO hPm hPn i hi =
      decodeRoot hwf hnodup hsO hnomO hPm hPn j hj) : i = j := by
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  have hneq : NodeEq T' s OList.toFinset
      (decodeSatNode OList T'.concepts.length ((canonRootsB U st).getD i 0))
      (decodeSatNode OList T'.concepts.length ((canonRootsB U st).getD j 0)) :=
    Quotient.exact heq
  have hcontra : ∀ a b, (ha : a < (canonRootsB U st).length) →
      (hb : b < (canonRootsB U st).length) → a < b →
      NodeEq T' s OList.toFinset
        (decodeSatNode OList T'.concepts.length ((canonRootsB U st).getD a 0))
        (decodeSatNode OList T'.concepts.length ((canonRootsB U st).getD b 0)) → False := by
    intro a b ha hb hab hne
    have hlt := canonRootsB_strictMono ha hb hab
    have hlt_a := canonRootsB_getD_lt ha
    have hlt_b := canonRootsB_getD_lt hb
    have hmem_b : (canonRootsB U st).getD b 0 ∈ canonRootsB U st := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      exact List.getElem_mem hb
    have hfilt := (List.mem_filter.mp hmem_b).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hfilt
    have hno := hfilt.2 ((canonRootsB U st).getD a 0) hlt
    have hnam_a : satGetNam U st ((canonRootsB U st).getD a 0) = true :=
      (satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hlt_a).mpr
        (canonRootsB_named hwf hnodup hsO hnomO hPm hPn ha)
    rcases hne with hdec | heq_fact
    · have := congrArg (encodeSatNode OList) hdec
      rw [encodeSatNode_decodeSatNode hnodup hPm hlt_a,
        encodeSatNode_decodeSatNode hnodup hPm hlt_b] at this
      omega
    · have heq_b : satGetEq U st ((canonRootsB U st).getD a 0)
          ((canonRootsB U st).getD b 0) = true :=
        (satClosureB_iff_eq hwf hnodup hsO hnomO hPm hPn hlt_a hlt_b).mpr heq_fact
      exact hno ⟨hnam_a, heq_b⟩
  by_contra hne_ij
  rcases Nat.lt_or_gt_of_ne hne_ij with hlt | hgt
  · exact hcontra i j hi hj hlt hneq
  · exact hcontra j i hj hi hgt (nodeEq_symm hneq)

theorem decodeRoot_surjective {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (q : NamedRoot T' s OList.toFinset) :
    ∃ (i : ℕ) (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length),
      decodeRoot hwf hnodup hsO hnomO hPm hPn i hi = q := by
  classical
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  have hrepO : SatNodeInO OList q.rep :=
    (satClosureB_complete hwf hsO hnomO hPm hPn q.rep_named).1
  have hex : ∃ u, u < U ∧ SatFact T' s OList.toFinset (.named (decodeSatNode OList _ u)) ∧
      NodeEq T' s OList.toFinset (decodeSatNode OList _ u) q.rep := by
    refine ⟨encodeSatNode OList q.rep, encodeSatNode_lt hPm hrepO, ?_, ?_⟩
    · rw [decodeSatNode_encodeSatNode hrepO]; exact q.rep_named
    · rw [decodeSatNode_encodeSatNode hrepO]; exact nodeEq_refl _ _ _ _
  let u₀ := Nat.find hex
  have hu₀ := Nat.find_spec hex
  have hmin : ∀ v < u₀, ¬ (v < U ∧
      SatFact T' s OList.toFinset (.named (decodeSatNode OList _ v)) ∧
      NodeEq T' s OList.toFinset (decodeSatNode OList _ v) q.rep) :=
    fun v hv => Nat.find_min hex hv
  have hmem : u₀ ∈ canonRootsB U st := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hu₀.1, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    refine ⟨(satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hu₀.1).mpr hu₀.2.1, fun v hv => ?_⟩
    by_contra hne
    have hvU : v < U := lt_trans hv hu₀.1
    have hvn := (satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hvU).mp hne.1
    have hve := (satClosureB_iff_eq hwf hnodup hsO hnomO hPm hPn hvU hu₀.1).mp hne.2
    exact hmin v hv ⟨hvU, hvn, nodeEq_trans (Or.inr hve) hu₀.2.2⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i, hi, ?_⟩
  have hgetD : (canonRootsB U st).getD i 0 = u₀ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
  have hq_eq : q = Quotient.mk (namedSetoid T' s OList.toFinset) ⟨q.rep, q.rep_named⟩ :=
    (Quotient.out_eq q).symm
  rw [hq_eq]
  apply Quotient.sound
  change NodeEq T' s OList.toFinset
    (decodeSatNode OList _ ((canonRootsB U st).getD i 0)) q.rep
  rw [hgetD]
  exact hu₀.2.2

/-- Canonical root index of an individual `a ∈ OList` (or `none` if `a ∉ OList`). -/
@[expose] def rootIdxOfInd (OList : List ℕ) (U : ℕ) (st : List Bool) (roots : List ℕ)
    (a : ℕ) : Option ℕ :=
  match OList.idxOf? a with
  | none => none
  | some ia =>
    (List.range roots.length).find? fun i =>
      let r := roots.getD i 0
      r == ia || satGetEq U st r ia

theorem rootIdxOfInd_spec {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {a : ℕ} (ha : a ∈ OList.toFinset) :
    ∃ (i : ℕ) (hi : i < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length),
      rootIdxOfInd OList (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)
        (canonRootsB (satU OList.length T'.concepts.length P)
          (satClosureB T' s OList P)) a = some i ∧
      decodeRoot hwf hnodup hsO hnomO hPm hPn i hi = namedRootOf ha := by
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  have haL : a ∈ OList := List.mem_toFinset.mp ha
  obtain ⟨ia, hia_idx, hia_lt, hia_get⟩ :
      ∃ ia, OList.idxOf? a = some ia ∧ ia < OList.length ∧ OList.getD ia 0 = a := by
    cases h : OList.idxOf? a with
    | none => exact absurd (List.idxOf?_eq_none_iff.mp h) (fun h' => h' haL)
    | some ia =>
      have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp h
      exact ⟨ia, rfl, hlt, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hget]⟩
  have hdec_ia : decodeSatNode OList T'.concepts.length ia = .ind a := by
    simp only [decodeSatNode_def, hia_lt, ↓reduceIte, hia_get]
  have hiaU : ia < U := by
    dsimp only [U, satU_def, satTwoM_def]; rw [min_eq_right hPm]
    have : 0 < 2 ^ T'.concepts.length := Nat.pos_of_ne_zero (by positivity)
    omega
  obtain ⟨i₀, hi₀, hdec_i₀⟩ := decodeRoot_surjective hwf hnodup hsO hnomO hPm hPn (namedRootOf ha)
  have hmatch : ∀ i, (hi : i < roots.length) →
      ((roots.getD i 0 == ia || satGetEq U st (roots.getD i 0) ia) = true ↔
        decodeRoot hwf hnodup hsO hnomO hPm hPn i hi = namedRootOf ha) := by
    intro i hi
    have hriU : roots.getD i 0 < U := canonRootsB_getD_lt hi
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h
      apply Quotient.sound
      change NodeEq T' s OList.toFinset (decodeSatNode OList _ (roots.getD i 0)) (.ind a)
      rcases h with rfl | heq
      · exact Or.inl hdec_ia
      · rw [← hdec_ia]
        exact Or.inr ((satClosureB_iff_eq hwf hnodup hsO hnomO hPm hPn hriU hiaU).mp heq)
    · intro heq
      have hne : NodeEq T' s OList.toFinset (decodeSatNode OList _ (roots.getD i 0)) (.ind a) :=
        Quotient.exact heq
      rw [← hdec_ia] at hne
      rcases hne with hdec | hfact
      · left
        have := congrArg (encodeSatNode OList) hdec
        rwa [encodeSatNode_decodeSatNode hnodup hPm hriU,
          encodeSatNode_decodeSatNode hnodup hPm hiaU] at this
      · right
        exact (satClosureB_iff_eq hwf hnodup hsO hnomO hPm hPn hriU hiaU).mpr hfact
  have hex_find : ∃ i ∈ List.range roots.length,
      (roots.getD i 0 == ia || satGetEq U st (roots.getD i 0) ia) = true :=
    ⟨i₀, List.mem_range.mpr hi₀, (hmatch i₀ hi₀).mpr hdec_i₀⟩
  cases hf : (List.range roots.length).find?
      (fun i => roots.getD i 0 == ia || satGetEq U st (roots.getD i 0) ia) with
  | none =>
    exfalso
    obtain ⟨i, hi_mem, hi_ok⟩ := hex_find
    exact absurd hi_ok (by simpa using List.find?_eq_none.mp hf i hi_mem)
  | some i =>
    have hi_lt : i < roots.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hi_ok := List.find?_some hf
    refine ⟨i, hi_lt, ?_, (hmatch i hi_lt).mp hi_ok⟩
    unfold rootIdxOfInd; rw [hia_idx]; exact hf

/-! ### Finite Markov-State Indexing, Blocking Predicates, `mStepB`, and `reachMSB` -/

/-- Total number of Markov-state indices for `numR` roots, `twoM` concept masks, `twoN` role
masks. -/
@[expose] def numMS (numR twoM twoN : ℕ) : ℕ :=
  numR + (numR + twoM) * twoN * twoM

/-- Extract the parent-kind component `pk` from an anonymous Markov-state index `idx`. -/
@[expose] def msParKind (numR twoM twoN idx : ℕ) : ℕ :=
  (idx - numR) / (twoN * twoM)

/-- Extract the role-set mask `R` from an anonymous Markov-state index `idx`. -/
@[expose] def msRMask (numR twoM twoN idx : ℕ) : ℕ :=
  ((idx - numR) % (twoN * twoM)) / twoM

/-- Extract the concept-set mask `Y` from an anonymous Markov-state index `idx`. -/
@[expose] def msYMask (numR twoM idx : ℕ) : ℕ :=
  (idx - numR) % twoM

/-- Encode an anonymous Markov state `(pk, R, Y)` as an index in `[numR, numMS)`. -/
@[expose] def mkAnonMS (numR twoM twoN pk R Y : ℕ) : ℕ :=
  numR + (pk * twoN + R) * twoM + Y

theorem mkAnonMS_lt {numR twoM twoN pk R Y : ℕ}
    (hpk : pk < numR + twoM) (hR : R < twoN) (hY : Y < twoM) :
    mkAnonMS numR twoM twoN pk R Y < numMS numR twoM twoN := by
  unfold mkAnonMS numMS
  have h1 : pk * twoN + R + 1 ≤ (numR + twoM) * twoN := by
    have : (pk + 1) * twoN ≤ (numR + twoM) * twoN := Nat.mul_le_mul_right twoN hpk
    rw [Nat.add_mul, one_mul] at this; omega
  have h2 : (pk * twoN + R + 1) * twoM ≤ (numR + twoM) * twoN * twoM :=
    Nat.mul_le_mul_right twoM h1
  rw [Nat.add_mul, one_mul] at h2
  omega

theorem msParKind_mkAnonMS {numR twoM twoN pk R Y : ℕ} (hR : R < twoN) (hY : Y < twoM) :
    msParKind numR twoM twoN (mkAnonMS numR twoM twoN pk R Y) = pk := by
  unfold msParKind mkAnonMS
  have hsub : numR + (pk * twoN + R) * twoM + Y - numR = (twoN * twoM) * pk + (R * twoM + Y) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm pk]; omega
  rw [hsub]
  have hrem : R * twoM + Y < twoN * twoM := by
    have : (R + 1) * twoM ≤ twoN * twoM := Nat.mul_le_mul_right twoM hR
    rw [Nat.add_mul, one_mul] at this; omega
  have hpos : 0 < twoN * twoM := by omega
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, add_zero]

theorem msRMask_mkAnonMS {numR twoM twoN pk R Y : ℕ} (hR : R < twoN) (hY : Y < twoM) :
    msRMask numR twoM twoN (mkAnonMS numR twoM twoN pk R Y) = R := by
  unfold msRMask mkAnonMS
  have hsub : numR + (pk * twoN + R) * twoM + Y - numR = pk * (twoN * twoM) + (R * twoM + Y) := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [hsub]
  have hrem : R * twoM + Y < twoN * twoM := by
    have : (R + 1) * twoM ≤ twoN * twoM := Nat.mul_le_mul_right twoM hR
    rw [Nat.add_mul, one_mul] at this; omega
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem, Nat.mul_comm R twoM,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hY, add_zero]

theorem msYMask_mkAnonMS {numR twoM twoN pk R Y : ℕ} (hY : Y < twoM) :
    msYMask numR twoM (mkAnonMS numR twoM twoN pk R Y) = Y := by
  unfold msYMask mkAnonMS
  have hsub : numR + (pk * twoN + R) * twoM + Y - numR = (pk * twoN + R) * twoM + Y := by omega
  rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hY]

theorem ms_decode_bounds {numR twoM twoN idx : ℕ} (hM : 0 < twoM) (hN : 0 < twoN)
    (hge : numR ≤ idx) (hlt : idx < numMS numR twoM twoN) :
    msParKind numR twoM twoN idx < numR + twoM ∧
    msRMask numR twoM twoN idx < twoN ∧
    msYMask numR twoM idx < twoM := by
  unfold msParKind msRMask msYMask numMS at *
  have hpos : 0 < twoN * twoM := Nat.mul_pos hN hM
  have h1 : idx - numR < (twoN * twoM) * (numR + twoM) := by
    have hlt' : idx - numR < (numR + twoM) * twoN * twoM := by omega
    rw [Nat.mul_assoc, Nat.mul_comm (numR + twoM)] at hlt'
    exact hlt'
  have h2 : (idx - numR) % (twoN * twoM) < twoM * twoN :=
    lt_of_lt_of_eq (Nat.mod_lt (idx - numR) hpos) (Nat.mul_comm twoN twoM)
  exact ⟨Nat.div_lt_of_lt_mul h1, Nat.div_lt_of_lt_mul h2, Nat.mod_lt _ hM⟩

/-- Underlying `SatNode` index `< U` for a parent-kind `pk < numR + twoM`. -/
@[expose] def msParU (kO : ℕ) (roots : List ℕ) (pk : ℕ) : ℕ :=
  if pk < roots.length then roots.getD pk 0 else kO + (pk - roots.length)

/-- Underlying `SatNode` index `< U` for a Markov-state index `idx < numMS`. -/
@[expose] def msNodeU (kO twoM : ℕ) (roots : List ℕ) (idx : ℕ) : ℕ :=
  if idx < roots.length then roots.getD idx 0 else kO + msYMask roots.length twoM idx

/-- Noncomputable decoding of a Markov-state index `idx < numMS` to `MState`. -/
@[expose] noncomputable def decodeMS {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (idx : ℕ) : MState T' s OList.toFinset :=
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  if hlt : idx < roots.length then
    .root (decodeRoot hwf hnodup hsO hnomO hPm hPn idx hlt)
  else
    let pk := msParKind roots.length twoM twoN idx
    let R := msRMask roots.length twoM twoN idx
    let Y := msYMask roots.length twoM idx
    let p : SatNode T'.concepts.length :=
      if hpk : pk < roots.length then
        (decodeRoot hwf hnodup hsO hnomO hPm hPn pk hpk).rep
      else
        .anon (maskToFinset T'.concepts.length (pk - roots.length))
    .anon p (maskToFinset T'.roles.length R) (maskToFinset T'.concepts.length Y)

theorem msNodeU_lt {kO m P : ℕ} {st : List Bool} {idx : ℕ} (hPm : 2 ^ m ≤ P) :
    let U := satU kO m P
    let roots := canonRootsB U st
    let twoM := satTwoM m P
    msNodeU kO twoM roots idx < U := by
  dsimp only [msNodeU, satU_def, satTwoM_def]
  split_ifs with hlt
  · exact canonRootsB_getD_lt hlt
  · have htwoM : min P (2 ^ m) = 2 ^ m := min_eq_right hPm
    have hpos : 0 < min P (2 ^ m) := by rw [htwoM]; exact Nat.pos_of_ne_zero (by positivity)
    have : msYMask (canonRootsB (kO + min P (2 ^ m)) st).length (min P (2 ^ m)) idx <
        min P (2 ^ m) := Nat.mod_lt _ hpos
    omega

theorem msParU_lt {kO m P : ℕ} {st : List Bool} {pk : ℕ}
    (hpk : pk < (canonRootsB (satU kO m P) st).length + satTwoM m P) :
    msParU kO (canonRootsB (satU kO m P) st) pk < satU kO m P := by
  dsimp only [msParU, satU_def] at hpk ⊢
  split_ifs with hlt
  · exact canonRootsB_getD_lt hlt
  · omega

theorem decodeMS_node_nodeEq {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P) (idx : ℕ) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let twoM := satTwoM T'.concepts.length P
    NodeEq T' s OList.toFinset
      (decodeSatNode OList T'.concepts.length (msNodeU OList.length twoM roots idx))
      (decodeMS hwf hnodup hsO hnomO hPm hPn idx).node := by
  by_cases hlt :
      idx < (canonRootsB (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)).length
  · dsimp only [decodeMS, msNodeU]
    simp only [hlt, ↓reduceDIte, ↓reduceIte, MState.node_eq1]
    exact decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hlt
  · dsimp only [decodeMS, msNodeU]
    simp only [hlt, ↓reduceDIte, ↓reduceIte, MState.node_eq2, decodeSatNode_def]
    have hge : ¬ (OList.length + msYMask
        (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P)).length
        (satTwoM T'.concepts.length P) idx < OList.length) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
    exact nodeEq_refl _ _ _ _

/-- Bit-level subset check on `k`-bit masks: every bit `i < k` set in `a` is set in `b`. -/
@[expose] def maskSub (k a b : ℕ) : Bool :=
  (List.range k).all fun i => !maskBit a i || maskBit b i

theorem maskSub_iff_subset {k a b : ℕ} :
    maskSub k a b = true ↔ maskToFinset k a ⊆ maskToFinset k b := by
  unfold maskSub
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Finset.subset_iff, mem_maskToFinset, maskBit_eq_testBit]
  constructor
  · intro h ⟨i, hi⟩ ha
    rcases h i hi with hfa | htb
    · rw [ha] at hfa; cases hfa
    · exact htb
  · intro h i hi
    cases ha : a.testBit i
    · exact Or.inl rfl
    · exact Or.inr (h (x := ⟨i, hi⟩) ha)

/-- Bit-vector check for `IsMaxChild` at node index `u`, role mask `R`, concept mask `Y`. -/
@[expose] def isMaxChildB (kO m n P : ℕ) (st : List Bool) (u R Y : ℕ) : Bool :=
  let twoM := satTwoM m P
  let twoN := satTwoN n P
  let U := satU kO m P
  satGetRls U m n st R u (kO + Y) &&
  !satGetNam U st (kO + Y) &&
  (List.range twoN).all fun R' =>
    (List.range twoM).all fun Y' =>
      if satGetRls U m n st R' u (kO + Y') && maskSub n R R' && maskSub m Y Y' then
        (R' == R) && (Y' == Y)
      else true

/-- Bit-vector check for `NotBlockedByNamed` at node index `u`, role mask `R`, concept mask `Y`. -/
@[expose] def notBlockedByNamedB (T' : HornALCHOIQTBox) (kO P : ℕ) (st : List Bool)
    (u R Y : ℕ) : Bool :=
  let m := T'.concepts.length
  let U := satU kO m P
  T'.axioms.all fun ax =>
    match ax with
    | .func c r d =>
      match T'.concepts.idxOf? c, T'.roles.idxOf? r, T'.concepts.idxOf? d with
      | some ic, some jr, some id =>
        if satGetCon U st ic u && maskBit R jr && satGetCon U st id (kO + Y) then
          (List.range U).all fun v =>
            !(satGetRol U m st jr u v && satGetCon U st id v && satGetNam U st v)
        else true
      | _, _, _ => true
    | _ => true

/-- Bit-vector check for `NotBlockedByParent` at parent `pu`, `Rpar`, node `u`, `R`, `Y`. -/
@[expose] def notBlockedByParentB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (pu Rpar u R Y : ℕ) : Bool :=
  let m := T'.concepts.length
  let U := satU kO m P
  T'.axioms.all fun ax =>
    match ax with
    | .func c r d =>
      match T'.concepts.idxOf? c, T'.roles.idxOf? r, T'.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        !(satGetCon U st ic u && maskBit Rpar invJr && satGetCon U st id pu &&
          maskBit R jr && satGetCon U st id (kO + Y))
      | _, _, _ => true
    | _ => true

/-- Bit-vector check for a single Markov transition `idx₁ → idx₂`. -/
@[expose] def mStepB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (idx₁ idx₂ : ℕ) : Bool :=
  let m := T'.concepts.length
  let n := T'.roles.length
  let twoM := satTwoM m P
  let twoN := satTwoN n P
  let numR := roots.length
  if idx₂ < numR then false
  else
    let pk₂ := msParKind numR twoM twoN idx₂
    let R₂ := msRMask numR twoM twoN idx₂
    let Y₂ := msYMask numR twoM idx₂
    if idx₁ < numR then
      let u₁ := roots.getD idx₁ 0
      (pk₂ == idx₁) && isMaxChildB kO m n P st u₁ R₂ Y₂ &&
        notBlockedByNamedB T' kO P st u₁ R₂ Y₂
    else
      let pk₁ := msParKind numR twoM twoN idx₁
      let R₁ := msRMask numR twoM twoN idx₁
      let Y₁ := msYMask numR twoM idx₁
      let u₁ := kO + Y₁
      (pk₂ == numR + Y₁) && isMaxChildB kO m n P st u₁ R₂ Y₂ &&
        notBlockedByNamedB T' kO P st u₁ R₂ Y₂ &&
        notBlockedByParentB T' kO P invTbl st (msParU kO roots pk₁) R₁ u₁ R₂ Y₂

private theorem anonIdx_spec (OList : List ℕ) {m P Y : ℕ}
    (hPm : 2 ^ m ≤ P) (hY : Y < 2 ^ m) :
    OList.length + Y < satU OList.length m P ∧
      decodeSatNode OList m (OList.length + Y) = .anon (maskToFinset m Y) := by
  refine ⟨?_, by simp [decodeSatNode_def]⟩
  change OList.length + Y < OList.length + satTwoM m P
  rw [show satTwoM m P = 2 ^ m from min_eq_right hPm]
  exact Nat.add_lt_add_left hY _

theorem isMaxChildB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {u R Y : ℕ} (hu : u < satU OList.length T'.concepts.length P)
    (hR : R < 2 ^ T'.roles.length) (hY : Y < 2 ^ T'.concepts.length) :
    isMaxChildB OList.length T'.concepts.length T'.roles.length P (satClosureB T' s OList P)
        u R Y = true ↔
      IsMaxChild T' s OList.toFinset (decodeSatNode OList T'.concepts.length u)
        (maskToFinset T'.roles.length R) (maskToFinset T'.concepts.length Y) := by
  let m := T'.concepts.length; let n := T'.roles.length
  let U := satU OList.length m P; let st := satClosureB T' s OList P
  have htwoM : satTwoM m P = 2 ^ m := min_eq_right hPm
  have htwoN : satTwoN n P = 2 ^ n := min_eq_right hPn
  obtain ⟨hkY_lt, hdecY⟩ := anonIdx_spec OList hPm hY
  dsimp only [isMaxChildB, IsMaxChild_def]
  rw [htwoM, htwoN]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  rw [satClosureB_iff_roles hwf hnodup hsO hnomO hPm hPn hR hu hkY_lt, hdecY,
    Bool.eq_false_iff, ne_eq, satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hkY_lt, hdecY,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hall R' Y' hR' hsubR hsubY
    have h1 := hall (finsetToMask R') (finsetToMask_lt R') (finsetToMask Y') (finsetToMask_lt Y')
    have hkY'_lt : OList.length + finsetToMask Y' < U := by
      change OList.length + finsetToMask Y' < OList.length + satTwoM m P
      rw [htwoM]; exact Nat.add_lt_add_left (finsetToMask_lt Y') _
    have hdecY' : decodeSatNode OList m (OList.length + finsetToMask Y') = .anon Y' := by
      simp [decodeSatNode_def, maskToFinset_finsetToMask]
    have hcond1 :
        satGetRls U m n st (finsetToMask R') u (OList.length + finsetToMask Y') = true := by
      rw [satClosureB_iff_roles hwf hnodup hsO hnomO hPm hPn (finsetToMask_lt R') hu hkY'_lt,
        maskToFinset_finsetToMask, hdecY']
      exact hR'
    have hcond2 : maskSub n R (finsetToMask R') = true := by
      rw [maskSub_iff_subset]; rwa [maskToFinset_finsetToMask]
    have hcond3 : maskSub m Y (finsetToMask Y') = true := by
      rw [maskSub_iff_subset]; rwa [maskToFinset_finsetToMask]
    dsimp only [U, st, m, n] at hcond1 hcond2 hcond3
    simp only [hcond1, hcond2, hcond3, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨by rw [← maskToFinset_finsetToMask R', h1.1],
      by rw [← maskToFinset_finsetToMask Y', h1.2]⟩
  · intro hall R' hR' Y' hY'
    split_ifs with hcond
    · have hkY'_lt : OList.length + Y' < U := by
        change OList.length + Y' < OList.length + satTwoM m P
        rw [htwoM]; exact Nat.add_lt_add_left hY' _
      have hdecY' : decodeSatNode OList m (OList.length + Y') = .anon (maskToFinset m Y') := by
        simp [decodeSatNode_def]
      have hfact := (satClosureB_iff_roles hwf hnodup hsO hnomO hPm hPn hR' hu hkY'_lt).mp
        hcond.1.1
      rw [hdecY'] at hfact
      have ⟨hReq, hYeq⟩ := hall _ _ hfact (maskSub_iff_subset.mp hcond.1.2)
        (maskSub_iff_subset.mp hcond.2)
      have h1 : R' = R := by
        rw [← finsetToMask_maskToFinset hR', ← finsetToMask_maskToFinset hR, hReq]
      have h2 : Y' = Y := by
        rw [← finsetToMask_maskToFinset hY', ← finsetToMask_maskToFinset hY, hYeq]
      simp [h1, h2]
    · rfl

theorem notBlockedByNamedB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {u R Y : ℕ} (hu : u < satU OList.length T'.concepts.length P)
    (hY : Y < 2 ^ T'.concepts.length) :
    notBlockedByNamedB T' OList.length P (satClosureB T' s OList P) u R Y = true ↔
      NotBlockedByNamed T' s OList.toFinset (decodeSatNode OList T'.concepts.length u)
        (maskToFinset T'.roles.length R) (maskToFinset T'.concepts.length Y) := by
  let m := T'.concepts.length; let U := satU OList.length m P; let st := satClosureB T' s OList P
  have htwoM : satTwoM m P = 2 ^ m := min_eq_right hPm
  obtain ⟨hkY_lt, hdecY⟩ := anonIdx_spec OList hPm hY
  dsimp only [notBlockedByNamedB, NotBlockedByNamed_def]
  simp only [List.all_eq_true]
  constructor
  · intro hall c r d ic jr id v hax hc hr hd hcu hjr hdY hrol hdv hnv
    have h1 := hall (.func c r d) hax
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hc⟩
    have hjr_idx := rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨id.2, hd⟩
    simp only [hic, hjr_idx, hid] at h1
    have hc1 : satGetCon U st ic.1 u = true :=
      (satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hu).mpr hcu
    have hc2 : maskBit R jr.1 = true := by
      rw [maskBit_eq_testBit]; exact mem_maskToFinset.mp hjr
    have hc3 : satGetCon U st id.1 (OList.length + Y) = true := by
      rw [satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hkY_lt, hdecY]; exact hdY
    dsimp only [U, st, m] at hc1 hc3
    simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.and_eq_false_iff] at h1
    have hvO : SatNodeInO OList v := (satClosureB_complete hwf hsO hnomO hPm hPn hnv).1
    have hv_lt : encodeSatNode OList v < U := encodeSatNode_lt hPm hvO
    have hdec_v := decodeSatNode_encodeSatNode hvO
    have hno := h1 (encodeSatNode OList v) hv_lt
    have hr1 : satGetRol U m st jr.1 u (encodeSatNode OList v) = true := by
      rw [satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hu hv_lt, hdec_v]; exact hrol
    have hr2 : satGetCon U st id.1 (encodeSatNode OList v) = true := by
      rw [satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hv_lt, hdec_v]; exact hdv
    have hr3 : satGetNam U st (encodeSatNode OList v) = true := by
      rw [satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hv_lt, hdec_v]; exact hnv
    dsimp only [U, st, m] at hr1 hr2 hr3
    simp [hr1, hr2, hr3] at hno
  · intro h ax hax
    cases ax with
    | func c r d =>
      dsimp only
      cases hic : T'.concepts.idxOf? c with
      | none => rfl
      | some ic =>
        cases hjr : T'.roles.idxOf? r with
        | none => rfl
        | some jr =>
          cases hid : T'.concepts.idxOf? d with
          | none => rfl
          | some id =>
            obtain ⟨hic_lt, hc'⟩ := cIdx_eq_some_iff_idxOf?.mpr hic
            obtain ⟨hjr_lt, hr'⟩ := rIdx_eq_some_iff_idxOf?.mpr hjr
            obtain ⟨hid_lt, hd'⟩ := cIdx_eq_some_iff_idxOf?.mpr hid
            dsimp only
            split_ifs with hcond
            · simp only [Bool.and_eq_true] at hcond
              simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
              intro v hv
              by_contra hbad
              have hbad' : (satGetRol U m st jr u v && satGetCon U st id v &&
                  satGetNam U st v) = true := Bool.eq_true_of_not_eq_false hbad
              simp only [Bool.and_eq_true] at hbad'
              exact h c r d ⟨ic, hic_lt⟩ ⟨jr, hjr_lt⟩ ⟨id, hid_lt⟩ (decodeSatNode OList m v)
                hax hc' hr' hd'
                ((satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hu).mp hcond.1.1)
                (mem_maskToFinset.mpr (by rw [← maskBit_eq_testBit]; exact hcond.1.2))
                (by
                  rw [← hdecY]
                  exact (satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hkY_lt).mp hcond.2)
                ((satClosureB_iff_role hwf hnodup hsO hnomO hPm hPn hu hv).mp hbad'.1.1)
                ((satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hv).mp hbad'.1.2)
                ((satClosureB_iff_named hwf hnodup hsO hnomO hPm hPn hv).mp hbad'.2)
            · rfl
    | _ => rfl

theorem notBlockedByParentB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {pu Rpar u R Y : ℕ} (hpu : pu < satU OList.length T'.concepts.length P)
    (hu : u < satU OList.length T'.concepts.length P) (hY : Y < 2 ^ T'.concepts.length) :
    notBlockedByParentB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
        pu Rpar u R Y = true ↔
      NotBlockedByParent T' s OList.toFinset
        (decodeSatNode OList T'.concepts.length pu) (maskToFinset T'.roles.length Rpar)
        (decodeSatNode OList T'.concepts.length u) (maskToFinset T'.roles.length R)
        (maskToFinset T'.concepts.length Y) := by
  let m := T'.concepts.length; let U := satU OList.length m P; let st := satClosureB T' s OList P
  have htwoM : satTwoM m P = 2 ^ m := min_eq_right hPm
  obtain ⟨hkY_lt, hdecY⟩ := anonIdx_spec OList hPm hY
  dsimp only [notBlockedByParentB, NotBlockedByParent_def]
  simp only [List.all_eq_true]
  constructor
  · intro hall c r d ic jr id hax hc hr hd hcu hinv hdp hjr hdY
    have h1 := hall (.func c r d) hax
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hc⟩
    have hjr_idx := rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨id.2, hd⟩
    simp only [hic, hjr_idx, hid, Bool.not_eq_true'] at h1
    have hc1 : satGetCon U st ic.1 u = true :=
      (satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hu).mpr hcu
    have hc2 : maskBit Rpar ((satInvTbl T').getD jr.1 0) = true := by
      rw [satInvTbl_getD T' jr, maskBit_eq_testBit]; exact mem_maskToFinset.mp hinv
    have hc3 : satGetCon U st id.1 pu = true :=
      (satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hpu).mpr hdp
    have hc4 : maskBit R jr.1 = true := by
      rw [maskBit_eq_testBit]; exact mem_maskToFinset.mp hjr
    have hc5 : satGetCon U st id.1 (OList.length + Y) = true := by
      rw [satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hkY_lt, hdecY]; exact hdY
    dsimp only [U, st, m] at hc1 hc3 hc5
    rw [List.getD_eq_getElem?_getD] at hc2
    simp [hc1, hc2, hc3, hc4, hc5] at h1
  · intro h ax hax
    cases ax with
    | func c r d =>
      dsimp only
      cases hic : T'.concepts.idxOf? c with
      | none => rfl
      | some ic =>
        cases hjr : T'.roles.idxOf? r with
        | none => rfl
        | some jr =>
          cases hid : T'.concepts.idxOf? d with
          | none => rfl
          | some id =>
            obtain ⟨hic_lt, hc'⟩ := cIdx_eq_some_iff_idxOf?.mpr hic
            obtain ⟨hjr_lt, hr'⟩ := rIdx_eq_some_iff_idxOf?.mpr hjr
            obtain ⟨hid_lt, hd'⟩ := cIdx_eq_some_iff_idxOf?.mpr hid
            dsimp only
            rw [Bool.not_eq_true']
            by_contra hbad
            have hbad' : (satGetCon U st ic u &&
                maskBit Rpar ((satInvTbl T').getD jr 0) &&
                satGetCon U st id pu &&
                maskBit R jr &&
                satGetCon U st id (OList.length + Y)) = true :=
              Bool.eq_true_of_not_eq_false hbad
            simp only [Bool.and_eq_true] at hbad'
            exact h c r d ⟨ic, hic_lt⟩ ⟨jr, hjr_lt⟩ ⟨id, hid_lt⟩ hax hc' hr' hd'
              ((satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hu).mp hbad'.1.1.1.1)
              (mem_maskToFinset.mpr (by
                rw [← maskBit_eq_testBit, ← satInvTbl_getD T' ⟨jr, hjr_lt⟩]; exact hbad'.1.1.1.2))
              ((satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hpu).mp hbad'.1.1.2)
              (mem_maskToFinset.mpr (by rw [← maskBit_eq_testBit]; exact hbad'.1.2))
              (by
                rw [← hdecY]
                exact (satClosureB_iff_concept hwf hnodup hsO hnomO hPm hPn hkY_lt).mp hbad'.2)
    | _ => rfl

theorem mStepB_sound {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {idx₁ idx₂ : ℕ}
    (h1 : idx₁ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    (h2 : idx₂ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    (hst : mStepB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
      (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))
      idx₁ idx₂ = true) :
    MStep T' s OList.toFinset
      (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁)
      (decodeMS hwf hnodup hsO hnomO hPm hPn idx₂) := by
  let m := T'.concepts.length; let n := T'.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P
  let U := satU OList.length m P; let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  have htwoM : twoM = 2 ^ m := min_eq_right hPm
  have htwoN : twoN = 2 ^ n := min_eq_right hPn
  have hMpos : 0 < twoM := by rw [htwoM]; exact Nat.pos_of_ne_zero (by positivity)
  have hNpos : 0 < twoN := by rw [htwoN]; exact Nat.pos_of_ne_zero (by positivity)
  by_cases h2r : idx₂ < (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length
  · unfold mStepB at hst; dsimp only at hst; simp only [h2r, ↓reduceIte] at hst; cases hst
  · by_cases h1r : idx₁ < (canonRootsB (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)).length
    · unfold mStepB at hst; dsimp only at hst
      simp only [h2r, h1r, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hst
      have h2ge : roots.length ≤ idx₂ := Nat.le_of_not_lt h2r
      obtain ⟨_, hR2, hY2⟩ := ms_decode_bounds hMpos hNpos h2ge h2
      have hR2' : msRMask roots.length twoM twoN idx₂ < 2 ^ n := lt_of_lt_of_eq hR2 htwoN
      have hY2' : msYMask roots.length twoM idx₂ < 2 ^ m := lt_of_lt_of_eq hY2 htwoM
      have hu1 : roots.getD idx₁ 0 < U := canonRootsB_getD_lt h1r
      have heq1 := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn h1r
      have hmax := (isMaxChild_nodeEq heq1).mp
        ((isMaxChildB_iff hwf hnodup hsO hnomO hPm hPn hu1 hR2' hY2').mp hst.1.2)
      have hnbn := (notBlockedByNamed_nodeEq heq1).mp
        ((notBlockedByNamedB_iff hwf hnodup hsO hnomO hPm hPn hu1 hY2').mp hst.2)
      unfold decodeMS; dsimp only
      simp only [h1r, h2r, ↓reduceDIte, MStep_eq1]
      refine ⟨?_, hmax, hnbn⟩
      split_ifs with hpk
      · congr 1; simp only [hst.1.1]
      · exact absurd (hst.1.1 ▸ h1r) hpk
    · unfold mStepB at hst; dsimp only at hst
      simp only [h2r, h1r, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hst
      have h1ge : roots.length ≤ idx₁ := Nat.le_of_not_lt h1r
      have h2ge : roots.length ≤ idx₂ := Nat.le_of_not_lt h2r
      obtain ⟨hpk1, _hR1, hY1⟩ := ms_decode_bounds hMpos hNpos h1ge h1
      obtain ⟨_, hR2, hY2⟩ := ms_decode_bounds hMpos hNpos h2ge h2
      have hR2' : msRMask roots.length twoM twoN idx₂ < 2 ^ n := lt_of_lt_of_eq hR2 htwoN
      have hY2' : msYMask roots.length twoM idx₂ < 2 ^ m := lt_of_lt_of_eq hY2 htwoM
      have hu1 : OList.length + msYMask roots.length twoM idx₁ < U := by
        change OList.length + msYMask roots.length twoM idx₁ < OList.length + satTwoM m P
        exact Nat.add_lt_add_left hY1 _
      have hpu1 : msParU OList.length roots (msParKind roots.length twoM twoN idx₁) < U :=
        msParU_lt hpk1
      have hdec_u1 : decodeSatNode OList m (OList.length + msYMask roots.length twoM idx₁) =
          .anon (maskToFinset m (msYMask roots.length twoM idx₁)) := by simp [decodeSatNode_def]
      have hmax := (isMaxChildB_iff hwf hnodup hsO hnomO hPm hPn hu1 hR2' hY2').mp hst.1.1.2
      rw [hdec_u1] at hmax
      have hnbn := (notBlockedByNamedB_iff hwf hnodup hsO hnomO hPm hPn hu1 hY2').mp hst.1.2
      rw [hdec_u1] at hnbn
      have hnbp := (notBlockedByParentB_iff hwf hnodup hsO hnomO hPm hPn hpu1 hu1 hY2').mp hst.2
      rw [hdec_u1] at hnbp
      unfold decodeMS; dsimp only
      simp only [h1r, h2r, ↓reduceDIte, MStep_eq2]
      refine ⟨?_, hmax, hnbn, ?_⟩
      · split_ifs with hpk2
        · exfalso; have := hst.1.1.1; omega
        · rw [hst.1.1.1, Nat.add_sub_cancel_left]
      · split_ifs with hpk1'
        · have heq_p := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hpk1'
          have hpu_eq : msParU OList.length roots (msParKind roots.length twoM twoN idx₁) =
              roots.getD (msParKind roots.length twoM twoN idx₁) 0 := by
            dsimp only [msParU, roots, U, st, m, n, twoM, twoN]; simp only [hpk1', ↓reduceIte]
          rw [hpu_eq] at hnbp
          exact (notBlockedByParent_nodeEq heq_p).mp hnbp
        · have hpu_eq : decodeSatNode OList m
              (msParU OList.length roots (msParKind roots.length twoM twoN idx₁)) =
              .anon (maskToFinset m (msParKind roots.length twoM twoN idx₁ - roots.length)) := by
            dsimp only [msParU, roots, U, st, m, n, twoM, twoN]
            simp only [hpk1', ↓reduceIte, decodeSatNode_def, Nat.not_lt.mpr (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          rwa [hpu_eq] at hnbp

theorem mStepB_complete {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {idx₁ : ℕ}
    (h1 : idx₁ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    {m₂ : MState T' s OList.toFinset}
    (hst : MStep T' s OList.toFinset (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) m₂) :
    ∃ idx₂ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P),
      decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ = m₂ ∧
      mStepB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
        (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))
        idx₁ idx₂ = true := by
  let m := T'.concepts.length; let n := T'.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P
  let U := satU OList.length m P; let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  have htwoM : twoM = 2 ^ m := min_eq_right hPm
  have htwoN : twoN = 2 ^ n := min_eq_right hPn
  have hMpos : 0 < twoM := by rw [htwoM]; exact Nat.pos_of_ne_zero (by positivity)
  have hNpos : 0 < twoN := by rw [htwoN]; exact Nat.pos_of_ne_zero (by positivity)
  cases m₂ with
  | root q =>
    unfold decodeMS at hst; dsimp only at hst; split_ifs at hst <;> simp [MStep_eq3] at hst
  | anon p₂ R₂ Y₂ =>
    have hR2_lt : finsetToMask R₂ < twoN := by rw [htwoN]; exact finsetToMask_lt R₂
    have hY2_lt : finsetToMask Y₂ < twoM := by rw [htwoM]; exact finsetToMask_lt Y₂
    by_cases h1r : idx₁ < (canonRootsB (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)).length
    · unfold decodeMS at hst; dsimp only at hst; simp only [h1r, ↓reduceDIte, MStep_eq1] at hst
      obtain ⟨rfl, hmax, hnbn⟩ := hst
      let idx₂ := mkAnonMS roots.length twoM twoN idx₁ (finsetToMask R₂) (finsetToMask Y₂)
      have h2lt : idx₂ < numMS roots.length twoM twoN :=
        mkAnonMS_lt (by dsimp only [roots, U, st, m]; omega) hR2_lt hY2_lt
      have h2ge : ¬ (idx₂ < roots.length) := by unfold idx₂ mkAnonMS; omega
      have hpk2 := msParKind_mkAnonMS (numR := roots.length) hR2_lt hY2_lt (pk := idx₁)
      have hRm2 := msRMask_mkAnonMS (numR := roots.length) hR2_lt hY2_lt (pk := idx₁)
      have hYm2 := msYMask_mkAnonMS (numR := roots.length) (twoN := twoN) hY2_lt
        (pk := idx₁) (R := finsetToMask R₂)
      refine ⟨idx₂, h2lt, ?_, ?_⟩
      · unfold decodeMS
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN]
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN] at h2ge hpk2 hRm2 hYm2
        simp only [h2ge, ↓reduceDIte, hpk2, h1r, hRm2, hYm2, maskToFinset_finsetToMask]
      · unfold mStepB
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN]
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN] at h2ge hpk2 hRm2 hYm2
        simp only [h2ge, h1r, ↓reduceIte, hpk2, hRm2, hYm2, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true]
        have hu1 := canonRootsB_getD_lt h1r
        have heq1 := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn h1r
        refine ⟨(isMaxChildB_iff hwf hnodup hsO hnomO hPm hPn hu1 (finsetToMask_lt R₂)
            (finsetToMask_lt Y₂)).mpr ?_,
          (notBlockedByNamedB_iff hwf hnodup hsO hnomO hPm hPn hu1 (finsetToMask_lt Y₂)).mpr ?_⟩
        · rw [maskToFinset_finsetToMask, maskToFinset_finsetToMask]
          exact (isMaxChild_nodeEq heq1).mpr hmax
        · rw [maskToFinset_finsetToMask, maskToFinset_finsetToMask]
          exact (notBlockedByNamed_nodeEq heq1).mpr hnbn
    · unfold decodeMS at hst; dsimp only at hst; simp only [h1r, ↓reduceDIte, MStep_eq2] at hst
      obtain ⟨rfl, hmax, hnbn, hnbp⟩ := hst
      have h1ge : roots.length ≤ idx₁ := Nat.le_of_not_lt h1r
      obtain ⟨hpk1, hR1, hY1⟩ := ms_decode_bounds hMpos hNpos h1ge h1
      let Y₁ := msYMask roots.length twoM idx₁
      let idx₂ := mkAnonMS roots.length twoM twoN (roots.length + Y₁)
        (finsetToMask R₂) (finsetToMask Y₂)
      have h2lt : idx₂ < numMS roots.length twoM twoN :=
        mkAnonMS_lt (by omega) hR2_lt hY2_lt
      have h2ge : ¬ (idx₂ < roots.length) := by unfold idx₂ mkAnonMS; omega
      have hpk2 := msParKind_mkAnonMS (numR := roots.length) hR2_lt hY2_lt
        (pk := roots.length + Y₁)
      have hRm2 := msRMask_mkAnonMS (numR := roots.length) hR2_lt hY2_lt
        (pk := roots.length + Y₁)
      have hYm2 := msYMask_mkAnonMS (numR := roots.length) (twoN := twoN) hY2_lt
        (pk := roots.length + Y₁) (R := finsetToMask R₂)
      refine ⟨idx₂, h2lt, ?_, ?_⟩
      · unfold decodeMS
        have hnotlt : ¬ (roots.length + Y₁ < roots.length) := by omega
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN, Y₁]
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN, Y₁] at h2ge hpk2 hRm2 hYm2 hnotlt
        simp only [h2ge, ↓reduceDIte, hpk2, hnotlt, Nat.add_sub_cancel_left, hRm2, hYm2,
          maskToFinset_finsetToMask]
      · unfold mStepB
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN, Y₁]
        dsimp only [idx₂, roots, U, st, m, n, twoM, twoN, Y₁] at h2ge hpk2 hRm2 hYm2
        simp only [h2ge, h1r, ↓reduceIte, hpk2, hRm2, hYm2, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true]
        have hu1 : OList.length + Y₁ < U := by
          change OList.length + Y₁ < OList.length + satTwoM m P
          exact Nat.add_lt_add_left hY1 _
        have hpu1 : msParU OList.length roots (msParKind roots.length twoM twoN idx₁) < U :=
          msParU_lt hpk1
        have hdec_u1 : decodeSatNode OList m (OList.length + Y₁) = .anon (maskToFinset m Y₁) := by
          simp [decodeSatNode_def]
        refine ⟨⟨(isMaxChildB_iff hwf hnodup hsO hnomO hPm hPn hu1 (finsetToMask_lt R₂)
              (finsetToMask_lt Y₂)).mpr (by
                rw [hdec_u1, maskToFinset_finsetToMask, maskToFinset_finsetToMask]; exact hmax),
            (notBlockedByNamedB_iff hwf hnodup hsO hnomO hPm hPn hu1 (finsetToMask_lt Y₂)).mpr (by
              rw [hdec_u1, maskToFinset_finsetToMask, maskToFinset_finsetToMask]; exact hnbn)⟩,
          (notBlockedByParentB_iff hwf hnodup hsO hnomO hPm hPn hpu1 hu1
            (finsetToMask_lt Y₂)).mpr ?_⟩
        rw [hdec_u1, maskToFinset_finsetToMask, maskToFinset_finsetToMask]
        split_ifs at hnbp with hpk1'
        · have heq_p := decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hpk1'
          have hpu_eq : msParU OList.length roots (msParKind roots.length twoM twoN idx₁) =
              roots.getD (msParKind roots.length twoM twoN idx₁) 0 := by
            dsimp only [msParU, roots, U, st, m, n, twoM, twoN]; simp only [hpk1', ↓reduceIte]
          rw [hpu_eq]
          exact (notBlockedByParent_nodeEq heq_p).mpr hnbp
        · have hpu_eq : decodeSatNode OList m
              (msParU OList.length roots (msParKind roots.length twoM twoN idx₁)) =
              .anon (maskToFinset m (msParKind roots.length twoM twoN idx₁ - roots.length)) := by
            dsimp only [msParU, roots, U, st, m, n, twoM, twoN]
            simp only [hpk1', ↓reduceIte, decodeSatNode_def, Nat.not_lt.mpr (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          rwa [hpu_eq]

/-- Bit-vector fixpoint computing `ReachableMState`. -/
@[expose] def reachMSB (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) : List Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  boolFixpoint M fun cur =>
    (List.range M).map fun idx =>
      decide (idx < numR) ||
      (List.range M).any fun prev => cur.getD prev false && mStepB T' kO P invTbl st roots prev idx

theorem reachMSB_sound {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    ∀ idx < M, (reachMSB T' OList.length P (satInvTbl T') st roots).getD idx false = true →
      ReachableMState T' s OList.toFinset (decodeMS hwf hnodup hsO hnomO hPm hPn idx) := by
  intro U st roots M
  refine boolFixpoint_sound (V := M) (P := fun idx =>
    ReachableMState T' s OList.toFinset (decodeMS hwf hnodup hsO hnomO hPm hPn idx)) ?_
  intro cur _hlen hcur idx hidx hstep
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
    Option.getD_some] at hstep
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at hstep
  rcases hstep with hr | ⟨prev, hprev, hc, hmst⟩
  · unfold decodeMS; dsimp only; dsimp only [roots, U, st] at hr
    simp only [hr, ↓reduceDIte]; exact ReachableMState.root _
  · exact ReachableMState.step (hcur prev hprev hc)
      (mStepB_sound hwf hnodup hsO hnomO hPm hPn hprev hidx hmst)

theorem reachMSB_complete {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {ms : MState T' s OList.toFinset} (h : ReachableMState T' s OList.toFinset ms) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    ∃ idx < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx = ms ∧
      (reachMSB T' OList.length P (satInvTbl T') st roots).getD idx false = true := by
  intro U st roots M
  induction h with
  | root q =>
    obtain ⟨r, hr, hdec⟩ := decodeRoot_surjective hwf hnodup hsO hnomO hPm hPn q
    have hrM : r < M := by dsimp only [M, numMS, roots, U, st]; omega
    refine ⟨r, hrM, by unfold decodeMS; dsimp only; simp only [hr, ↓reduceDIte, hdec],
      boolFixpoint_closed hrM ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrM, Option.map_some,
      Option.getD_some]
    dsimp only [roots, U, st]
    simp [hr]
  | step _ hst ih =>
    obtain ⟨idx₁, h1M, hdec1, hr1⟩ := ih
    rw [← hdec1] at hst
    obtain ⟨idx₂, h2M, hdec2, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn h1M hst
    refine ⟨idx₂, h2M, hdec2, boolFixpoint_closed h2M ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2M, Option.map_some,
      Option.getD_some]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact Or.inr ⟨idx₁, h1M, hr1, hmst⟩

theorem canonRootsB_def (U : ℕ) (st : List Bool) :
    canonRootsB U st = (
  (List.range U).filter fun u =>
    satGetNam U st u && !(List.range u).any fun v => satGetNam U st v && satGetEq U st v u
) := rfl

theorem decodeMS_def {T' : HornALCHOIQTBox} (hwf : T'.WellFormed) {s : State} {OList : List ℕ}
    {P : ℕ} (hnodup : OList.Nodup) (hsO : s.adom ⊆ OList.toFinset)
    (hnomO : T'.nominals ⊆ OList.toFinset) (hPm : 2 ^ T'.concepts.length ≤ P)
    (hPn : 2 ^ T'.roles.length ≤ P) (idx : ℕ) :
    decodeMS hwf hnodup hsO hnomO hPm hPn idx = (
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  if hlt : idx < roots.length then
    .root (decodeRoot hwf hnodup hsO hnomO hPm hPn idx hlt)
  else
    let pk := msParKind roots.length twoM twoN idx
    let R := msRMask roots.length twoM twoN idx
    let Y := msYMask roots.length twoM idx
    let p : SatNode T'.concepts.length :=
      if hpk : pk < roots.length then
        (decodeRoot hwf hnodup hsO hnomO hPm hPn pk hpk).rep
      else
        .anon (maskToFinset T'.concepts.length (pk - roots.length))
    .anon p (maskToFinset T'.roles.length R) (maskToFinset T'.concepts.length Y)
) := rfl

theorem mStepB_def (T' : HornALCHOIQTBox) (kO P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (idx₁ idx₂ : ℕ) :
    mStepB T' kO P invTbl st roots idx₁ idx₂ = (
  let m := T'.concepts.length
  let n := T'.roles.length
  let twoM := satTwoM m P
  let twoN := satTwoN n P
  let numR := roots.length
  if idx₂ < numR then false
  else
    let pk₂ := msParKind numR twoM twoN idx₂
    let R₂ := msRMask numR twoM twoN idx₂
    let Y₂ := msYMask numR twoM idx₂
    if idx₁ < numR then
      let u₁ := roots.getD idx₁ 0
      (pk₂ == idx₁) && isMaxChildB kO m n P st u₁ R₂ Y₂ &&
        notBlockedByNamedB T' kO P st u₁ R₂ Y₂
    else
      let pk₁ := msParKind numR twoM twoN idx₁
      let R₁ := msRMask numR twoM twoN idx₁
      let Y₁ := msYMask numR twoM idx₁
      let u₁ := kO + Y₁
      (pk₂ == numR + Y₁) && isMaxChildB kO m n P st u₁ R₂ Y₂ &&
        notBlockedByNamedB T' kO P st u₁ R₂ Y₂ &&
        notBlockedByParentB T' kO P invTbl st (msParU kO roots pk₁) R₁ u₁ R₂ Y₂
) := rfl

theorem msNodeU_def (kO twoM : ℕ) (roots : List ℕ) (idx : ℕ) :
    msNodeU kO twoM roots idx = (
  if idx < roots.length then roots.getD idx 0 else kO + msYMask roots.length twoM idx
) := rfl

theorem msParU_def (kO : ℕ) (roots : List ℕ) (pk : ℕ) :
    msParU kO roots pk = (
  if pk < roots.length then roots.getD pk 0 else kO + (pk - roots.length)
) := rfl

theorem numMS_def (numR twoM twoN : ℕ) :
    numMS numR twoM twoN = numR + (numR + twoM) * twoN * twoM := rfl

theorem powCapP_eq1 (P b : ℕ) :
    powCapP P b 0 = min P 1 := rfl

theorem powCapP_eq2 (P b e : ℕ) :
    powCapP P b e.succ = min P (powCapP P b e * b) := rfl

theorem rootIdxOfInd_def (OList : List ℕ) (U : ℕ) (st : List Bool) (roots : List ℕ) (a : ℕ) :
    rootIdxOfInd OList U st roots a = (
  match OList.idxOf? a with
  | none => none
  | some ia =>
    (List.range roots.length).find? fun i =>
      let r := roots.getD i 0
      r == ia || satGetEq U st r ia
) := rfl

theorem vecDecode_def (P b len v : ℕ) :
    vecDecode P b len v = (
  (List.range len).map fun k => vecGet P b v k
) := rfl

end Papers.arxiv_2203_09361
