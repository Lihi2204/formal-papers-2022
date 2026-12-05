module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00782.Defs

/-!
# JSON Samples, HMIL Samples, and the Isomorphisms `φ` and `ψ`

Formalization of Section 2.1 (JSON samples, HMIL samples, HMIL compatibility, and the isomorphism
`φ : 𝒥 → ℋ`) and Section 3.1 (the isomorphism `ψ : ℋ → 𝒯` into Rooted Labeled Trees) of Šopík
and Strenáčik (`arXiv:2208.00782`).

## Main definitions

- `RawJsonSample`, `JsonSample`, `JsonHmilEquiv`, `HMILCompatJson`: JSON samples and their
  quotient under HMIL compatibility (treating JSON Arrays as unordered bags and JSON Objects as
  key-value dictionaries).
- `RawHmilSample`, `HmilSample`, `HmilEquiv`, `HMILSampleQuot`: HMIL data trees composed of
  `arrayNode`, `productNode`, and `bagNode` nodes, and their quotient modulo unordered bags and
  object key-entry ordering.
- `phi`, `phiEquiv`: the mapping `φ : 𝒥 → ℋ` and induced isomorphism on HMIL-compatible JSON
  samples.
- `psi`, `psiConcreteEquiv`, `psiEquiv`: the mapping `ψ : ℋ → 𝒯` and induced isomorphism into
  `HMILTree`.

## Main results

- `phi_equiv_iff`, `psi_equiv_iff`: `φ` and `ψ` preserve and reflect HMIL equivalences.
- `psiCompPhiEquiv`: the composite isomorphism `ψ ∘ φ : HMILCompatJson Num ≃ HMILTree Num`.
- `psi_object_card_eq`, `psi_bag_edgeLabels_empty`, `psi_inner_label_null`,
  `psi_value_children_empty`: the four defining structural properties of `ψ(H)` (Section 3.1).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section JsonAndHmilTypes

/-- Concrete JSON sample: elementary value, key-value Object, or Array (Section 2.1.1). -/
inductive RawJsonSample (Num : Type u) : Type u
  | value (val : JsonValue Num) : RawJsonSample Num
  | object (fields : List (String × RawJsonSample Num)) : RawJsonSample Num
  | array (elems : List (RawJsonSample Num)) : RawJsonSample Num

/-- Structural validity of a JSON sample: keys in every Object are mutually distinct. -/
inductive RawJsonSample.IsValid {Num : Type u} : RawJsonSample Num → Prop
  | value (val : JsonValue Num) : RawJsonSample.IsValid (.value val)
  | object (fs : List (String × RawJsonSample Num))
      (hnd : (fs.map Prod.fst).Nodup)
      (hfs : ∀ p ∈ fs, p.2.IsValid) : RawJsonSample.IsValid (.object fs)
  | array (es : List (RawJsonSample Num))
      (hes : ∀ e ∈ es, e.IsValid) : RawJsonSample.IsValid (.array es)

/-- A valid JSON sample (Section 2.1.1). -/
@[ext]
structure JsonSample (Num : Type u) where
  /-- Underlying concrete JSON syntax tree. -/
  raw : RawJsonSample Num
  /-- Proof that every Object has mutually unique keys. -/
  valid : raw.IsValid

/-- Concrete HMIL sample composed of array nodes (leaves), product nodes, and bag nodes
(Section 2.1.2). -/
inductive RawHmilSample (Num : Type u) : Type u
  | arrayNode (val : JsonValue Num) : RawHmilSample Num
  | productNode (fields : List (String × RawHmilSample Num)) : RawHmilSample Num
  | bagNode (elems : List (RawHmilSample Num)) : RawHmilSample Num

/-- Structural validity of an HMIL sample: product node field keys are mutually distinct. -/
inductive RawHmilSample.IsValid {Num : Type u} : RawHmilSample Num → Prop
  | arrayNode (val : JsonValue Num) : RawHmilSample.IsValid (.arrayNode val)
  | productNode (fs : List (String × RawHmilSample Num))
      (hnd : (fs.map Prod.fst).Nodup)
      (hfs : ∀ p ∈ fs, p.2.IsValid) : RawHmilSample.IsValid (.productNode fs)
  | bagNode (es : List (RawHmilSample Num))
      (hes : ∀ e ∈ es, e.IsValid) : RawHmilSample.IsValid (.bagNode es)

/-- A valid HMIL sample (Section 2.1.2). -/
@[ext]
structure HmilSample (Num : Type u) where
  /-- Underlying concrete HMIL tree. -/
  raw : RawHmilSample Num
  /-- Proof that every product node has mutually unique field keys. -/
  valid : raw.IsValid

end JsonAndHmilTypes

section RawMaps

mutual

/-- Raw mapping `φ` from JSON samples to HMIL samples (Section 2.1.3). -/
@[expose] def rawPhi {Num : Type u} : RawJsonSample Num → RawHmilSample Num
  | .value v => .arrayNode v
  | .object fs => .productNode (rawPhiFields fs)
  | .array es => .bagNode (rawPhiList es)

/-- Auxiliary map of `rawPhi` over Object fields. -/
@[expose] def rawPhiFields {Num : Type u} :
    List (String × RawJsonSample Num) → List (String × RawHmilSample Num)
  | [] => []
  | (k, v) :: fs => (k, rawPhi v) :: rawPhiFields fs

/-- Auxiliary map of `rawPhi` over Array elements. -/
@[expose] def rawPhiList {Num : Type u} : List (RawJsonSample Num) → List (RawHmilSample Num)
  | [] => []
  | e :: es => rawPhi e :: rawPhiList es

end

mutual

/-- Inverse raw mapping `φ⁻¹` from HMIL samples to JSON samples. -/
@[expose] def rawPhiInv {Num : Type u} : RawHmilSample Num → RawJsonSample Num
  | .arrayNode v => .value v
  | .productNode fs => .object (rawPhiInvFields fs)
  | .bagNode es => .array (rawPhiInvList es)

/-- Auxiliary inverse map over product fields. -/
@[expose] def rawPhiInvFields {Num : Type u} :
    List (String × RawHmilSample Num) → List (String × RawJsonSample Num)
  | [] => []
  | (k, v) :: fs => (k, rawPhiInv v) :: rawPhiInvFields fs

/-- Auxiliary inverse map over bag elements. -/
@[expose] def rawPhiInvList {Num : Type u} : List (RawHmilSample Num) → List (RawJsonSample Num)
  | [] => []
  | e :: es => rawPhiInv e :: rawPhiInvList es

end

mutual

/-- Raw mapping `ψ` from HMIL samples to Rooted Labeled Trees (Section 3.1). -/
@[expose] def rawPsi {Num : Type u} : RawHmilSample Num → RawRLT Num
  | .arrayNode v => .value v
  | .productNode fs => .object (rawPsiFields fs)
  | .bagNode es => .bag (rawPsiList es)

/-- Auxiliary map of `rawPsi` over product fields. -/
@[expose] def rawPsiFields {Num : Type u} :
    List (String × RawHmilSample Num) → List (String × RawRLT Num)
  | [] => []
  | (k, v) :: fs => (k, rawPsi v) :: rawPsiFields fs

/-- Auxiliary map of `rawPsi` over bag elements. -/
@[expose] def rawPsiList {Num : Type u} : List (RawHmilSample Num) → List (RawRLT Num)
  | [] => []
  | e :: es => rawPsi e :: rawPsiList es

end

mutual

/-- Inverse raw mapping `ψ⁻¹` from Rooted Labeled Trees to HMIL samples. -/
@[expose] def rawPsiInv {Num : Type u} : RawRLT Num → RawHmilSample Num
  | .value v => .arrayNode v
  | .object fs => .productNode (rawPsiInvFields fs)
  | .bag es => .bagNode (rawPsiInvList es)

/-- Auxiliary inverse map over Object fields. -/
@[expose] def rawPsiInvFields {Num : Type u} :
    List (String × RawRLT Num) → List (String × RawHmilSample Num)
  | [] => []
  | (k, v) :: fs => (k, rawPsiInv v) :: rawPsiInvFields fs

/-- Auxiliary inverse map over Bag children. -/
@[expose] def rawPsiInvList {Num : Type u} : List (RawRLT Num) → List (RawHmilSample Num)
  | [] => []
  | e :: es => rawPsiInv e :: rawPsiInvList es

end

private theorem rawPhiFields_eq_map {Num : Type u} (fs : List (String × RawJsonSample Num)) :
    rawPhiFields fs = fs.map (fun p ↦ (p.1, rawPhi p.2)) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih => simp [rawPhiFields, ih]

private theorem rawPhiList_eq_map {Num : Type u} (es : List (RawJsonSample Num)) :
    rawPhiList es = es.map rawPhi := by
  induction es with
  | nil => rfl
  | cons hd tl ih => simp [rawPhiList, ih]

private theorem rawPhiInvFields_eq_map {Num : Type u} (fs : List (String × RawHmilSample Num)) :
    rawPhiInvFields fs = fs.map (fun p ↦ (p.1, rawPhiInv p.2)) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih => simp [rawPhiInvFields, ih]

private theorem rawPhiInvList_eq_map {Num : Type u} (es : List (RawHmilSample Num)) :
    rawPhiInvList es = es.map rawPhiInv := by
  induction es with
  | nil => rfl
  | cons hd tl ih => simp [rawPhiInvList, ih]

private theorem rawPsiFields_eq_map {Num : Type u} (fs : List (String × RawHmilSample Num)) :
    rawPsiFields fs = fs.map (fun p ↦ (p.1, rawPsi p.2)) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih => simp [rawPsiFields, ih]

private theorem rawPsiList_eq_map {Num : Type u} (es : List (RawHmilSample Num)) :
    rawPsiList es = es.map rawPsi := by
  induction es with
  | nil => rfl
  | cons hd tl ih => simp [rawPsiList, ih]

private theorem rawPsiInvFields_eq_map {Num : Type u} (fs : List (String × RawRLT Num)) :
    rawPsiInvFields fs = fs.map (fun p ↦ (p.1, rawPsiInv p.2)) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih => simp [rawPsiInvFields, ih]

private theorem rawPsiInvList_eq_map {Num : Type u} (es : List (RawRLT Num)) :
    rawPsiInvList es = es.map rawPsiInv := by
  induction es with
  | nil => rfl
  | cons hd tl ih => simp [rawPsiInvList, ih]

mutual

private theorem rawPhiInv_rawPhi {Num : Type u} :
    ∀ J : RawJsonSample Num, rawPhiInv (rawPhi J) = J
  | .value _ => rfl
  | .object fs => congrArg RawJsonSample.object (rawPhiInvFields_rawPhiFields fs)
  | .array es => congrArg RawJsonSample.array (rawPhiInvList_rawPhiList es)

private theorem rawPhiInvFields_rawPhiFields {Num : Type u} :
    ∀ fs : List (String × RawJsonSample Num), rawPhiInvFields (rawPhiFields fs) = fs
  | [] => rfl
  | (k, v) :: fs => by
    simp [rawPhiFields, rawPhiInvFields, rawPhiInv_rawPhi v, rawPhiInvFields_rawPhiFields fs]

private theorem rawPhiInvList_rawPhiList {Num : Type u} :
    ∀ es : List (RawJsonSample Num), rawPhiInvList (rawPhiList es) = es
  | [] => rfl
  | e :: es => by
    simp [rawPhiList, rawPhiInvList, rawPhiInv_rawPhi e, rawPhiInvList_rawPhiList es]

end

mutual

private theorem rawPhi_rawPhiInv {Num : Type u} :
    ∀ H : RawHmilSample Num, rawPhi (rawPhiInv H) = H
  | .arrayNode _ => rfl
  | .productNode fs => congrArg RawHmilSample.productNode (rawPhiFields_rawPhiInvFields fs)
  | .bagNode es => congrArg RawHmilSample.bagNode (rawPhiList_rawPhiInvList es)

private theorem rawPhiFields_rawPhiInvFields {Num : Type u} :
    ∀ fs : List (String × RawHmilSample Num), rawPhiFields (rawPhiInvFields fs) = fs
  | [] => rfl
  | (k, v) :: fs => by
    simp [rawPhiFields, rawPhiInvFields, rawPhi_rawPhiInv v, rawPhiFields_rawPhiInvFields fs]

private theorem rawPhiList_rawPhiInvList {Num : Type u} :
    ∀ es : List (RawHmilSample Num), rawPhiList (rawPhiInvList es) = es
  | [] => rfl
  | e :: es => by
    simp [rawPhiList, rawPhiInvList, rawPhi_rawPhiInv e, rawPhiList_rawPhiInvList es]

end

mutual

private theorem rawPsiInv_rawPsi {Num : Type u} :
    ∀ H : RawHmilSample Num, rawPsiInv (rawPsi H) = H
  | .arrayNode _ => rfl
  | .productNode fs => congrArg RawHmilSample.productNode (rawPsiInvFields_rawPsiFields fs)
  | .bagNode es => congrArg RawHmilSample.bagNode (rawPsiInvList_rawPsiList es)

private theorem rawPsiInvFields_rawPsiFields {Num : Type u} :
    ∀ fs : List (String × RawHmilSample Num), rawPsiInvFields (rawPsiFields fs) = fs
  | [] => rfl
  | (k, v) :: fs => by
    simp [rawPsiFields, rawPsiInvFields, rawPsiInv_rawPsi v, rawPsiInvFields_rawPsiFields fs]

private theorem rawPsiInvList_rawPsiList {Num : Type u} :
    ∀ es : List (RawHmilSample Num), rawPsiInvList (rawPsiList es) = es
  | [] => rfl
  | e :: es => by
    simp [rawPsiList, rawPsiInvList, rawPsiInv_rawPsi e, rawPsiInvList_rawPsiList es]

end

mutual

private theorem rawPsi_rawPsiInv {Num : Type u} :
    ∀ T : RawRLT Num, rawPsi (rawPsiInv T) = T
  | .value _ => rfl
  | .object fs => congrArg RawRLT.object (rawPsiFields_rawPsiInvFields fs)
  | .bag es => congrArg RawRLT.bag (rawPsiList_rawPsiInvList es)

private theorem rawPsiFields_rawPsiInvFields {Num : Type u} :
    ∀ fs : List (String × RawRLT Num), rawPsiFields (rawPsiInvFields fs) = fs
  | [] => rfl
  | (k, v) :: fs => by
    simp [rawPsiFields, rawPsiInvFields, rawPsi_rawPsiInv v, rawPsiFields_rawPsiInvFields fs]

private theorem rawPsiList_rawPsiInvList {Num : Type u} :
    ∀ es : List (RawRLT Num), rawPsiList (rawPsiInvList es) = es
  | [] => rfl
  | e :: es => by
    simp [rawPsiList, rawPsiInvList, rawPsi_rawPsiInv e, rawPsiList_rawPsiInvList es]

end

private theorem rawPhi_isValid {Num : Type u} {J : RawJsonSample Num} (hJ : J.IsValid) :
    (rawPhi J).IsValid := by
  induction hJ with
  | value v => exact .arrayNode v
  | object fs hnd _ ih =>
    refine .productNode _ ?_ ?_
    · rw [rawPhiFields_eq_map]
      have hmap : ((fs.map fun p ↦ (p.1, rawPhi p.2)).map Prod.fst) = fs.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd
    · intro p hp
      rw [rawPhiFields_eq_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ih q hq
  | array es _ ih =>
    refine .bagNode _ ?_
    intro e he
    rw [rawPhiList_eq_map, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact ih q hq

private theorem rawPhiInv_isValid {Num : Type u} {H : RawHmilSample Num} (hH : H.IsValid) :
    (rawPhiInv H).IsValid := by
  induction hH with
  | arrayNode v => exact .value v
  | productNode fs hnd _ ih =>
    refine .object _ ?_ ?_
    · rw [rawPhiInvFields_eq_map]
      have hmap : ((fs.map fun p ↦ (p.1, rawPhiInv p.2)).map Prod.fst) = fs.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd
    · intro p hp
      rw [rawPhiInvFields_eq_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ih q hq
  | bagNode es _ ih =>
    refine .array _ ?_
    intro e he
    rw [rawPhiInvList_eq_map, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact ih q hq

private theorem rawPsi_isValid {Num : Type u} {H : RawHmilSample Num} (hH : H.IsValid) :
    (rawPsi H).IsValid := by
  induction hH with
  | arrayNode v => exact .value v
  | productNode fs hnd _ ih =>
    refine .object _ ?_ ?_
    · rw [rawPsiFields_eq_map]
      have hmap : ((fs.map fun p ↦ (p.1, rawPsi p.2)).map Prod.fst) = fs.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd
    · intro p hp
      rw [rawPsiFields_eq_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ih q hq
  | bagNode es _ ih =>
    refine .bag _ ?_
    intro e he
    rw [rawPsiList_eq_map, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact ih q hq

private theorem rawPsiInv_isValid {Num : Type u} {T : RawRLT Num} (hT : T.IsValid) :
    (rawPsiInv T).IsValid := by
  induction hT with
  | value v => exact .arrayNode v
  | object fs hnd _ ih =>
    refine .productNode _ ?_ ?_
    · rw [rawPsiInvFields_eq_map]
      have hmap : ((fs.map fun p ↦ (p.1, rawPsiInv p.2)).map Prod.fst) = fs.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd
    · intro p hp
      rw [rawPsiInvFields_eq_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ih q hq
  | bag es _ ih =>
    refine .bagNode _ ?_
    intro e he
    rw [rawPsiInvList_eq_map, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact ih q hq

end RawMaps

section Isomorphisms

/-- The mapping `φ : 𝒥 → ℋ` from valid JSON samples to valid HMIL samples (Section 2.1.3). -/
def phi {Num : Type u} (J : JsonSample Num) : HmilSample Num :=
  ⟨rawPhi J.raw, rawPhi_isValid J.valid⟩

/-- Inverse mapping `φ⁻¹ : ℋ → 𝒥` on concrete representatives. -/
def phiInv {Num : Type u} (H : HmilSample Num) : JsonSample Num :=
  ⟨rawPhiInv H.raw, rawPhiInv_isValid H.valid⟩

/-- Left inverse law for `φ` on concrete representatives. -/
@[simp] theorem phiInv_phi {Num : Type u} (J : JsonSample Num) : phiInv (phi J) = J :=
  JsonSample.ext (rawPhiInv_rawPhi J.raw)

/-- Right inverse law for `φ` on concrete representatives. -/
@[simp] theorem phi_phiInv {Num : Type u} (H : HmilSample Num) : phi (phiInv H) = H :=
  HmilSample.ext (rawPhi_rawPhiInv H.raw)

/-- Concrete bijection between valid JSON samples and valid HMIL samples. -/
def phiConcreteEquiv (Num : Type u) : JsonSample Num ≃ HmilSample Num where
  toFun := phi
  invFun := phiInv
  left_inv := phiInv_phi
  right_inv := phi_phiInv

/-- The mapping `ψ : ℋ → 𝒯` from valid HMIL samples to valid RLTs (Section 3.1). -/
def psi {Num : Type u} (H : HmilSample Num) : RLT Num :=
  ⟨rawPsi H.raw, rawPsi_isValid H.valid⟩

/-- Inverse mapping `ψ⁻¹ : 𝒯 → ℋ` on concrete representatives. -/
def psiInv {Num : Type u} (T : RLT Num) : HmilSample Num :=
  ⟨rawPsiInv T.raw, rawPsiInv_isValid T.valid⟩

/-- Left inverse law for `ψ` on concrete representatives. -/
@[simp] theorem psiInv_psi {Num : Type u} (H : HmilSample Num) : psiInv (psi H) = H :=
  HmilSample.ext (rawPsiInv_rawPsi H.raw)

/-- Right inverse law for `ψ` on concrete representatives. -/
@[simp] theorem psi_psiInv {Num : Type u} (T : RLT Num) : psi (psiInv T) = T :=
  RLT.ext (rawPsi_rawPsiInv T.raw)

/-- Concrete isomorphism `ψ : ℋ ≃ 𝒯` between valid HMIL samples and valid RLTs (Section 3.1). -/
def psiConcreteEquiv (Num : Type u) : HmilSample Num ≃ RLT Num where
  toFun := psi
  invFun := psiInv
  left_inv := psiInv_psi
  right_inv := psi_psiInv

/-- HMIL compatibility equivalence on JSON samples: treats JSON Arrays as unordered bags and
JSON Objects as key-value dictionaries (Section 2.1.3). -/
@[expose] def JsonHmilEquiv {Num : Type u} (J₁ J₂ : JsonSample Num) : Prop :=
  RLTEquiv (psi (phi J₁)) (psi (phi J₂))

/-- HMIL sample equivalence: treats Bag nodes as unordered collections and Product nodes as
key-indexed dictionaries (Section 2.1.2). -/
@[expose] def HmilEquiv {Num : Type u} (H₁ H₂ : HmilSample Num) : Prop :=
  RLTEquiv (psi H₁) (psi H₂)

/-- `JsonHmilEquiv` is an equivalence relation on `JsonSample Num`. -/
theorem jsonHmilEquiv_equivalence (Num : Type u) : Equivalence (@JsonHmilEquiv Num) where
  refl _ := (rltEquiv_equivalence Num).refl _
  symm h := (rltEquiv_equivalence Num).symm h
  trans h₁ h₂ := (rltEquiv_equivalence Num).trans h₁ h₂

/-- `HmilEquiv` is an equivalence relation on `HmilSample Num`. -/
theorem hmilEquiv_equivalence (Num : Type u) : Equivalence (@HmilEquiv Num) where
  refl _ := (rltEquiv_equivalence Num).refl _
  symm h := (rltEquiv_equivalence Num).symm h
  trans h₁ h₂ := (rltEquiv_equivalence Num).trans h₁ h₂

/-- `Setoid` of HMIL-compatible JSON samples. -/
@[expose] def jsonHmilSetoid (Num : Type u) : Setoid (JsonSample Num) where
  r := JsonHmilEquiv
  iseqv := jsonHmilEquiv_equivalence Num

/-- `Setoid` of HMIL samples modulo bag/product ordering. -/
@[expose] def hmilSetoid (Num : Type u) : Setoid (HmilSample Num) where
  r := HmilEquiv
  iseqv := hmilEquiv_equivalence Num

/-- Quotient `𝒥 / ~_HMIL` of HMIL-compatible JSON samples (Section 2.1.3). -/
abbrev HMILCompatJson (Num : Type u) : Type u := Quotient (jsonHmilSetoid Num)

/-- Quotient `ℋ` of HMIL samples modulo unordered bag and dictionary key ordering. -/
abbrev HMILSampleQuot (Num : Type u) : Type u := Quotient (hmilSetoid Num)

/-- `φ` preserves and reflects HMIL compatibility equivalence. -/
theorem phi_equiv_iff {Num : Type u} (J₁ J₂ : JsonSample Num) :
    HmilEquiv (phi J₁) (phi J₂) ↔ JsonHmilEquiv J₁ J₂ :=
  Iff.rfl

/-- `ψ` preserves and reflects HMIL equivalence. -/
theorem psi_equiv_iff {Num : Type u} (H₁ H₂ : HmilSample Num) :
    RLTEquiv (psi H₁) (psi H₂) ↔ HmilEquiv H₁ H₂ :=
  Iff.rfl

/-- Isomorphism `φ : 𝒥 / ~_HMIL ≃ ℋ` on HMIL-compatible JSON samples (Section 2.1.3). -/
def phiEquiv (Num : Type u) : HMILCompatJson Num ≃ HMILSampleQuot Num where
  toFun := Quotient.lift (fun J ↦ Quotient.mk (hmilSetoid Num) (phi J)) (fun _ _ h ↦
    Quotient.sound h)
  invFun := Quotient.lift (fun H ↦ Quotient.mk (jsonHmilSetoid Num) (phiInv H)) (fun H₁ H₂ h ↦ by
    refine Quotient.sound ?_
    change RLTEquiv (psi (phi (phiInv H₁))) (psi (phi (phiInv H₂)))
    rw [phi_phiInv H₁, phi_phiInv H₂]
    exact h)
  left_inv x := Quotient.inductionOn x fun J ↦ by
    change Quotient.mk (jsonHmilSetoid Num) (phiInv (phi J)) = Quotient.mk _ J
    rw [phiInv_phi J]
  right_inv y := Quotient.inductionOn y fun H ↦ by
    change Quotient.mk (hmilSetoid Num) (phi (phiInv H)) = Quotient.mk _ H
    rw [phi_phiInv H]

/-- Isomorphism `ψ : ℋ ≃ 𝒯` from HMIL samples to HMIL Rooted Labeled Trees (Section 3.1). -/
def psiEquiv (Num : Type u) : HMILSampleQuot Num ≃ HMILTree Num where
  toFun := Quotient.lift (fun H ↦ Quotient.mk (rltSetoid Num) (psi H)) (fun _ _ h ↦
    Quotient.sound h)
  invFun := Quotient.lift (fun T ↦ Quotient.mk (hmilSetoid Num) (psiInv T)) (fun T₁ T₂ h ↦ by
    refine Quotient.sound ?_
    change RLTEquiv (psi (psiInv T₁)) (psi (psiInv T₂))
    rw [psi_psiInv T₁, psi_psiInv T₂]
    exact h)
  left_inv x := Quotient.inductionOn x fun H ↦ by
    change Quotient.mk (hmilSetoid Num) (psiInv (psi H)) = Quotient.mk _ H
    rw [psiInv_psi H]
  right_inv y := Quotient.inductionOn y fun T ↦ by
    change Quotient.mk (rltSetoid Num) (psi (psiInv T)) = Quotient.mk _ T
    rw [psi_psiInv T]

/-- Composite isomorphism `ψ ∘ φ : 𝒥 / ~_HMIL ≃ 𝒯` (Section 3). -/
def psiCompPhiEquiv (Num : Type u) : HMILCompatJson Num ≃ HMILTree Num :=
  (phiEquiv Num).trans (psiEquiv Num)

/-- Evaluation of `psiCompPhiEquiv` on a quotient representative. -/
theorem psiCompPhiEquiv_mk {Num : Type u} (J : JsonSample Num) :
    psiCompPhiEquiv Num (Quotient.mk (jsonHmilSetoid Num) J) =
      Quotient.mk (rltSetoid Num) (psi (phi J)) := by
  rfl

/-- Underlying raw RLT of `ψ(φ(J))`. -/
theorem psi_phi_raw {Num : Type u} (J : JsonSample Num) :
    (psi (phi J)).raw = rawPsi (rawPhi J.raw) := by
  rfl

/-- Section 3.1 property 1 for `ψ(H)`: Object nodes satisfy `|χ(v)| = |κ(v)|`. -/
theorem psi_object_card_eq {Num : Type u} (H : HmilSample Num) (p : List ℕ)
    (hobj : (psi H).raw.nodeTypeAt p = some .object) :
    ((psi H).raw.childrenAt p).card = ((psi H).raw.childEdgeLabelsAt p).card :=
  (psi H).card_childrenAt_eq_card_childEdgeLabelsAt p hobj

/-- Section 3.1 property 2 for `ψ(H)`: Bag nodes satisfy `κ(v) = ∅`. -/
theorem psi_bag_edgeLabels_empty {Num : Type u} (H : HmilSample Num) (p : List ℕ)
    (hbag : (psi H).raw.nodeTypeAt p = some .bag) :
    (psi H).raw.childEdgeLabelsAt p = ∅ :=
  (psi H).childEdgeLabelsAt_eq_empty_of_bag p hbag

/-- Section 3.1 property 3 for `ψ(H)`: inner nodes (`Bag` or `Object`) have `l(v) = null`. -/
theorem psi_inner_label_null {Num : Type u} (H : HmilSample Num) (p : List ℕ)
    (hinner : (psi H).raw.nodeTypeAt p = some .bag ∨ (psi H).raw.nodeTypeAt p = some .object) :
    (psi H).raw.jsonLabelAt p = some .null :=
  (psi H).jsonLabelAt_eq_null_of_inner p hinner

/-- Section 3.1 property 4 for `ψ(H)`: Value nodes satisfy `χ(v) = ∅`. -/
theorem psi_value_children_empty {Num : Type u} (H : HmilSample Num) (p : List ℕ)
    (hval : (psi H).raw.nodeTypeAt p = some .value) :
    (psi H).raw.childrenAt p = ∅ :=
  (psi H).childrenAt_eq_empty_of_value p hval

end Isomorphisms

end Papers.arxiv_2208_00782
