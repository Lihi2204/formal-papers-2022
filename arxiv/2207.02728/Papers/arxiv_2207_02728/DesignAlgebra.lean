module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import Papers.arxiv_2207_02728.IncidenceMatrices

/-!
# Design Algebra, `Configuration` Bridge, and Regular PBD Gram Characterization

Canonical bridge from ordered incidence systems `(Vs, Bs)` to
`PaperLib.Combinatorics.Configuration.BlockDesign`, complement designs, incidence-system
isomorphisms, and the regular pairwise balanced design Gram matrix characterization
(Sections 3.1–3.6 of Edmonds and Paulson, `arXiv:2207.02728v1`), together with counterexamples
refuting the unguarded Gram characterization stated in Theorem 3 of the paper.
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix
open scoped Matrix

/-! ### Canonical bridge to `PaperLib.Combinatorics.Configuration.BlockDesign` -/

section ConfigurationBridge

variable {α : Type*}

/-- Decidable equality on `OrderedPoint Vs` induced from `Fin Vs.length`. -/
instance OrderedPoint.instDecidableEq (Vs : List α) : DecidableEq (OrderedPoint Vs) :=
  fun p q ↦ decidable_of_iff (p.idx = q.idx) OrderedPoint.ext_iff.symm

/-- Decidable equality on `OrderedBlock Bs` induced from `Fin Bs.length`. -/
instance OrderedBlock.instDecidableEq (Bs : List (Finset α)) : DecidableEq (OrderedBlock Bs) :=
  fun b c ↦ decidable_of_iff (b.idx = c.idx) OrderedBlock.ext_iff.symm

/-- Canonical equivalence between `OrderedPoint Vs` and `Fin Vs.length`. -/
def OrderedPoint.equiv (Vs : List α) : OrderedPoint Vs ≃ Fin Vs.length :=
  ⟨OrderedPoint.idx, OrderedPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma OrderedPoint.equiv_def (Vs : List α) :
    OrderedPoint.equiv Vs = ⟨OrderedPoint.idx, OrderedPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp, grind =] lemma OrderedPoint.equiv_apply {Vs : List α} (p : OrderedPoint Vs) :
    OrderedPoint.equiv Vs p = p.idx := by rfl

@[simp, grind =] lemma OrderedPoint.equiv_symm_apply {Vs : List α} (i : Fin Vs.length) :
    (OrderedPoint.equiv Vs).symm i = ⟨i⟩ := by rfl

/-- Canonical equivalence between `OrderedBlock Bs` and `Fin Bs.length`. -/
def OrderedBlock.equiv (Bs : List (Finset α)) : OrderedBlock Bs ≃ Fin Bs.length :=
  ⟨OrderedBlock.idx, OrderedBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma OrderedBlock.equiv_def (Bs : List (Finset α)) :
    OrderedBlock.equiv Bs = ⟨OrderedBlock.idx, OrderedBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp, grind =] lemma OrderedBlock.equiv_apply {Bs : List (Finset α)} (b : OrderedBlock Bs) :
    OrderedBlock.equiv Bs b = b.idx := by rfl

@[simp, grind =] lemma OrderedBlock.equiv_symm_apply {Bs : List (Finset α)} (j : Fin Bs.length) :
    (OrderedBlock.equiv Bs).symm j = ⟨j⟩ := by rfl

/-- Finite type instance on `OrderedPoint Vs`. -/
instance OrderedPoint.instFintype (Vs : List α) : Fintype (OrderedPoint Vs) :=
  Fintype.ofEquiv (Fin Vs.length) (OrderedPoint.equiv Vs).symm

/-- Finite type instance on `OrderedBlock Bs`. -/
instance OrderedBlock.instFintype (Bs : List (Finset α)) : Fintype (OrderedBlock Bs) :=
  Fintype.ofEquiv (Fin Bs.length) (OrderedBlock.equiv Bs).symm

/-- `Nat.card` of `OrderedPoint Vs` equals `Vs.length`. -/
@[grind =] lemma OrderedPoint.card_eq (Vs : List α) :
    Nat.card (OrderedPoint Vs) = Vs.length := by
  rw [Nat.card_congr (OrderedPoint.equiv Vs), Nat.card_fin]

@[simp, grind =] lemma OrderedPoint.fintypeCard_eq (Vs : List α) :
    Fintype.card (OrderedPoint Vs) = Vs.length := by
  rw [Fintype.card_congr (OrderedPoint.equiv Vs), Fintype.card_fin]

/-- `Nat.card` of `OrderedBlock Bs` equals `Bs.length`. -/
@[grind =] lemma OrderedBlock.card_eq (Bs : List (Finset α)) :
    Nat.card (OrderedBlock Bs) = Bs.length := by
  rw [Nat.card_congr (OrderedBlock.equiv Bs), Nat.card_fin]

@[simp, grind =] lemma OrderedBlock.fintypeCard_eq (Bs : List (Finset α)) :
    Fintype.card (OrderedBlock Bs) = Bs.length := by
  rw [Fintype.card_congr (OrderedBlock.equiv Bs), Fintype.card_fin]

/-- `Configuration.incidenceMatrix` on `(OrderedPoint Vs, OrderedBlock Bs)` reindexed by
`OrderedPoint.equiv` and `OrderedBlock.equiv` equals `incMatOf R Vs Bs`. -/
theorem configuration_incidenceMatrix_eq (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) :
    (@Configuration.incidenceMatrix R _ _ (OrderedPoint Vs) (OrderedBlock Bs)
        (orderedMembership Vs Bs)).submatrix
        (OrderedPoint.equiv Vs).symm (OrderedBlock.equiv Bs).symm = incMatOf R Vs Bs := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  ext i j; rw [Matrix.submatrix_apply]
  by_cases h : Vs[i] ∈ Bs[j]
  · rw [Configuration.incidenceMatrix_apply_of_mem (p := (OrderedPoint.equiv Vs).symm i)
        (l := (OrderedBlock.equiv Bs).symm j) h, incMatOf_apply_of_mem h]
  · rw [Configuration.incidenceMatrix_apply_of_notMem (p := (OrderedPoint.equiv Vs).symm i)
        (l := (OrderedBlock.equiv Bs).symm j) h, incMatOf_apply_of_notMem h]

/-- `incMatOf R Vs Bs` reindexed by `OrderedPoint.equiv` and `OrderedBlock.equiv` equals
`Configuration.incidenceMatrix R (OrderedPoint Vs) (OrderedBlock Bs)`. -/
theorem incMatOf_submatrix_equiv (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) :
    (incMatOf R Vs Bs).submatrix (OrderedPoint.equiv Vs) (OrderedBlock.equiv Bs) =
      @Configuration.incidenceMatrix R _ _ (OrderedPoint Vs) (OrderedBlock Bs)
        (orderedMembership Vs Bs) := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  ext p b; rw [Matrix.submatrix_apply, OrderedPoint.equiv_apply, OrderedBlock.equiv_apply]
  by_cases h : Vs[p.idx] ∈ Bs[b.idx]
  · rw [incMatOf_apply_of_mem h, Configuration.incidenceMatrix_apply_of_mem (p := p) (l := b) h]
  · rw [incMatOf_apply_of_notMem h,
      Configuration.incidenceMatrix_apply_of_notMem (p := p) (l := b) h]

private lemma lineCount_orderedBlock_eq (Vs : List α) (Bs : List (Finset α))
    (p : OrderedPoint Vs) :
    @Configuration.lineCount (OrderedPoint Vs) (OrderedBlock Bs) (orderedMembership Vs Bs) p =
      repNumber Bs Vs[p.idx] := by
  classical
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  rw [Configuration.lineCount, Nat.card_eq_fintype_card, repNumber_def, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun b ↦ ⟨b.1.idx, b.2⟩, fun j ↦ ⟨⟨j.1⟩, j.2⟩,
    fun b ↦ Subtype.ext (OrderedBlock.ext rfl), fun _ ↦ rfl⟩

private lemma pointCount_orderedPoint_eq {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] (b : OrderedBlock Bs) :
    @Configuration.pointCount (OrderedPoint Vs) (OrderedBlock Bs) (orderedMembership Vs Bs) b =
      Bs[b.idx].card := by
  classical
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have hmem : Bs[b.idx] ∈ Bs := List.getElem_mem b.idx.isLt
  rw [Configuration.pointCount, Nat.card_eq_fintype_card,
    ← card_filter_mem_eq_card ‹IsOrderedIncidence Vs Bs›.nodup_points
      fun x hx ↦ IsOrderedIncidence.mem_points_of_mem hmem hx, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun p ↦ ⟨p.1.idx, p.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩,
    fun p ↦ Subtype.ext (OrderedPoint.ext rfl), fun _ ↦ rfl⟩

private lemma pairLineCount_orderedBlock_eq (Vs : List α) (Bs : List (Finset α))
    (p₁ p₂ : OrderedPoint Vs) :
    @Configuration.pairLineCount (OrderedPoint Vs) (OrderedBlock Bs)
        (orderedMembership Vs Bs) p₁ p₂ = pairIndex Bs Vs[p₁.idx] Vs[p₂.idx] := by
  classical
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, pairIndex_def,
    ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun b ↦ ⟨b.1.idx, b.2⟩, fun j ↦ ⟨⟨j.1⟩, j.2⟩,
    fun b ↦ Subtype.ext (OrderedBlock.ext rfl), fun _ ↦ rfl⟩

/-- An ordered pairwise balanced design induces a `Configuration.IsPairwiseBalanced` structure on
`(OrderedPoint Vs, OrderedBlock Bs)`. -/
theorem IsPairwiseBalanced.toConfiguration {Vs : List α} {Bs : List (Finset α)} {lam : ℕ}
    [IsPairwiseBalanced Vs Bs lam] :
    @Configuration.IsPairwiseBalanced (OrderedPoint Vs) (OrderedBlock Bs)
      (orderedMembership Vs Bs) lam := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  refine { pairLineCount_eq := fun {p₁ p₂} hne ↦ ?_ }
  rw [pairLineCount_orderedBlock_eq]
  have hinj := List.nodup_iff_injective_getElem.mp ‹IsPairwiseBalanced Vs Bs lam›.nodup_points
  have hidx : p₁.idx ≠ p₂.idx := fun h ↦ hne (OrderedPoint.ext h)
  exact ‹IsPairwiseBalanced Vs Bs lam›.pairIndex_eq
    (List.getElem_mem p₁.idx.isLt) (List.getElem_mem p₂.idx.isLt) (hinj.ne hidx)

/-- An ordered `(k, lam)`-BIBD induces a `Configuration.IsBlockDesign` structure on
`(OrderedPoint Vs, OrderedBlock Bs)`. -/
theorem IsBIBD.toConfigurationBlockDesign {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] :
    @Configuration.IsBlockDesign (OrderedPoint Vs) (OrderedBlock Bs)
      (orderedMembership Vs Bs) k lam := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have hpb := IsPairwiseBalanced.toConfiguration (Vs := Vs) (Bs := Bs) (lam := lam)
  exact {
    pointCount_eq := fun b ↦ by
      rw [pointCount_orderedPoint_eq]
      exact ‹IsBIBD Vs Bs k lam›.card_eq (List.getElem_mem b.idx.isLt)
    pairLineCount_eq := hpb.pairLineCount_eq }

/-- In an ordered `(k, lam)`-BIBD with `2 ≤ Vs.length` and `1 ≤ lam`, `2 ≤ k`. -/
theorem IsBIBD.two_le_card_of_two_le_points {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] (hV : 2 ≤ Vs.length) (hlam : 1 ≤ lam) : 2 ≤ k := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have := IsBIBD.toConfigurationBlockDesign (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  exact Configuration.IsBlockDesign.two_le_of_two_le_card
    (P := OrderedPoint Vs) (L := OrderedBlock Bs) (k := k) (m := lam) (by simpa using hV) hlam

/-- Pointed-flag counting identity for BIBDs: `repNumber Bs x * (k - 1) = (Vs.length - 1) * lam`.
-/
theorem IsBIBD.repNumber_mul_pred_eq {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] {x : α} (hx : x ∈ Vs) :
    repNumber Bs x * (k - 1) = (Vs.length - 1) * lam := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have := IsBIBD.toConfigurationBlockDesign (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa [lineCount_orderedBlock_eq] using Configuration.IsBlockDesign.lineCount_mul_pred_eq
    (P := OrderedPoint Vs) (L := OrderedBlock Bs) (k := k) (m := lam) ⟨⟨i, hi⟩⟩

/-- In a `(k, lam)`-BIBD with `2 ≤ k`, every point `x ∈ Vs` has replication number
`(Vs.length - 1) * lam / (k - 1)`. -/
theorem IsBIBD.repNumber_eq {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] (hk : 2 ≤ k) {x : α} (hx : x ∈ Vs) :
    repNumber Bs x = (Vs.length - 1) * lam / (k - 1) := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have := IsBIBD.toConfigurationBlockDesign (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa [lineCount_orderedBlock_eq, Configuration.replicationNumber_def] using
    Configuration.IsBlockDesign.lineCount_eq_replicationNumber
      (P := OrderedPoint Vs) (L := OrderedBlock Bs) (k := k) (m := lam) hk ⟨⟨i, hi⟩⟩

/-- Every `(k, lam)`-BIBD with `2 ≤ k` is a regular PBD with `r = (Vs.length - 1) * lam / (k - 1)`.
-/
theorem IsBIBD.isRegularPBD {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] (hk : 2 ≤ k) :
    IsRegularPBD Vs Bs ((Vs.length - 1) * lam / (k - 1)) lam := by
  exact { repNumber_eq := fun hx ↦ IsBIBD.repNumber_eq hk hx }

/-- In an incomplete `(k, lam)`-BIBD with `2 ≤ Vs.length` and `1 ≤ lam`, `lam < repNumber Bs x`. -/
theorem IsBIBD.lam_lt_repNumber {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] (hV : 2 ≤ Vs.length) (hlam : 1 ≤ lam) {x : α} (hx : x ∈ Vs) :
    lam < repNumber Bs x := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have := IsBIBD.toConfigurationBlockDesign (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa [lineCount_orderedBlock_eq] using Configuration.IsBlockDesign.lt_lineCount
    (P := OrderedPoint Vs) (L := OrderedBlock Bs) (k := k) (m := lam)
    (by simpa using hV) (by simpa using ‹IsBIBD Vs Bs k lam›.incomplete) hlam ⟨⟨i, hi⟩⟩

/-- Total-flag identity for a `(k, lam)`-BIBD with `2 ≤ k`:
`Vs.length * ((Vs.length - 1) * lam / (k - 1)) = Bs.length * k`. -/
theorem IsBIBD.blocks_mul_eq {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] (hk : 2 ≤ k) :
    Vs.length * ((Vs.length - 1) * lam / (k - 1)) = Bs.length * k := by
  let _ : Membership (OrderedPoint Vs) (OrderedBlock Bs) := orderedMembership Vs Bs
  have := IsBIBD.toConfigurationBlockDesign (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  simpa [Configuration.replicationNumber_def] using
    Configuration.IsBlockDesign.card_points_mul_replicationNumber_eq
      (P := OrderedPoint Vs) (L := OrderedBlock Bs) (k := k) (m := lam) hk

end ConfigurationBridge

/-! ### Complements, isomorphisms, and regular PBD Gram characterization -/

section SimpleMatrixProofs

variable {α β : Type*}

@[simp, grind =] lemma complementBlocks_length (Vs : List α) (Bs : List (Finset α)) :
    (complementBlocks Vs Bs).length = Bs.length := by rw [complementBlocks_def, List.length_map]

/-- In an ordered incidence system, `(Vs, complementBlocks Vs Bs)` is an ordered incidence
system. -/
theorem isOrderedIncidence_complementBlocks (Vs : List α) (Bs : List (Finset α))
    [IsOrderedIncidence Vs Bs] : IsOrderedIncidence Vs (complementBlocks Vs Bs) where
  nodup_points := ‹IsOrderedIncidence Vs Bs›.nodup_points
  subset_points B hB x hx := by
    classical
    rw [complementBlocks_def] at hB
    obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hB
    exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1

/-- Entrywise complement formula (`mat_complement.tex`): taking the complement of every block swaps
`0` and `1` in the incidence matrix. -/
theorem incMatOf_complementBlocks (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) :
    (incMatOf R Vs (complementBlocks Vs Bs)).submatrix id
        (Fin.cast (complementBlocks_length Vs Bs).symm) =
      (incMatOf R Vs Bs).map fun x ↦ by classical exact if x = 1 then 0 else 1 := by
  classical
  ext i j; rw [Matrix.submatrix_apply, id_eq, Matrix.map_apply]
  have hsub : (complementBlocks Vs Bs)[(j.cast (complementBlocks_length Vs Bs).symm : Fin _)] =
      Vs.toFinset \ Bs[j] := by
    simp only [complementBlocks_def, Fin.getElem_fin, List.getElem_map]; rfl
  have hmem :
      Vs[i] ∈ (complementBlocks Vs Bs)[(j.cast (complementBlocks_length Vs Bs).symm : Fin _)] ↔
        Vs[i] ∉ Bs[j] := by
    rw [hsub, Finset.mem_sdiff, List.mem_toFinset,
      and_iff_right (show Vs[i] ∈ Vs from List.getElem_mem i.isLt)]
  by_cases h : Vs[i] ∈ Bs[j]
  · rw [incMatOf_apply_of_notMem (mt hmem.mp (not_not.mpr h)), incMatOf_apply_of_mem h]; simp
  · rw [incMatOf_apply_of_mem (hmem.mpr h), incMatOf_apply_of_notMem h]
    by_cases h01 : (0 : R) = 1 <;> simp [h01]

/-- Over a ring `R`, the incidence matrix of the complement design equals `J - incMatOf R Vs Bs`. -/
theorem incMatOf_complementBlocks_eq_one_sub (R : Type*) [Ring R]
    (Vs : List α) (Bs : List (Finset α)) :
    (incMatOf R Vs (complementBlocks Vs Bs)).submatrix id
        (Fin.cast (complementBlocks_length Vs Bs).symm) =
      Matrix.of (fun _ _ ↦ (1 : R)) - incMatOf R Vs Bs := by
  rw [incMatOf_complementBlocks]
  ext i j; rw [Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply]
  by_cases h : Vs[i] ∈ Bs[j]
  · rw [incMatOf_apply_of_mem h, sub_self]; simp
  · rw [incMatOf_apply_of_notMem h, sub_zero]; by_cases h01 : (0 : R) = 1 <;> simp [h01]

/-- Identity isomorphism of an ordered incidence system. -/
def IncidenceIso.refl (Vs : List α) (Bs : List (Finset α)) : IncidenceIso Vs Bs Vs Bs where
  pointEquiv := Equiv.refl _; blockEquiv := Equiv.refl _; mem_iff _ _ := Iff.rfl

@[simp, grind =] lemma IncidenceIso.refl_pointEquiv (Vs : List α) (Bs : List (Finset α)) :
    (IncidenceIso.refl Vs Bs).pointEquiv = Equiv.refl _ := by rfl

@[simp, grind =] lemma IncidenceIso.refl_blockEquiv (Vs : List α) (Bs : List (Finset α)) :
    (IncidenceIso.refl Vs Bs).blockEquiv = Equiv.refl _ := by rfl

/-- Inverse of an `IncidenceIso`. -/
def IncidenceIso.symm {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    IncidenceIso Vs₂ Bs₂ Vs₁ Bs₁ where
  pointEquiv := e.pointEquiv.symm; blockEquiv := e.blockEquiv.symm
  mem_iff i j := by
    simpa [Equiv.apply_symm_apply] using
      (e.mem_iff (e.pointEquiv.symm i) (e.blockEquiv.symm j)).symm

@[simp, grind =] lemma IncidenceIso.symm_pointEquiv {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    e.symm.pointEquiv = e.pointEquiv.symm := by rfl

@[simp, grind =] lemma IncidenceIso.symm_blockEquiv {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    e.symm.blockEquiv = e.blockEquiv.symm := by rfl

/-- Composition of `IncidenceIso`s. -/
def IncidenceIso.trans {γ : Type*} {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} {Vs₃ : List γ} {Bs₃ : List (Finset γ)}
    (e₁ : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) (e₂ : IncidenceIso Vs₂ Bs₂ Vs₃ Bs₃) :
    IncidenceIso Vs₁ Bs₁ Vs₃ Bs₃ where
  pointEquiv := e₁.pointEquiv.trans e₂.pointEquiv
  blockEquiv := e₁.blockEquiv.trans e₂.blockEquiv
  mem_iff i j := (e₁.mem_iff i j).trans (e₂.mem_iff (e₁.pointEquiv i) (e₁.blockEquiv j))

@[simp, grind =] lemma IncidenceIso.trans_pointEquiv {γ : Type*} {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)} {Vs₃ : List γ}
    {Bs₃ : List (Finset γ)} (e₁ : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂)
    (e₂ : IncidenceIso Vs₂ Bs₂ Vs₃ Bs₃) :
    (e₁.trans e₂).pointEquiv = e₁.pointEquiv.trans e₂.pointEquiv := by rfl

@[simp, grind =] lemma IncidenceIso.trans_blockEquiv {γ : Type*} {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)} {Vs₃ : List γ}
    {Bs₃ : List (Finset γ)} (e₁ : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂)
    (e₂ : IncidenceIso Vs₂ Bs₂ Vs₃ Bs₃) :
    (e₁.trans e₂).blockEquiv = e₁.blockEquiv.trans e₂.blockEquiv := by rfl

/-- Convert an `IncidenceIso` to a `Configuration.Iso` on `(OrderedPoint, OrderedBlock)`. -/
def IncidenceIso.toConfigurationIso {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    @Configuration.Iso (OrderedPoint Vs₁) (OrderedBlock Bs₁) (OrderedPoint Vs₂) (OrderedBlock Bs₂)
      (orderedMembership Vs₁ Bs₁) (orderedMembership Vs₂ Bs₂) :=
  @Configuration.Iso.mk (OrderedPoint Vs₁) (OrderedBlock Bs₁) (OrderedPoint Vs₂) (OrderedBlock Bs₂)
    (orderedMembership Vs₁ Bs₁) (orderedMembership Vs₂ Bs₂)
    ((OrderedPoint.equiv Vs₁).trans (e.pointEquiv.trans (OrderedPoint.equiv Vs₂).symm))
    ((OrderedBlock.equiv Bs₁).trans (e.blockEquiv.trans (OrderedBlock.equiv Bs₂).symm))
    (fun {p b} ↦ (e.mem_iff p.idx b.idx).symm)

@[simp, grind =] lemma IncidenceIso.toConfigurationIso_pointEquiv {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)}
    (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    (@Configuration.Iso.pointEquiv _ _ _ _ (orderedMembership Vs₁ Bs₁)
        (orderedMembership Vs₂ Bs₂) e.toConfigurationIso) =
      (OrderedPoint.equiv Vs₁).trans (e.pointEquiv.trans (OrderedPoint.equiv Vs₂).symm) := by rfl

@[simp, grind =] lemma IncidenceIso.toConfigurationIso_lineEquiv {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)}
    (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    (@Configuration.Iso.lineEquiv _ _ _ _ (orderedMembership Vs₁ Bs₁)
        (orderedMembership Vs₂ Bs₂) e.toConfigurationIso) =
      (OrderedBlock.equiv Bs₁).trans (e.blockEquiv.trans (OrderedBlock.equiv Bs₂).symm) := by rfl

/-- `IncidenceIso.toConfigurationIso` pulls back `Configuration.incidenceMatrix`. -/
theorem IncidenceIso.toConfigurationIso_incidenceMatrix (R : Type*) [Zero R] [One R]
    {Vs₁ : List α} {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)}
    (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) :
    (@Configuration.incidenceMatrix R _ _ (OrderedPoint Vs₂) (OrderedBlock Bs₂)
        (orderedMembership Vs₂ Bs₂)).submatrix
        (@Configuration.Iso.pointEquiv _ _ _ _ (orderedMembership Vs₁ Bs₁)
          (orderedMembership Vs₂ Bs₂) e.toConfigurationIso)
        (@Configuration.Iso.lineEquiv _ _ _ _ (orderedMembership Vs₁ Bs₁)
          (orderedMembership Vs₂ Bs₂) e.toConfigurationIso) =
      @Configuration.incidenceMatrix R _ _ (OrderedPoint Vs₁) (OrderedBlock Bs₁)
        (orderedMembership Vs₁ Bs₁) :=
  @Configuration.Iso.incidenceMatrix_submatrix R _ _ _ _ _ _
    (orderedMembership Vs₁ Bs₁) (orderedMembership Vs₂ Bs₂) e.toConfigurationIso

/-- Two ordered incidence systems with equal incidence matrices (over a scalar with `1 ≠ 0`) are
isomorphic. -/
def IncidenceIso.ofIncMatOfEq {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    (hv : Vs₁.length = Vs₂.length) (hb : Bs₁.length = Bs₂.length)
    (hmat : incMatOf R Vs₁ Bs₁ = (incMatOf R Vs₂ Bs₂).submatrix (Fin.cast hv) (Fin.cast hb)) :
    IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂ where
  pointEquiv := finCongr hv; blockEquiv := finCongr hb
  mem_iff i j := by
    have hij := congr_fun (congr_fun hmat i) j
    rw [← incMatOf_apply_eq_one_iff (R := R), hij, Matrix.submatrix_apply,
      incMatOf_apply_eq_one_iff (R := R)]
    rfl

@[simp, grind =] lemma IncidenceIso.ofIncMatOfEq_pointEquiv {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)} (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] (hv : Vs₁.length = Vs₂.length) (hb : Bs₁.length = Bs₂.length)
    (hmat : incMatOf R Vs₁ Bs₁ = (incMatOf R Vs₂ Bs₂).submatrix (Fin.cast hv) (Fin.cast hb)) :
    (IncidenceIso.ofIncMatOfEq R hv hb hmat).pointEquiv = finCongr hv := by rfl

@[simp, grind =] lemma IncidenceIso.ofIncMatOfEq_blockEquiv {Vs₁ : List α}
    {Bs₁ : List (Finset α)} {Vs₂ : List β} {Bs₂ : List (Finset β)} (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] (hv : Vs₁.length = Vs₂.length) (hb : Bs₁.length = Bs₂.length)
    (hmat : incMatOf R Vs₁ Bs₁ = (incMatOf R Vs₂ Bs₂).submatrix (Fin.cast hv) (Fin.cast hb)) :
    (IncidenceIso.ofIncMatOfEq R hv hb hmat).blockEquiv = finCongr hb := by rfl

private lemma list_ofFn_equiv_perm {γ : Type*} {n : ℕ} {l : List γ}
    (e : Fin n ≃ Fin l.length) : (List.ofFn fun i : Fin n ↦ l[e i]).Perm l := by
  have he : (List.ofFn fun i : Fin n ↦ l[e i]) = (List.ofFn e).map fun j : Fin l.length ↦ l[j] :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  have hpermFin : (List.ofFn e).Perm (List.finRange l.length) := by
    rw [List.perm_iff_count]; intro j
    have hnodup : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
    have hmem : j ∈ List.ofFn e := List.mem_ofFn.mpr ⟨e.symm j, e.apply_symm_apply j⟩
    rw [List.Nodup.count (List.nodup_finRange l.length), List.Nodup.count hnodup]
    simp [List.mem_finRange j, hmem]
  rw [he]; exact (hpermFin.map fun j : Fin l.length ↦ l[j]).trans (by simp)

private lemma perm_exists_equiv {γ : Type*} :
    ∀ {l₁ l₂ : List γ}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i]
  | [], [], .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _ :: _, _ :: _, .cons _ h => by
    obtain ⟨e, he⟩ := perm_exists_equiv h
    refine ⟨⟨Fin.cases 0 (fun i ↦ (e i).succ), Fin.cases 0 (fun j ↦ (e.symm j).succ), ?_, ?_⟩, ?_⟩
    · intro i; refine Fin.cases rfl (fun _ ↦ by simp) i
    · intro j; refine Fin.cases rfl (fun _ ↦ by simp) j
    · intro i; refine Fin.cases rfl (fun i' ↦ by simpa using he i') i
  | _ :: _ :: l, _ :: _ :: _, .swap _ _ _ => by
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i ↦ ?_⟩
    refine Fin.cases (by simp) (Fin.cases (by simp) (fun k ↦ ?_)) i
    have hk0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have hk1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
      Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := perm_exists_equiv h₁; obtain ⟨e₂, he₂⟩ := perm_exists_equiv h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- Isomorphic ordered incidence systems admit reorderings with identical incidence matrices. -/
theorem IncidenceIso.exists_perm_incMatOf_eq {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (e : IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂)
    (R : Type*) [Zero R] [One R] :
    ∃ (Vs₂' : List β) (Bs₂' : List (Finset β))
      (hv : Vs₂'.length = Vs₁.length) (hb : Bs₂'.length = Bs₁.length),
      Vs₂'.Perm Vs₂ ∧ Bs₂'.Perm Bs₂ ∧
        (incMatOf R Vs₂' Bs₂').submatrix (Fin.cast hv.symm) (Fin.cast hb.symm) =
          incMatOf R Vs₁ Bs₁ := by
  let Vs₂' : List β := List.ofFn fun i : Fin Vs₁.length ↦ Vs₂[e.pointEquiv i]
  let Bs₂' : List (Finset β) := List.ofFn fun j : Fin Bs₁.length ↦ Bs₂[e.blockEquiv j]
  have hv : Vs₂'.length = Vs₁.length := List.length_ofFn
  have hb : Bs₂'.length = Bs₁.length := List.length_ofFn
  refine ⟨Vs₂', Bs₂', hv, hb, list_ofFn_equiv_perm e.pointEquiv,
    list_ofFn_equiv_perm e.blockEquiv, ?_⟩
  ext i j; rw [Matrix.submatrix_apply]
  have hmem : Vs₂'[(i.cast hv.symm : Fin Vs₂'.length)] ∈
      Bs₂'[(j.cast hb.symm : Fin Bs₂'.length)] ↔ Vs₁[i] ∈ Bs₁[j] := by
    change (List.ofFn fun i ↦ Vs₂[e.pointEquiv i])[(i.cast hv.symm).1] ∈
      (List.ofFn fun j ↦ Bs₂[e.blockEquiv j])[(j.cast hb.symm).1] ↔ Vs₁[i] ∈ Bs₁[j]
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact (e.mem_iff i j).symm
  by_cases h : Vs₁[i] ∈ Bs₁[j]
  · rw [incMatOf_apply_of_mem (hmem.mpr h), incMatOf_apply_of_mem h]
  · rw [incMatOf_apply_of_notMem (mt hmem.mp h), incMatOf_apply_of_notMem h]

/-- Two ordered incidence systems are isomorphic iff they admit point and block reorderings with
equal incidence matrices over a scalar with `1 ≠ 0`. -/
theorem nonempty_incidenceIso_iff_exists_perm_incMatOf_eq {Vs₁ : List α} {Bs₁ : List (Finset α)}
    {Vs₂ : List β} {Bs₂ : List (Finset β)} (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    Nonempty (IncidenceIso Vs₁ Bs₁ Vs₂ Bs₂) ↔
      ∃ (Vs₂' : List β) (Bs₂' : List (Finset β))
        (hv : Vs₂'.length = Vs₁.length) (hb : Bs₂'.length = Bs₁.length),
        Vs₂'.Perm Vs₂ ∧ Bs₂'.Perm Bs₂ ∧
          (incMatOf R Vs₂' Bs₂').submatrix (Fin.cast hv.symm) (Fin.cast hb.symm) =
            incMatOf R Vs₁ Bs₁ := by
  refine ⟨fun ⟨e⟩ ↦ e.exists_perm_incMatOf_eq R, ?_⟩
  rintro ⟨Vs₂', Bs₂', hv, hb, hVp, hBp, hmat⟩
  obtain ⟨eV, heV⟩ := perm_exists_equiv hVp; obtain ⟨eB, heB⟩ := perm_exists_equiv hBp
  exact ⟨(IncidenceIso.ofIncMatOfEq R hv.symm hb.symm hmat.symm).trans
    { pointEquiv := eV, blockEquiv := eB, mem_iff := fun i j ↦ by rw [heV i, heB j] }⟩

/-- Matrix Gram condition for a regular pairwise balanced design (`pbd_exists_mat.tex`):
`N * Nᵀ = lam • J + (r - lam) • I` over any ring `R`. -/
theorem rpbd_incidence_matrix_cond (R : Type*) [Ring R]
    {Vs : List α} {Bs : List (Finset α)} {r lam : ℕ} [IsRegularPBD Vs Bs r lam] :
    incMatOf R Vs Bs * (incMatOf R Vs Bs)ᵀ =
      (lam : R) • Matrix.of (fun _ _ ↦ (1 : R)) +
        ((r : R) - (lam : R)) • (1 : Matrix (Fin Vs.length) (Fin Vs.length) R) := by
  ext i₁ i₂; rw [incMatOf_mul_transpose_apply]
  by_cases h : i₁ = i₂
  · subst h
    have hrep : repNumber Bs Vs[i₁] = r :=
      ‹IsRegularPBD Vs Bs r lam›.repNumber_eq (List.getElem_mem i₁.isLt)
    rw [pairIndex_self, hrep]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    abel
  · have hinj := List.nodup_iff_injective_getElem.mp ‹IsRegularPBD Vs Bs r lam›.nodup_points
    have hpair : pairIndex Bs Vs[i₁] Vs[i₂] = lam :=
      ‹IsRegularPBD Vs Bs r lam›.pairIndex_eq
        (List.getElem_mem i₁.isLt) (List.getElem_mem i₂.isLt) (hinj.ne h)
    rw [hpair]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_ne h,
      smul_eq_mul, mul_one, mul_zero, add_zero]

private lemma zeroOneMatrix_mul_transpose_eq_matPairIndex {v b : ℕ}
    (M : Matrix (Fin v) (Fin b) ℤ) [IsZeroOneMatrix M] (i₁ i₂ : Fin v) :
    (M * Mᵀ) i₁ i₂ = (matPairIndex M i₁ i₂ : ℤ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin b, M i₁ j * Mᵀ j i₂ =
      if M i₁ j = 1 ∧ M i₂ j = 1 then (1 : ℤ) else 0 := fun j ↦ by
    rw [Matrix.transpose_apply]
    rcases ‹IsZeroOneMatrix M›.zero_or_one i₁ j with h₁ | h₁ <;>
      rcases ‹IsZeroOneMatrix M›.zero_or_one i₂ j with h₂ | h₂ <;> simp [h₁, h₂]
  simp_rw [hterm, Finset.sum_boole]; rw [matPairIndex_def]; congr 2; ext j; simp

private lemma pairIndex_matToBlocks_eq {v b : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (M : Matrix (Fin v) (Fin b) R) [IsZeroOneMatrix M] (i₁ i₂ : Fin v) :
    pairIndex (matToBlocks M) i₁ i₂ = matPairIndex M i₁ i₂ := by
  classical
  have h1 := matPairIndex_incMatOf (R := R) (List.finRange v) (matToBlocks M)
    (i₁.cast (List.length_finRange).symm) (i₂.cast (List.length_finRange).symm)
  have hi : ∀ i : Fin v, (List.finRange v)[(i.cast (List.length_finRange).symm : Fin _)] = i :=
    fun i ↦ by simp only [Fin.getElem_fin, List.getElem_finRange]; exact Fin.ext rfl
  rw [hi i₁, hi i₂] at h1
  rw [← h1, matPairIndex_def, matPairIndex_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ⟨fun j ↦ ⟨j.1.cast (matToBlocks_length M), by
        have hj : (j.1.cast (matToBlocks_length M)).cast (matToBlocks_length M).symm = j.1 :=
          Fin.ext rfl
        have h' := j.2; rw [← hj] at h'
        rwa [incMatOf_matToBlocks_apply, incMatOf_matToBlocks_apply] at h'⟩,
      fun j ↦ ⟨j.1.cast (matToBlocks_length M).symm, by
        rw [incMatOf_matToBlocks_apply, incMatOf_matToBlocks_apply]; exact j.2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Subtype.ext (Fin.ext rfl)⟩

private lemma repNumber_matToBlocks_eq {v b : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (M : Matrix (Fin v) (Fin b) R) [IsZeroOneMatrix M] (i : Fin v) :
    repNumber (matToBlocks M) i = matRepNum M i := by
  rw [← pairIndex_self, pairIndex_matToBlocks_eq, matPairIndex_def, matRepNum_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

/-- Matrix characterization of regular PBDs (`pbd_exists_mat.tex`): for a `0`-`1` integer matrix
`M` with no all-zero column, `(List.finRange v, matToBlocks M)` is a regular `(r, lam)`-PBD iff
`M * Mᵀ = lam • J + (r - lam) • I`. -/
theorem isRegularPBD_matToBlocks_iff {v b : ℕ} (M : Matrix (Fin v) (Fin b) ℤ) [IsZeroOneMatrix M]
    (hnonempty : ∀ j : Fin b, ∃ i : Fin v, M i j = 1) (r lam : ℕ) :
    IsRegularPBD (List.finRange v) (matToBlocks M) r lam ↔
      M * Mᵀ = (lam : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
        ((r : ℤ) - (lam : ℤ)) • (1 : Matrix (Fin v) (Fin v) ℤ) := by
  constructor
  · intro _
    have hcond := rpbd_incidence_matrix_cond ℤ (Vs := List.finRange v) (Bs := matToBlocks M)
      (r := r) (lam := lam)
    have hsub : incMatOf ℤ (List.finRange v) (matToBlocks M) =
        M.submatrix (Fin.cast List.length_finRange) (Fin.cast (matToBlocks_length M)) := by
      ext i j
      have h1 : (i.cast List.length_finRange).cast (List.length_finRange).symm = i := Fin.ext rfl
      have h2 : (j.cast (matToBlocks_length M)).cast (matToBlocks_length M).symm = j := Fin.ext rfl
      rw [Matrix.submatrix_apply]
      nth_rw 1 [← h1, ← h2]
      exact incMatOf_matToBlocks_apply M
        (i.cast List.length_finRange) (j.cast (matToBlocks_length M))
    ext i₁ i₂
    have hentry := congr_fun (congr_fun hcond
      (i₁.cast (List.length_finRange).symm)) (i₂.cast (List.length_finRange).symm)
    have hmul : (incMatOf ℤ (List.finRange v) (matToBlocks M) *
        (incMatOf ℤ (List.finRange v) (matToBlocks M))ᵀ)
          (i₁.cast (List.length_finRange).symm) (i₂.cast (List.length_finRange).symm) =
        (M * Mᵀ) i₁ i₂ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr (matToBlocks_length M)) _ _ fun j ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hsub,
        Matrix.submatrix_apply, Matrix.submatrix_apply]; rfl
    rw [← hmul, hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    by_cases h : i₁ = i₂
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have h' : i₁.cast (List.length_finRange).symm ≠ i₂.cast (List.length_finRange).symm :=
        fun hEq ↦ h (Fin.ext (by simpa using congrArg Fin.val hEq))
      rw [Matrix.one_apply_ne h', Matrix.one_apply_ne h]
  · intro hgram
    refine {
      nodup_points := List.nodup_finRange v, subset_points := fun _ _ x _ ↦ List.mem_finRange x
      nonempty_blocks := fun B hB ↦ ?_, pairIndex_eq := fun {x y} _ _ hne ↦ ?_
      repNumber_eq := fun {x} _ ↦ ?_ }
    · rw [matToBlocks_def, List.mem_ofFn] at hB
      obtain ⟨j, rfl⟩ := hB; obtain ⟨i, hi⟩ := hnonempty j
      exact ⟨i, mem_vecToBlock_iff.mpr hi⟩
    · have hentry := congr_fun (congr_fun hgram x) y
      rw [zeroOneMatrix_mul_transpose_eq_matPairIndex] at hentry
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_ne hne,
        smul_eq_mul, mul_one, mul_zero, add_zero] at hentry
      rw [pairIndex_matToBlocks_eq]; exact Nat.cast_injective hentry
    · have hentry := congr_fun (congr_fun hgram x) x
      rw [zeroOneMatrix_mul_transpose_eq_matPairIndex] at hentry
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, add_sub_cancel] at hentry
      have hrep : matPairIndex M x x = matRepNum M x := by
        rw [matPairIndex_def, matRepNum_def]
        exact congrArg Finset.card (Finset.ext fun j ↦ by simp)
      rw [hrep] at hentry; rw [repNumber_matToBlocks_eq]; exact Nat.cast_injective hentry

/-- Existential form of the regular-PBD Gram matrix characterization (Theorem 3, corrected):
for a `0`-`1` integer matrix `M` with no all-zero column, `(List.finRange v, matToBlocks M)` is a
regular PBD for some `r, lam : ℕ` iff `M * Mᵀ = lam • J + (r - lam) • I` for some `r, lam : ℕ`. -/
theorem exists_isRegularPBD_matToBlocks_iff {v b : ℕ} (M : Matrix (Fin v) (Fin b) ℤ)
    [IsZeroOneMatrix M] (hnonempty : ∀ j : Fin b, ∃ i : Fin v, M i j = 1) :
    (∃ r lam : ℕ, IsRegularPBD (List.finRange v) (matToBlocks M) r lam) ↔
      ∃ r lam : ℕ, M * Mᵀ = (lam : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
        ((r : ℤ) - (lam : ℤ)) • (1 : Matrix (Fin v) (Fin v) ℤ) :=
  exists_congr fun r ↦ exists_congr fun lam ↦ isRegularPBD_matToBlocks_iff M hnonempty r lam

/-- Counterexample showing why the no-all-zero-column hypothesis is necessary in the regular-PBD
matrix characterization: appending an all-zero column preserves `M * Mᵀ = 1 • J + (2 - 1) • I` yet
produces an empty block `∅ ∈ matToBlocks M`, violating `IsOrderedDesign` and `IsRegularPBD`. -/
theorem exists_zeroOneMatrix_gram_eq_not_design :
    ∃ M : Matrix (Fin 3) (Fin 4) ℤ, IsZeroOneMatrix M ∧
      M * Mᵀ = (1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
        ((2 : ℤ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      ∅ ∈ matToBlocks M ∧ ¬ IsOrderedDesign (List.finRange 3) (matToBlocks M) ∧
      ∀ r lam, ¬ IsRegularPBD (List.finRange 3) (matToBlocks M) r lam := by
  let M : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 => 1 | _, _ => 0
  have h01 : IsZeroOneMatrix M := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  have hgram : M * Mᵀ = (1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
      ((2 : ℤ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;>
      (simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; simp [M])
  have hempty : (∅ : Finset (Fin 3)) ∈ matToBlocks M := by
    rw [matToBlocks_def, List.mem_ofFn]
    refine ⟨3, Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_⟩
    rw [mem_vecToBlock_iff, Matrix.col_apply] at hi; fin_cases i <;> simp [M] at hi
  have hnotDes : ¬ IsOrderedDesign (List.finRange 3) (matToBlocks M) := fun h ↦ by
    obtain ⟨_, hne⟩ := h.nonempty_blocks ∅ hempty; simp at hne
  exact ⟨M, h01, hgram, hempty, hnotDes, fun r lam h ↦ hnotDes h.toIsOrderedDesign⟩

/-- Strengthened counterexample to the unguarded regular-PBD matrix characterization: the `3 × 4`
`0`-`1` matrix `M` with `M * Mᵀ = 1 • J + (2 - 1) • I` (`r = 2 > 0`, `lam = 1 > 0`) cannot be
the incidence matrix of *any* ordered design `(Vs, Bs)` over *any* point type `α`, because
column `3` is all-zero. -/
theorem not_exists_orderedDesign_incMatOf_eq_zeroCol :
    ∃ M : Matrix (Fin 3) (Fin 4) ℤ, IsZeroOneMatrix M ∧
      M * Mᵀ = (1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
        ((2 : ℤ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      ∀ {α : Type*} (Vs : List α) (Bs : List (Finset α))
        (hv : Vs.length = 3) (hb : Bs.length = 4),
        (incMatOf ℤ Vs Bs).submatrix (Fin.cast hv.symm) (Fin.cast hb.symm) = M →
          ¬ IsOrderedDesign Vs Bs ∧ ∀ r lam, ¬ IsRegularPBD Vs Bs r lam := by
  let M : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 => 1 | _, _ => 0
  have h01 : IsZeroOneMatrix M := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  have hgram : M * Mᵀ = (1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
      ((2 : ℤ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      (simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; simp [M])
  refine ⟨M, h01, hgram, fun Vs Bs hv hb hmat ↦ ?_⟩
  have hnotDes : ¬ IsOrderedDesign Vs Bs := by
    intro hdes
    have h3 : (3 : ℕ) < Bs.length := hb ▸ by decide
    obtain ⟨x, hx⟩ := hdes.nonempty_blocks Bs[3] (List.getElem_mem h3)
    have hxV : x ∈ Vs := hdes.subset_points Bs[3] (List.getElem_mem h3) x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hxV
    have hi3 : i < 3 := hv ▸ hi
    have hentry := congr_fun (congr_fun hmat ⟨i, hi3⟩) (3 : Fin 4)
    rw [Matrix.submatrix_apply] at hentry
    have hmem : Vs[((⟨i, hi3⟩ : Fin 3).cast hv.symm : Fin Vs.length)] ∈
        Bs[((3 : Fin 4).cast hb.symm : Fin Bs.length)] := by
      simpa [hxi] using hx
    rw [incMatOf_apply_of_mem hmem] at hentry
    interval_cases i <;> simp [M] at hentry
  exact ⟨hnotDes, fun r lam hpbd ↦ hnotDes hpbd.toIsOrderedDesign⟩

/-- Counterexample showing that regular PBDs can have `lam = 0`. -/
theorem exists_regularPBD_lam_zero :
    IsRegularPBD ([0, 1] : List (Fin 2)) ([{0}, {1}] : List (Finset (Fin 2))) 1 0 := by
  exact {
    nodup_points := by decide
    subset_points := fun _ _ x _ ↦ by fin_cases x <;> decide
    nonempty_blocks := fun B hB ↦ by
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact ⟨0, by simp⟩
      · rcases List.mem_cons.mp hB' with rfl | hB''
        · exact ⟨1, by simp⟩
        · cases hB''
    pairIndex_eq := fun {x y} _ _ hne ↦ by
      rw [pairIndex_eq_card_filter]; revert x y hne; decide
    repNumber_eq := fun {x} _ ↦ by
      rw [repNumber_eq_card_filter]; revert x; decide }

/-- Explicit refutation of the positivity restriction `0 < r ∧ 0 < lam` in the regular-PBD matrix
characterization: `([0, 1], [{0}, {1}])` is a `(1, 0)`-regular PBD with `2` simple incomplete
blocks, yet no positive integers `r, lam` satisfy `N * Nᵀ = lam • J + (r - lam) • I`. -/
theorem exists_regularPBD_lam_zero_not_pos_gram :
    let Vs : List (Fin 2) := [0, 1]
    let Bs : List (Finset (Fin 2)) := [{0}, {1}]
    IsRegularPBD Vs Bs 1 0 ∧ IsSimpleBlocks Bs ∧ IsIncompleteBlocks Vs Bs ∧
      ¬ ∃ r lam : ℕ, 0 < r ∧ 0 < lam ∧
        incMatOf ℤ Vs Bs * (incMatOf ℤ Vs Bs)ᵀ =
          (lam : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) +
            ((r : ℤ) - (lam : ℤ)) • (1 : Matrix (Fin Vs.length) (Fin Vs.length) ℤ) := by
  let Vs : List (Fin 2) := [0, 1]
  let Bs : List (Finset (Fin 2)) := [{0}, {1}]
  refine ⟨exists_regularPBD_lam_zero, ⟨by decide⟩, ⟨fun B hB ↦ ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> decide
  · rintro ⟨r, lam, _, hlam, heq⟩
    have h01 := congr_arg (fun M : Matrix (Fin ([0, 1] : List (Fin 2)).length)
        (Fin ([0, 1] : List (Fin 2)).length) ℤ ↦ M 0 1) heq
    have hpair01 : pairIndex ([{0}, {1}] : List (Finset (Fin 2)))
        ([0, 1] : List (Fin 2))[(0 : Fin ([0, 1] : List (Fin 2)).length)]
        ([0, 1] : List (Fin 2))[(1 : Fin ([0, 1] : List (Fin 2)).length)] = 0 := by
      rw [pairIndex_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      fin_cases j <;> simp
    rw [incMatOf_mul_transpose_apply, hpair01] at h01
    simp only [Nat.cast_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero,
      add_zero] at h01
    omega

end SimpleMatrixProofs

end Papers.arxiv_2207_02728

end
