module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_07203.BiunitPairShifts

/-!
# Diheaps, Warp Equivalence to Heaps, and Non-Isomorphism

Formalization of the diheap theory at the end of Section 3 (`\label{sec:main}`) of
B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated semigroups*,
`arXiv:2209.07203v1` (2022-09-15), inside `namespace Papers.«arxiv-2209.07203»`.

## Main declarations

- **Diheaps (`Diheap`)**: `Papers.«arxiv-2209.07203».Diheap`,
  `Papers.«arxiv-2209.07203».Diheap.ext`, `Papers.«arxiv-2209.07203».instDiheapOfHeap`,
  `Papers.«arxiv-2209.07203».Diheap.toHeapOfAllBiunit`,
  `Papers.«arxiv-2209.07203».Diheap.isHeap_iff_forall_isBiunit`,
  `Papers.«arxiv-2209.07203».ternarEquivDiheap`, `Papers.«arxiv-2209.07203».instDiheapRev`,
  `Papers.«arxiv-2209.07203».instDiheapProd`, `Papers.«arxiv-2209.07203».instDiheapPi`.
- **Canonical diheap witnesses**: `Papers.«arxiv-2209.07203».Diheap.ofAddCommGroupSum`,
  `Papers.«arxiv-2209.07203».Diheap.ofAddCommGroupSum_br`,
  `Papers.«arxiv-2209.07203».Diheap.isBiunitPair_ofAddCommGroupSum`,
  `Papers.«arxiv-2209.07203».intAddDiheap`, `Papers.«arxiv-2209.07203».intAddDiheap_br`,
  `Papers.«arxiv-2209.07203».intOddDiheap`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_not_isAbelian`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_not_isHeap`.
- **Mate involution and warp equivalence to a heap**: `Papers.«arxiv-2209.07203».Diheap.mate`,
  `Papers.«arxiv-2209.07203».Diheap.isBiunitPair_mate`,
  `Papers.«arxiv-2209.07203».Diheap.mate_eq_iff`, `Papers.«arxiv-2209.07203».Diheap.mate_mate`,
  `Papers.«arxiv-2209.07203».Diheap.mate_involutive`,
  `Papers.«arxiv-2209.07203».Diheap.mate_bijective`, `Papers.«arxiv-2209.07203».Diheap.mate_br`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarHom`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarHom_apply`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_apply`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_symm_apply`,
  `Papers.«arxiv-2209.07203».Diheap.isWarp_mate`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap_br`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap_toSemiheap`,
  `Papers.«arxiv-2209.07203».Diheap.warpEquiv_twistedHeap`,
  `Papers.«arxiv-2209.07203».Diheap.exists_involutive_aut_warpEquiv_heap`,
  `Papers.«arxiv-2209.07203».Diheap.mate_eq_id_iff_all_isBiunit`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_eq_refl_iff_all_isBiunit`.
- **Non-isomorphism of non-heap diheaps with heaps**:
  `Papers.«arxiv-2209.07203».Diheap.not_injective_of_surjective_to_heap`,
  `Papers.«arxiv-2209.07203».Diheap.not_nonempty_ternarEquiv_of_not_isHeap`,
  `Papers.«arxiv-2209.07203».Diheap.exists_ternarEquiv_heap_iff`,
  `Papers.«arxiv-2209.07203».intAddDiheap_isEmpty_ternarEquiv_heap`,
  `Papers.«arxiv-2209.07203».intOddDiheap_isEmpty_ternarEquiv_heap`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_isEmpty_ternarEquiv_heap`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, `\label{sec:main}`,
lines 1120–1165):
- `\label{diheap}`: `Papers.«arxiv-2209.07203».Diheap`,
  `Papers.«arxiv-2209.07203».Diheap.ext`, `Papers.«arxiv-2209.07203».instDiheapOfHeap`,
  `Papers.«arxiv-2209.07203».Diheap.toHeapOfAllBiunit`,
  `Papers.«arxiv-2209.07203».Diheap.isHeap_iff_forall_isBiunit`,
  `Papers.«arxiv-2209.07203».ternarEquivDiheap`, `Papers.«arxiv-2209.07203».instDiheapRev`,
  `Papers.«arxiv-2209.07203».instDiheapProd`, `Papers.«arxiv-2209.07203».instDiheapPi`.
- `\label{ex:abeliandiheap}`: `Papers.«arxiv-2209.07203».Diheap.ofAddCommGroupSum`,
  `Papers.«arxiv-2209.07203».Diheap.ofAddCommGroupSum_br`,
  `Papers.«arxiv-2209.07203».Diheap.isBiunitPair_ofAddCommGroupSum`,
  `Papers.«arxiv-2209.07203».intAddDiheap`, `Papers.«arxiv-2209.07203».intAddDiheap_br`,
  `Papers.«arxiv-2209.07203».intOddDiheap`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_not_isAbelian`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_not_isHeap`.
- `\label{prop:equiv}` and remark (lines 1136–1151): `Papers.«arxiv-2209.07203».Diheap.mate`,
  `Papers.«arxiv-2209.07203».Diheap.isBiunitPair_mate`,
  `Papers.«arxiv-2209.07203».Diheap.mate_eq_iff`, `Papers.«arxiv-2209.07203».Diheap.mate_mate`,
  `Papers.«arxiv-2209.07203».Diheap.mate_involutive`,
  `Papers.«arxiv-2209.07203».Diheap.mate_bijective`, `Papers.«arxiv-2209.07203».Diheap.mate_br`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarHom`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarHom_apply`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_apply`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_symm_apply`,
  `Papers.«arxiv-2209.07203».Diheap.isWarp_mate`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap_br`,
  `Papers.«arxiv-2209.07203».Diheap.twistedHeap_toSemiheap`,
  `Papers.«arxiv-2209.07203».Diheap.warpEquiv_twistedHeap`,
  `Papers.«arxiv-2209.07203».Diheap.exists_involutive_aut_warpEquiv_heap`,
  `Papers.«arxiv-2209.07203».Diheap.mate_eq_id_iff_all_isBiunit`,
  `Papers.«arxiv-2209.07203».Diheap.mateTernarEquiv_eq_refl_iff_all_isBiunit`.
- Non-isomorphism Proposition (lines 1153–1162):
  `Papers.«arxiv-2209.07203».Diheap.not_injective_of_surjective_to_heap`,
  `Papers.«arxiv-2209.07203».Diheap.not_nonempty_ternarEquiv_of_not_isHeap`,
  `Papers.«arxiv-2209.07203».Diheap.exists_ternarEquiv_heap_iff`,
  `Papers.«arxiv-2209.07203».intAddDiheap_isEmpty_ternarEquiv_heap`,
  `Papers.«arxiv-2209.07203».intOddDiheap_isEmpty_ternarEquiv_heap`,
  `Papers.«arxiv-2209.07203».Diheap.prodAddDihedral_isEmpty_ternarEquiv_heap`.
-/

public section

namespace Papers.arxiv_2209_07203

universe u v

/-! ### Section 1: Definition and Basic Properties of Diheaps -/

/-- A *diheap* is a semiheap `D` in which every element belongs to a two-sided biunit pair:
`∀ a : D, ∃ b : D, IsBiunitPair a b`. -/
class Diheap (D : Type*) extends Semiheap D where
  /-- Every element `a` admits a partner `b` making `(a, b)` a two-sided biunit pair. -/
  exists_biunitPair : ∀ a : D, ∃ b : D, IsBiunitPair a b

/-- Two `Diheap` structures on `D` are equal iff their ternary brackets agree pointwise. -/
@[ext] theorem Diheap.ext {D : Type*} {d₁ d₂ : Diheap D}
    (h : ∀ a b c : D, @Ternar.br D d₁.toTernar a b c = @Ternar.br D d₂.toTernar a b c) :
    d₁ = d₂ := by
  cases d₁; cases d₂; congr; exact Semiheap.ext h

/-- Every `Heap` is canonically a `Diheap` with `(a, a)` as a biunit pair for every `a`. -/
scoped instance (priority := 50) instDiheapOfHeap {H : Type*} [Heap H] : Diheap H where
  exists_biunitPair a := ⟨a, Heap.isBiunit a⟩

namespace Diheap

/-- Promotes a `Diheap D` in which every element is a biunit to a `Heap D`. -/
@[expose, instance_reducible]
def toHeapOfAllBiunit {D : Type*} [Diheap D] (hbi : ∀ a : D, Semiheap.IsBiunit a) : Heap D where
  br_self_left a x := (hbi a).1 x
  br_self_right a x := (hbi a).2 x

/-- A diheap `D` extends to a `Heap` structure (preserving its `Semiheap`) iff every element of
`D` is a biunit. -/
theorem isHeap_iff_forall_isBiunit (D : Type*) [Diheap D] :
    (∃ h : Heap D, h.toSemiheap = ‹Diheap D›.toSemiheap) ↔ ∀ a : D, Semiheap.IsBiunit a := by
  refine ⟨?_, fun hbi ↦ ⟨toHeapOfAllBiunit hbi, rfl⟩⟩
  rintro ⟨h, hh⟩ a
  have hb := @Heap.isBiunit D h a
  rwa [hh] at hb

end Diheap

/-- Transfers a `Diheap` structure backwards along a `TernarEquiv`. -/
@[expose, instance_reducible]
def ternarEquivDiheap {S D : Type*} [Ternar S] [Diheap D] (e : TernarEquiv S D) : Diheap S where
  toSemiheap := e.injective.semiheap e fun a b c ↦ e.map_br a b c
  exists_biunitPair a := by
    obtain ⟨b, hb⟩ := Diheap.exists_biunitPair (e a)
    refine ⟨e.symm b, ?_⟩
    have hinv : e (e.symm b) = b := e.apply_symm_apply b
    have hmap : IsBiunitPair (e a) (e (e.symm b)) := by rwa [hinv]
    exact hmap.of_map_injective (f := e.toTernarHom) e.injective

/-- Reversed `Diheap` structure on `Ternar.Rev D`. -/
scoped instance instDiheapRev {D : Type*} [Diheap D] : Diheap (Ternar.Rev D) where
  exists_biunitPair a := by
    obtain ⟨b, hb⟩ := Diheap.exists_biunitPair a.unrev
    exact ⟨Ternar.Rev.mk b, (isBiunitPair_rev_mk_iff a.unrev b).2 hb.symm⟩

/-- Coordinatewise `Diheap` structure on `D₁ × D₂`. -/
scoped instance instDiheapProd {D₁ D₂ : Type*} [Diheap D₁] [Diheap D₂] :
    Diheap (D₁ × D₂) where
  exists_biunitPair p := by
    obtain ⟨b₁, hb₁⟩ := Diheap.exists_biunitPair p.1
    obtain ⟨b₂, hb₂⟩ := Diheap.exists_biunitPair p.2
    exact ⟨(b₁, b₂), (isBiunitPair_prod_iff p (b₁, b₂)).2 ⟨hb₁, hb₂⟩⟩

/-- Pointwise `Diheap` structure on dependent function types `∀ i, D i`. -/
scoped instance instDiheapPi {ι : Type*} {D : ι → Type*} [∀ i, Diheap (D i)] :
    Diheap (∀ i, D i) where
  exists_biunitPair f := by
    choose g hg using fun i ↦ Diheap.exists_biunitPair (f i)
    exact ⟨g, fun x ↦ funext fun i ↦ (hg i).1 (x i), fun x ↦ funext fun i ↦ (hg i).2 (x i)⟩

/-! ### Section 2: Additive Abelian Group Diheaps and Concrete Witnesses -/

namespace Diheap

/-- Every additive commutative group `A` carries a diheap structure with bracket
`⁅a, b, c⁆ = a + b + c` and biunit pairs `(a, -a)`. -/
@[expose, instance_reducible]
def ofAddCommGroupSum (A : Type*) [AddCommGroup A] : Diheap A where
  toSemiheap := Semiheap.ofAddCommGroupSum A
  exists_biunitPair a := ⟨-a, ⟨fun x ↦ by
      change a + (-a) + x = x
      simp,
    fun x ↦ by
      change x + a + (-a) = x
      simp [add_assoc]⟩⟩

/-- Evaluation of the ternary bracket on `Diheap.ofAddCommGroupSum A`. -/
theorem ofAddCommGroupSum_br {A : Type*} [AddCommGroup A] (a b c : A) :
    (ofAddCommGroupSum A).br a b c = a + b + c := rfl

/-- In `Diheap.ofAddCommGroupSum A`, `(a, -a)` is a two-sided biunit pair for every `a : A`. -/
theorem isBiunitPair_ofAddCommGroupSum {A : Type*} [AddCommGroup A] (a : A) :
    @IsBiunitPair A (ofAddCommGroupSum A).toTernar a (-a) :=
  ⟨fun x ↦ by rw [ofAddCommGroupSum_br]; simp,
   fun x ↦ by rw [ofAddCommGroupSum_br, add_assoc, add_neg_cancel, add_zero]⟩

end Diheap

/-- `Int.addSemiheap` (`⁅a, b, c⁆ = a + b + c`) as an abelian diheap that is not a heap. -/
@[expose, instance_reducible]
def intAddDiheap : Diheap ℤ := Diheap.ofAddCommGroupSum ℤ

/-- Evaluation of the bracket on `intAddDiheap`. -/
theorem intAddDiheap_br (a b c : ℤ) : intAddDiheap.br a b c = a + b + c := rfl

/-- `intOddSubsemiheap` as an abelian diheap possessing no biunit elements. -/
@[expose, instance_reducible]
def intOddDiheap : Diheap intOddSubsemiheap where
  exists_biunitPair a := ⟨intOddSubsemiheap_neg a, intOddSubsemiheap_isBiunitPair_neg a⟩

namespace Diheap

/-- Non-abelian, non-heap diheap on `ℤ × (ℤ × Bool)` formed as the product of `intAddDiheap`
and the non-abelian dihedral heap `Int.dihedralHeap`. -/
@[expose, instance_reducible]
def prodAddDihedral : Diheap (ℤ × (ℤ × Bool)) :=
  @instDiheapProd ℤ (ℤ × Bool) intAddDiheap (@instDiheapOfHeap (ℤ × Bool) Int.dihedralHeap)

/-- `Diheap.prodAddDihedral` is not abelian. -/
theorem prodAddDihedral_not_isAbelian :
    ¬ @Semiheap.IsAbelian (ℤ × (ℤ × Bool)) prodAddDihedral.toTernar := by
  intro hab
  let _ := Int.dihedralHeap
  exact Int.not_isAbelian_dihedralHeap
    ⟨fun a b c ↦ congrArg Prod.snd (hab.br_comm (0, a) (0, b) (0, c))⟩

/-- `Diheap.prodAddDihedral` is not a heap (`(1, (0, false))` is not a biunit). -/
theorem prodAddDihedral_not_isHeap :
    ¬ ∀ p : ℤ × (ℤ × Bool), @Semiheap.IsBiunit (ℤ × (ℤ × Bool)) prodAddDihedral.toTernar p := by
  intro hbi
  have h0 := (hbi (1, (0, false))).1 (0, (0, false))
  have hfst := congrArg Prod.fst h0
  change (1 : ℤ) + 1 + 0 = 0 at hfst
  omega

end Diheap

/-! ### Section 3: Mate Automorphism and Warp Equivalence to a Heap -/

namespace Diheap

section MateWarp

variable {D : Type*} [Diheap D]

/-- The unique biunit partner `â : D` of an element `a : D` in a diheap, characterized by
`IsBiunitPair a (mate a)`. -/
@[expose]
noncomputable def mate (a : D) : D :=
  Classical.choose (Diheap.exists_biunitPair a)

/-- `(a, Diheap.mate a)` is a two-sided biunit pair for every `a : D`. -/
@[simp]
theorem isBiunitPair_mate (a : D) : IsBiunitPair a (mate a) :=
  Classical.choose_spec (Diheap.exists_biunitPair a)

/-- Characterization `mate a = b ↔ IsBiunitPair a b` in a diheap. -/
theorem mate_eq_iff {a b : D} : mate a = b ↔ IsBiunitPair a b :=
  ⟨fun h ↦ h ▸ isBiunitPair_mate a, fun hab ↦ (isBiunitPair_mate a).eq_of_left hab⟩

/-- `Diheap.mate` is an involution: `mate (mate a) = a`. -/
@[simp, grind =]
theorem mate_mate (a : D) : mate (mate a) = a :=
  mate_eq_iff.2 (isBiunitPair_mate a).symm

/-- Function-level involutivity of `Diheap.mate`. -/
theorem mate_involutive : Function.Involutive (mate : D → D) := mate_mate

/-- `Diheap.mate` is bijective. -/
theorem mate_bijective : Function.Bijective (mate : D → D) := mate_involutive.bijective

/-- `Diheap.mate` is a ternary bracket endomorphism: `mate ⁅a, b, c⁆ = ⁅mate a, mate b, mate c⁆`. -/
@[simp, grind =]
theorem mate_br (a b c : D) :
    mate (Ternar.br a b c) = Ternar.br (mate a) (mate b) (mate c) :=
  mate_eq_iff.2 ((isBiunitPair_mate a).br (isBiunitPair_mate b) (isBiunitPair_mate c))

variable (D) in
/-- `Diheap.mate` bundled as a semiheap endomorphism `TernarHom D D`. -/
@[expose]
noncomputable def mateTernarHom : TernarHom D D where
  toFun := mate
  map_br' := mate_br

@[simp, grind =]
theorem mateTernarHom_apply (a : D) : mateTernarHom D a = mate a := rfl

variable (D) in
/-- `Diheap.mate` bundled as an involutive semiheap automorphism `TernarEquiv D D`. -/
@[expose]
noncomputable def mateTernarEquiv : TernarEquiv D D where
  toFun := mate
  invFun := mate
  left_inv := mate_mate
  right_inv := mate_mate
  map_br' := mate_br

@[simp, grind =]
theorem mateTernarEquiv_apply (a : D) : mateTernarEquiv D a = mate a := rfl

@[simp, grind =]
theorem mateTernarEquiv_symm_apply (a : D) : (mateTernarEquiv D).symm a = mate a := rfl

variable (D) in
/-- The involutive semiheap automorphism `Diheap.mate` is a warp on `D`. -/
theorem isWarp_mate : IsWarp (mate : D → D) := by
  intro a b c
  rw [mate_br, mate_mate]

variable (D) in
/-- Twisting a diheap `D` by its involutive mate automorphism `ψ := Diheap.mate` yields a `Heap`
structure `D_ψ` on `D`. -/
@[expose, instance_reducible]
noncomputable def twistedHeap : Heap D :=
  { (isWarp_mate D).toSemiheap with
    br_self_left a x := by
      rw [(isWarp_mate D).toSemiheap_br]
      exact (isBiunitPair_mate a).1 x
    br_self_right a x := by
      rw [(isWarp_mate D).toSemiheap_br]
      exact (isBiunitPair_mate a).symm.2 x }

/-- Evaluation of the ternary bracket on `Diheap.twistedHeap D`. -/
theorem twistedHeap_br (a b c : D) :
    (twistedHeap D).br a b c = Ternar.br a (mate b) c := rfl

/-- The underlying semiheap of `Diheap.twistedHeap D` equals the `Diheap.mate`-twist of `D`. -/
theorem twistedHeap_toSemiheap :
    (twistedHeap D).toSemiheap = (isWarp_mate D).toSemiheap := rfl

variable (D) in
/-- Every diheap `D` is warp equivalent to the heap `Diheap.twistedHeap D`. -/
theorem warpEquiv_twistedHeap :
    WarpEquiv ‹Diheap D›.toSemiheap (twistedHeap D).toSemiheap :=
  Relation.ReflTransGen.single
    ⟨(mateTernarEquiv D).toEquiv, isWarp_mate D, rfl⟩

variable (D) in
/-- Every diheap `D` admits an involutive semiheap automorphism `ψ : TernarEquiv D D` that is a
warp on `D` and twists `D` into a heap `H` warp equivalent to `D`. -/
theorem exists_involutive_aut_warpEquiv_heap :
    ∃ (ψ : TernarEquiv D D) (hψ : IsWarp (ψ : D → D)) (H : Heap D),
      Function.Involutive ψ ∧
        H.toSemiheap = hψ.toSemiheap ∧
        WarpEquiv ‹Diheap D›.toSemiheap H.toSemiheap :=
  ⟨mateTernarEquiv D, isWarp_mate D, twistedHeap D,
    mate_involutive, twistedHeap_toSemiheap, warpEquiv_twistedHeap D⟩

variable (D) in
/-- The mate automorphism `Diheap.mate : D → D` is the identity map iff `D` is a heap. -/
theorem mate_eq_id_iff_all_isBiunit :
    (mate : D → D) = _root_.id ↔ ∀ a : D, Semiheap.IsBiunit a := by
  refine ⟨fun hm a ↦ ?_, fun hbi ↦ funext fun a ↦ mate_eq_iff.2 (hbi a)⟩
  have hid := isBiunitPair_mate a
  rwa [congrFun hm a] at hid

variable (D) in
/-- `Diheap.mateTernarEquiv D = TernarEquiv.refl D` iff `D` is a heap. -/
theorem mateTernarEquiv_eq_refl_iff_all_isBiunit :
    mateTernarEquiv D = TernarEquiv.refl D ↔ ∀ a : D, Semiheap.IsBiunit a := by
  refine ⟨fun h ↦ (mate_eq_id_iff_all_isBiunit D).1 (congrArg DFunLike.coe h), fun hbi ↦ ?_⟩
  ext a
  exact (mate_eq_iff.2 (hbi a))

end MateWarp

/-! ### Section 4: Non-Isomorphism of Non-Heap Diheaps with Heaps -/

section NonIsoHeap

/-- If `D` is a diheap that is not a heap and `H` is a heap, then no surjective semiheap
homomorphism `f : D → H` is injective (since `f a = f (mate a)` for any non-biunit `a : D`). -/
theorem not_injective_of_surjective_to_heap {D : Type u} {H : Type v} [Diheap D] [Heap H]
    (hnot : ¬ ∀ a : D, Semiheap.IsBiunit a) {f : TernarHom D H}
    (hsurj : Function.Surjective f) : ¬ Function.Injective f := by
  intro hinj
  apply hnot
  intro a
  have hpair : IsBiunitPair (f a) (f (mate a)) :=
    (isBiunitPair_mate a).map_of_surjective hsurj
  have hbi : Semiheap.IsBiunit (f a) := Heap.isBiunit (f a)
  have heq : f (mate a) = f a := hpair.eq_of_left hbi
  have hma : mate a = a := hinj heq
  have hid := isBiunitPair_mate a
  rwa [hma] at hid

/-- A diheap `D` that is not a heap admits no `TernarEquiv` to any heap `H`. -/
theorem not_nonempty_ternarEquiv_of_not_isHeap {D : Type u} {H : Type v} [Diheap D] [Heap H]
    (hnot : ¬ ∀ a : D, Semiheap.IsBiunit a) : IsEmpty (TernarEquiv D H) :=
  ⟨fun e ↦ not_injective_of_surjective_to_heap hnot (f := e.toTernarHom) e.surjective e.injective⟩

/-- Considered as semiheaps, a diheap `D` is isomorphic to a heap if and only if `D` is itself
a heap. -/
theorem exists_ternarEquiv_heap_iff (D : Type u) [Diheap D] :
    (∃ h : Heap D, h.toSemiheap = ‹Diheap D›.toSemiheap) ↔
      ∃ (H : Type u) (_ : Heap H), Nonempty (TernarEquiv D H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    let e : @TernarEquiv D D ‹Diheap D›.toTernar h.toTernar :=
      @TernarEquiv.mk D D ‹Diheap D›.toTernar h.toTernar (Equiv.refl D) fun a b c ↦ by
        exact congrFun (congrFun (congrFun (congrArg (fun s : Semiheap D ↦ s.br) hh.symm) a) b) c
    exact ⟨D, h, ⟨e⟩⟩
  · rintro ⟨H, hH, ⟨e⟩⟩
    refine (isHeap_iff_forall_isBiunit D).2 ?_
    by_contra hnot
    exact (@not_nonempty_ternarEquiv_of_not_isHeap D H _ hH hnot).false e

end NonIsoHeap

end Diheap

/-- `intAddDiheap` is not isomorphic as a semiheap to any heap. -/
theorem intAddDiheap_isEmpty_ternarEquiv_heap {H : Type v} [Heap H] :
    @IsEmpty (@TernarEquiv ℤ H intAddDiheap.toTernar _) := by
  let _ := intAddDiheap
  exact Diheap.not_nonempty_ternarEquiv_of_not_isHeap fun hall ↦
    Int.not_isHeap_addSemiheap ((Diheap.isHeap_iff_forall_isBiunit ℤ).2 hall)

/-- `intOddDiheap` is not isomorphic as a semiheap to any heap. -/
theorem intOddDiheap_isEmpty_ternarEquiv_heap {H : Type v} [Heap H] :
    @IsEmpty (@TernarEquiv intOddSubsemiheap H intOddDiheap.toTernar _) := by
  let _ := intOddDiheap
  exact Diheap.not_nonempty_ternarEquiv_of_not_isHeap fun hall ↦
    intOddSubsemiheap_not_isBiunit ⟨1, ⟨0, rfl⟩⟩ (hall ⟨1, ⟨0, rfl⟩⟩)

namespace Diheap

/-- The non-abelian non-heap diheap `Diheap.prodAddDihedral` is not isomorphic as a semiheap to
any heap. -/
theorem prodAddDihedral_isEmpty_ternarEquiv_heap {H : Type v} [Heap H] :
    @IsEmpty (@TernarEquiv (ℤ × (ℤ × Bool)) H prodAddDihedral.toTernar _) := by
  let _ := prodAddDihedral
  exact Diheap.not_nonempty_ternarEquiv_of_not_isHeap prodAddDihedral_not_isHeap

end Diheap

end Papers.arxiv_2209_07203
