module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Zify

/-!
# General Bounds for FWS and MWS Codes under Coordinate-Wise Weight Functions

This module formalizes Sections 2 and 3 of Alderson–Morine (`arXiv:2207.08031v3`), establishing
general cardinality bounds on weight sets, characterizations of $\mu$-FWS and $\mu$-MWS codes,
general length bounds, and necessary and sufficient conditions for the existence of $[n, k]_q$
$\mu$-FWS codes.

## Main declarations

* `ncard_weightSet_univ_le`, `weightSet_univ_eq_Icc_of_elemWeightSet`,
  `isFWS_iff_ncard_weightSet_eq`, `ncard_weightSet_le_of_finrank`, `maxWeightSetCard_le`,
  `maxWeightSetCardAtLen_le_maxWeightSetCard`: weight-set cardinality bounds and extremal
  parameter inequalities.
* `isFWS_iff_Icc_subset`, `isMWS_iff_lines`, `maxElemWeight_hamming`,
  `lineMaxWeightCard_hamming`: interval and 1-dimensional subspace characterizations of $\mu$-FWS
  and $\mu$-MWS codes, and the Hamming specialization $m = 1 = \Delta$.
* `mul_le_maxWeightSetCard_of_isFWS`, `mul_eq_of_isFWS_of_isMWS`,
  `length_eq_div_of_isFWS_of_isMWS`, `length_eq_rat_of_isFWS_of_isMWS`,
  `card_sub_one_le_ncard_weightSet_mul`, `card_sub_one_div_le_ncard_weightSet`,
  `card_sub_one_eq_and_ncard_weightSet_eq_iff`,
  `card_sub_one_div_eq_and_ncard_weightSet_eq_iff`: general code-length and fiber-counting
  bounds, together with equality characterizations (now including $0 \in \mathcal{C}$ in `v3`).
* `isFullLength_of_isFWS`, `general_fws_basis_property`, `card_le_geomSum_of_isFWS`,
  `exists_isFWS_iff`, `maxFWSLength_eq`, `eq_of_isFWS_of_isMWS_of_one_le`, `eq_of_isFWS_of_isMWS`:
  basis-support bound, geometric-sum length upper bound, exact existence threshold and maximum
  length $N(\mu, k, q)$ for $\mu$-FWS codes, and classification of simultaneous $\mu$-FWS and
  $\mu$-MWS codes.

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex` (Sections 2–3, lines 146–473):
  `eqn: compare L(kq) and L(nkq)`,
  `prop: Maximum Weight Spectrum and Full Weight Spectrum Codes`, the remark following
  `defn: linear MWS codes general`, `lem: bounds on length in general case`,
  `lem: more bounds on length in general case`, `lem: General FWS basis property`,
  `thm: ub2 length of General FWS`, `thm: General FWS necessary and sufficient`, and
  `cor: FWS and MWS`.

## Formalization Notes

One statement discrepancy remaining in `arXiv:2207.08031v3` is repaired here (see also
`Papers/arxiv_2207_08031/Errata.lean`):
* `cor: FWS and MWS`: requires $w_\mu(\mathbb{F}_q) = \{1, \dots, m\}$ and $k \ge 2$ for
  $m = q - 1$ (for $k = 1$, $\Delta = m$ and $n = 1 = (q^1 - 1)/(q - 1)$ hold without forcing
  $m = q - 1$).
-/

public section

open Finset Function Matrix Set TauCeti

namespace Papers.arxiv_2207_08031

/-! ### 1. Weight-set bounds, FWS/MWS characterizations, and Hamming specialization -/

section GeneralSpectrum

variable {A F ι : Type*}

private lemma ncard_Icc_one (N : ℕ) : (Set.Icc 1 N).ncard = N := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [← Finset.coe_Icc 1 N, Set.ncard_coe_finset, Nat.card_Icc]
    omega

/-- Every weight in `weightSet w Set.univ` lies in
`Set.Icc 1 (Fintype.card ι * maxElemWeight w)`. -/
theorem weightSet_univ_subset_Icc [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) :
    weightSet w (Set.univ : Set (ι → A)) ⊆ Set.Icc 1 (Fintype.card ι * maxElemWeight w) :=
  weightSet_subset_Icc hw Set.univ

/-- Any code `C ⊆ ι → A` has weight set cardinality at most
`Fintype.card ι * maxElemWeight w`. -/
theorem ncard_weightSet_le [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) (C : Set (ι → A)) :
    (weightSet w C).ncard ≤ Fintype.card ι * maxElemWeight w := by
  calc
    (weightSet w C).ncard
      ≤ (Set.Icc 1 (Fintype.card ι * maxElemWeight w)).ncard :=
          Set.ncard_le_ncard (weightSet_subset_Icc hw C) (Set.finite_Icc _ _)
    _ = Fintype.card ι * maxElemWeight w := ncard_Icc_one _

/-- For a coordinate weight function `w` over a finite alphabet `A`, the ambient weight set
`weightSet w Set.univ` has cardinality at most `Fintype.card ι * maxElemWeight w`. -/
theorem ncard_weightSet_univ_le [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) :
    (weightSet w (Set.univ : Set (ι → A))).ncard ≤ Fintype.card ι * maxElemWeight w :=
  ncard_weightSet_le hw Set.univ

/-- When `elemWeightSet w = Set.Icc 1 m`, `maxElemWeight w = m` (including `m = 0`). -/
theorem maxElemWeight_eq_of_elemWeightSet_eq_Icc_any [Zero A] {w : A → ℕ} {m : ℕ}
    (helem : elemWeightSet w = Set.Icc 1 m) :
    maxElemWeight w = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [maxElemWeight_def, helem]; simp
  · exact maxElemWeight_eq_of_elemWeightSet_eq_Icc hm helem

/-- In a nontrivial alphabet with `elemWeightSet w = Set.Icc 1 m`, `1 ≤ m`. -/
theorem one_le_of_elemWeightSet_eq_Icc [Zero A] [Nontrivial A] {w : A → ℕ} {m : ℕ}
    (helem : elemWeightSet w = Set.Icc 1 m) : 1 ≤ m := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hmem : w a ∈ Set.Icc 1 m := by rw [← helem]; exact mem_elemWeightSet.mpr ⟨a, ha, rfl⟩
  exact le_trans hmem.1 hmem.2

private lemma coordWeight_le_card_mul_of_elemWeightSet [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) (x : ι → A) :
    coordWeight w x ≤ Fintype.card ι * m := by
  rw [coordWeight_apply]
  calc
    ∑ i : ι, w (x i) ≤ ∑ _i : ι, m := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : x i = 0
      · simp [hi, hw.map_zero]
      · have hmem : w (x i) ∈ Set.Icc 1 m := by
          rw [← helem]; exact mem_elemWeightSet.mpr ⟨x i, hi, rfl⟩
        exact hmem.2
    _ = Fintype.card ι * m := by simp

/-- If `w` is a coordinate weight function with `elemWeightSet w = Set.Icc 1 m`, then
`weightSet w Set.univ = Set.Icc 1 (Fintype.card ι * m)`. -/
theorem weightSet_univ_eq_Icc_of_elemWeightSet [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) :
    weightSet w (Set.univ : Set (ι → A)) = Set.Icc 1 (Fintype.card ι * m) := by
  ext d
  rw [mem_weightSet]
  constructor
  · rintro ⟨c, -, hc0, rfl⟩
    exact ⟨(coordWeight_pos_iff hw).mpr hc0, coordWeight_le_card_mul_of_elemWeightSet hw helem c⟩
  · rintro ⟨hd1, hdle⟩
    have hmpos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hdle; omega
    have hn : 0 < Fintype.card ι :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hdle; omega
    let q := (d - 1) / m
    let r := (d - 1) % m
    have hqr : q * m + r = d - 1 := by rw [mul_comm]; exact Nat.div_add_mod (d - 1) m
    have hrlt : r < m := Nat.mod_lt (d - 1) hmpos
    have hqlt : q < Fintype.card ι :=
      (Nat.mul_lt_mul_right hmpos).mp (by omega : q * m < Fintype.card ι * m)
    obtain ⟨am, -, hwam⟩ := mem_elemWeightSet.mp (by rw [helem]; exact ⟨hmpos, le_rfl⟩)
    obtain ⟨ar, -, hwar⟩ := mem_elemWeightSet.mp (by rw [helem]; exact ⟨Nat.succ_pos r, hrlt⟩)
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let y : Fin (Fintype.card ι) → A := fun j ↦
      if j.1 < q then am else if j.1 = q then ar else 0
    have hwy : coordWeight w y = d := by
      rw [coordWeight_apply]
      have hsum : ∑ j : Fin (Fintype.card ι), w (y j) =
          ∑ j : Fin (Fintype.card ι), ((if j.1 < q then m else 0) +
            (if j.1 = q then r + 1 else 0)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j.1 < q
        · simp [y, h1, Nat.ne_of_lt h1, hwam]
        · by_cases h2 : j.1 = q
          · simp [y, h2, hwar]
          · simp [y, h1, h2, hw.map_zero]
      rw [hsum, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin (Fintype.card ι), (if j.1 < q then m else 0) = q * m := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        congr 1
        conv_rhs => rw [← Finset.card_range q]
        exact Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, lt_trans (Finset.mem_range.mp hi) hqlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      have h2 : ∑ j : Fin (Fintype.card ι), (if j.1 = q then r + 1 else 0) = r + 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hsing : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ j.1 = q) =
            {⟨q, hqlt⟩} := by ext j; simp [Fin.ext_iff]
        rw [hsing, Finset.card_singleton, one_mul]
      rw [h1, h2]
      omega
    refine ⟨y ∘ e, Set.mem_univ _, ?_, ?_⟩
    · rw [← coordWeight_pos_iff hw, coordWeight_comp_equiv, hwy]
      exact hd1
    · rw [coordWeight_comp_equiv, hwy]

/-- If `w` is a coordinate weight function with `elemWeightSet w = Set.Icc 1 m`, then
`(weightSet w Set.univ).ncard = Fintype.card ι * m`. -/
theorem ncard_weightSet_univ_eq [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) :
    (weightSet w (Set.univ : Set (ι → A))).ncard = Fintype.card ι * m := by
  rw [weightSet_univ_eq_Icc_of_elemWeightSet hw helem, ncard_Icc_one]

/-- If `w` is a coordinate weight function with `elemWeightSet w = Set.Icc 1 m`, then a code
`C ⊆ ι → A` satisfies `IsFWS w C` iff `(weightSet w C).ncard = Fintype.card ι * m`. -/
theorem isFWS_iff_ncard_weightSet_eq [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    (C : Set (ι → A)) :
    IsFWS w C ↔ (weightSet w C).ncard = Fintype.card ι * m := by
  rw [isFWS_iff]
  have huniv := weightSet_univ_eq_Icc_of_elemWeightSet (A := A) (ι := ι) hw helem
  have hfin : (weightSet w (Set.univ : Set (ι → A))).Finite := by
    rw [huniv]; exact Set.finite_Icc _ _
  have hsub : weightSet w C ⊆ weightSet w (Set.univ : Set (ι → A)) :=
    weightSet_mono w (Set.subset_univ C)
  constructor
  · intro h; rw [h, huniv, ncard_Icc_one]
  · intro h; refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin; rw [h, huniv, ncard_Icc_one]

/-- When `w` is a coordinate weight function with `elemWeightSet w = Set.Icc 1 m`, a code
`C ⊆ ι → A` satisfies `IsFWS w C` iff every `d ∈ Set.Icc 1 (Fintype.card ι * m)` lies in
`weightSet w C`. -/
theorem isFWS_iff_Icc_subset [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    (C : Set (ι → A)) :
    IsFWS w C ↔ ∀ d ∈ Set.Icc 1 (Fintype.card ι * m), d ∈ weightSet w C := by
  rw [isFWS_iff, weightSet_univ_eq_Icc_of_elemWeightSet hw helem]
  constructor
  · intro h d hd; rw [h]; exact hd
  · intro h; refine Set.Subset.antisymm ?_ h
    intro d hd
    rw [← weightSet_univ_eq_Icc_of_elemWeightSet (A := A) (ι := ι) hw helem]
    exact weightSet_mono w (Set.subset_univ C) hd

private lemma finset_card_biUnion_eq_sum_iff {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card = ∑ a ∈ s, (f a).card ↔
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hcard := Finset.card_union_add_card_inter (f a) (s.biUnion f)
    have hle : (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    have hdisj_iff : Disjoint (f a) (s.biUnion f) ↔ ∀ y ∈ s, Disjoint (f a) (f y) := by
      constructor
      · intro h y hy
        rw [Finset.disjoint_left] at h ⊢
        exact fun x hxa hxy ↦ h hxa (Finset.mem_biUnion.mpr ⟨y, hy, hxy⟩)
      · intro h
        rw [Finset.disjoint_left]
        intro x hxa hxs
        obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hxs
        exact Finset.disjoint_left.mp (h y hy) hxa hxy
    constructor
    · intro heq
      have hinter : (f a ∩ s.biUnion f).card = 0 := by omega
      have hdisj := hdisj_iff.mp
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter))
      have hih := ih.mp (by omega)
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hdisj y hy'
      · exact (hdisj x hx').symm
      · exact hih x hx' y hy' hxy
    · intro h
      have hdisj : Disjoint (f a) (s.biUnion f) := hdisj_iff.mpr fun y hy ↦
        h a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
          (fun heq ↦ has (heq ▸ hy))
      have hinter : (f a ∩ s.biUnion f).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
      have hsub : (s.biUnion f).card = ∑ x ∈ s, (f x).card :=
        ih.mpr fun x hx y hy hxy ↦
          h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      omega

private noncomputable def lineOfPoint {F ι : Type*} [Field F] (C : LinearCode F ι)
    (p : Projectivization F C) : Submodule F (ι → F) :=
  p.submodule.map C.subtype

private lemma lineOfPoint_mem {F ι : Type*} [Field F] (C : LinearCode F ι)
    (p : Projectivization F C) :
    lineOfPoint C p ≤ C ∧ Module.finrank F (lineOfPoint C p) = 1 := by
  refine ⟨fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2, ?_⟩
  rw [lineOfPoint, Submodule.finrank_map_subtype_eq]
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.submodule_mk, finrank_span_singleton hv]

private lemma lineOfPoint_injective {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Function.Injective (lineOfPoint C) := by
  intro p₁ p₂ hp
  have hsub : p₁.submodule = p₂.submodule :=
    Submodule.map_injective_of_injective C.injective_subtype hp
  induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk] at hsub
  have hv1 : v₁ ∈ Submodule.span F {v₂} := by
    rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton v₁)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv1
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨a, ha⟩

private lemma range_lineOfPoint {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) :
    Set.range (lineOfPoint C) =
      {L : Submodule F (ι → F) | L ≤ C ∧ Module.finrank F L = 1} := by
  ext L
  constructor
  · rintro ⟨p, rfl⟩; exact lineOfPoint_mem C p
  · rintro ⟨hLC, hL1⟩
    have hLne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL1; omega
    obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    let v : C := ⟨u, hLC huL⟩
    have hv0 : v ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
    refine ⟨Projectivization.mk F v hv0, ?_⟩
    rw [lineOfPoint, Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
    change Submodule.span F {u} = L
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u L).mpr huL)
      (by rw [finrank_span_singleton hu0, hL1])

private lemma weightSet_eq_iUnion_lines {F ι : Type*} [Field F] [Fintype ι]
    (w : F → ℕ) (C : LinearCode F ι) :
    weightSet w (C : Set (ι → F)) =
      ⋃ L ∈ {L : Submodule F (ι → F) | L ≤ C ∧ Module.finrank F L = 1},
        weightSet w (L : Set (ι → F)) := by
  ext d
  simp only [Set.mem_iUnion, exists_prop, mem_weightSet, SetLike.mem_coe]
  constructor
  · rintro ⟨c, hcC, hc0, rfl⟩
    exact ⟨Submodule.span F {c},
      ⟨(Submodule.span_singleton_le_iff_mem c C).mpr hcC, finrank_span_singleton hc0⟩,
      c, Submodule.subset_span (Set.mem_singleton c), hc0, rfl⟩
  · rintro ⟨L, ⟨hLC, -⟩, c, hcL, hc0, rfl⟩
    exact ⟨c, hLC hcL, hc0, rfl⟩

private lemma ncard_weightSet_line_le {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    (w : F → ℕ) {C L : LinearCode F ι} (_hLC : L ≤ C) (hL1 : Module.finrank F L = 1) :
    (weightSet w (L : Set (ι → F))).ncard ≤ lineMaxWeightCard F w (Module.finrank F C) := by
  have hLne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL1; omega
  obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  have hsp : Submodule.span F {u} = L :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u L).mpr huL)
      (by rw [finrank_span_singleton hu0, hL1])
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have heq : weightSet w (L : Set (ι → F)) =
      weightSet w (Submodule.span F {u ∘ e} : Set (Fin (Fintype.card ι) → F)) := by
    rw [← hsp]
    have hre : TauCeti.reindex (Submodule.span F {u}) e = Submodule.span F {u ∘ e} := by
      ext y
      simp only [TauCeti.mem_reindex, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, ⟨a, rfl⟩, hxy⟩
        exact ⟨a, funext fun j ↦ by simpa [Pi.smul_apply] using hxy j⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a • u, ⟨a, rfl⟩, fun _ ↦ rfl⟩
    rw [← hre, weightSet_reindex]
  rw [heq]
  have hdim_le : Module.finrank F C ≤ Fintype.card ι := by
    calc
      Module.finrank F C ≤ Module.finrank F (ι → F) := Submodule.finrank_le C
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card F
  exact ncard_weightSet_span_singleton_le_lineMaxWeightCard w hdim_le (u ∘ e)

private lemma ncard_lines_eq {F ι : Type*} [Field F] [Fintype F] [Finite ι]
    (C : LinearCode F ι) :
    ({L : Submodule F (ι → F) | L ≤ C ∧ Module.finrank F L = 1}).ncard =
      (Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1) := by
  have hcardP : (Set.univ : Set (Projectivization F C)).ncard =
      (Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1) := by
    rw [Set.ncard_univ, Projectivization.card_of_finrank F C (rfl : Module.finrank F C = _),
      Nat.card_eq_fintype_card, pow_sub_one_div_eq_geomSum Fintype.one_lt_card]
  rw [← range_lineOfPoint C, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ (lineOfPoint_injective C), hcardP]

private lemma lines_biUnion_setup {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (w : F → ℕ) (C : LinearCode F ι) :
    ∃ (Lines : Set (Submodule F (ι → F))) (hfinL : Lines.Finite)
      (f : Submodule F (ι → F) → Finset ℕ),
      Lines = {L : Submodule F (ι → F) | L ≤ C ∧ Module.finrank F L = 1} ∧
      weightSet w (C : Set (ι → F)) = ↑(hfinL.toFinset.biUnion f) ∧
      (∀ L : Submodule F (ι → F), ↑(f L) = weightSet w (L : Set (ι → F))) ∧
      (∀ L ∈ hfinL.toFinset, (f L).card ≤ lineMaxWeightCard F w (Module.finrank F C)) ∧
      hfinL.toFinset.card =
        (Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1) := by
  classical
  let Lines : Set (Submodule F (ι → F)) := {L | L ≤ C ∧ Module.finrank F L = 1}
  have hfinL : Lines.Finite := by
    change ({L : Submodule F (ι → F) | L ≤ C ∧ Module.finrank F L = 1}).Finite
    rw [← range_lineOfPoint C]
    exact Set.finite_range _
  have hfinW : ∀ L : Submodule F (ι → F), (weightSet w (L : Set (ι → F))).Finite := fun L ↦ by
    rw [weightSet_def]
    exact (Set.toFinite ((L : Set (ι → F)) \ {0})).image (coordWeight w)
  let f : Submodule F (ι → F) → Finset ℕ := fun L ↦ (hfinW L).toFinset
  have hf_eq : ∀ L : Submodule F (ι → F), ↑(f L) = weightSet w (L : Set (ι → F)) := fun L ↦
    Set.Finite.coe_toFinset (hfinW L)
  refine ⟨Lines, hfinL, f, rfl, ?_, hf_eq, ?_, ?_⟩
  · rw [weightSet_eq_iUnion_lines w C]
    ext d
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨L, hL, hd⟩ ↦ ⟨L, hfinL.mem_toFinset.mpr hL, by rwa [← Finset.mem_coe, hf_eq L]⟩,
      fun ⟨L, hLs, hd⟩ ↦ ⟨L, hfinL.mem_toFinset.mp hLs, by rwa [← hf_eq L]⟩⟩
  · intro L hLs
    have hL : L ∈ Lines := hfinL.mem_toFinset.mp hLs
    rw [← Set.ncard_coe_finset, hf_eq L]
    exact ncard_weightSet_line_le w hL.1 hL.2
  · rw [← Set.ncard_eq_toFinset_card Lines hfinL]
    exact ncard_lines_eq C

/-- For any `w : F → ℕ` and any linear code `C : LinearCode F ι` over a finite field `F`,
`(weightSet w (C : Set (ι → F))).ncard` is at most
`((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
lineMaxWeightCard F w (Module.finrank F C)`. -/
theorem ncard_weightSet_le_of_finrank [Field F] [Fintype F] [Fintype ι]
    (w : F → ℕ) (C : LinearCode F ι) :
    (weightSet w (C : Set (ι → F))).ncard ≤
      ((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
        lineMaxWeightCard F w (Module.finrank F C) := by
  classical
  obtain ⟨_, hfinL, f, -, huni, -, hleΔ, hscard⟩ := lines_biUnion_setup w C
  rw [huni, Set.ncard_coe_finset, ← hscard]
  calc
    (hfinL.toFinset.biUnion f).card ≤ ∑ L ∈ hfinL.toFinset, (f L).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ hfinL.toFinset, lineMaxWeightCard F w (Module.finrank F C) :=
        Finset.sum_le_sum hleΔ
    _ = hfinL.toFinset.card * lineMaxWeightCard F w (Module.finrank F C) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- For any `w : F → ℕ`, the set of weight-set cardinalities of full-length `k`-dimensional linear
codes over a finite field `F` is bounded above. -/
theorem bddAbove_weightSetCard (F : Type*) [Field F] [Finite F] (w : F → ℕ) (k : ℕ) :
    BddAbove {d : ℕ | ∃ (n : ℕ) (C : LinearCode F (Fin n)),
      C.IsFullLength ∧ Module.finrank F C = k ∧
        (weightSet w (C : Set (Fin n → F))).ncard = d} := by
  let := Fintype.ofFinite F
  refine ⟨((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * lineMaxWeightCard F w k, ?_⟩
  rintro d ⟨n, C, -, hdim, rfl⟩
  rw [← hdim]
  exact ncard_weightSet_le_of_finrank w C

/-- For any `w : F → ℕ` over a finite field `F`, `maxWeightSetCard F w k` is at most
`((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * lineMaxWeightCard F w k`. -/
theorem maxWeightSetCard_le (F : Type*) [Field F] [Fintype F] (w : F → ℕ) (k : ℕ) :
    maxWeightSetCard F w k ≤
      ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * lineMaxWeightCard F w k := by
  rw [maxWeightSetCard_def]
  refine csSup_le' ?_
  rintro d ⟨n, C, -, hdim, rfl⟩
  rw [← hdim]
  exact ncard_weightSet_le_of_finrank w C

/-- The fixed-length extremal weight-set cardinality `maxWeightSetCardAtLen F w n k` is at most
`maxWeightSetCard F w k` for any `w : F → ℕ` over a finite field `F`. -/
theorem maxWeightSetCardAtLen_le_maxWeightSetCard (F : Type*) [Field F] [Finite F]
    (w : F → ℕ) (n k : ℕ) :
    maxWeightSetCardAtLen F w n k ≤ maxWeightSetCard F w k := by
  rw [maxWeightSetCardAtLen_def, maxWeightSetCard_def]
  refine csSup_le' ?_
  rintro d ⟨C, hfull, hdim, rfl⟩
  exact le_csSup (bddAbove_weightSetCard F w k) ⟨n, C, hfull, hdim, rfl⟩

/-- For any `w : F → ℕ`, a linear code `C : LinearCode F ι` over a finite field `F` satisfies
`IsMWS w C` iff every 1-dimensional subspace of `C` has weight-set cardinality
`lineMaxWeightCard F w (Module.finrank F C)` and distinct 1-dimensional subspaces of `C` have
pairwise disjoint weight sets. -/
theorem isMWS_iff_lines [Field F] [Fintype F] [Fintype ι] (w : F → ℕ) (C : LinearCode F ι) :
    IsMWS w C ↔
      (∀ L : Submodule F (ι → F), L ≤ C → Module.finrank F L = 1 →
        (weightSet w (L : Set (ι → F))).ncard =
          lineMaxWeightCard F w (Module.finrank F C)) ∧
      (∀ L₁ L₂ : Submodule F (ι → F), L₁ ≤ C → L₂ ≤ C →
        Module.finrank F L₁ = 1 → Module.finrank F L₂ = 1 → L₁ ≠ L₂ →
        weightSet w (L₁ : Set (ι → F)) ∩ weightSet w (L₂ : Set (ι → F)) = ∅) := by
  classical
  let Δ := lineMaxWeightCard F w (Module.finrank F C)
  obtain ⟨Lines, hfinL, f, hLines, huni, hf_eq, hleΔ, hscard⟩ := lines_biUnion_setup w C
  let s := hfinL.toFinset
  rw [isMWS_iff, huni, Set.ncard_coe_finset, ← hscard]
  constructor
  · intro heq
    have hsum1 : (s.biUnion f).card = ∑ L ∈ s, (f L).card := by
      have h1 : (s.biUnion f).card ≤ ∑ L ∈ s, (f L).card := Finset.card_biUnion_le
      have h2 : ∑ L ∈ s, (f L).card ≤ s.card * Δ := by
        calc
          ∑ L ∈ s, (f L).card ≤ ∑ _L ∈ s, Δ := Finset.sum_le_sum hleΔ
          _ = s.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      exact le_antisymm h1 (by linarith)
    have hsum2 : ∑ L ∈ s, (f L).card = ∑ _L ∈ s, Δ := by
      rw [Finset.sum_const, smul_eq_mul]; linarith
    have hcard_eq : ∀ L ∈ s, (f L).card = Δ := fun L hLs ↦ by
      by_contra hne
      have hstrict := Finset.sum_lt_sum hleΔ ⟨L, hLs, lt_of_le_of_ne (hleΔ L hLs) hne⟩
      linarith
    have hdisj := (finset_card_biUnion_eq_sum_iff s f).mp hsum1
    refine ⟨?_, ?_⟩
    · intro L hLC hL1
      have hL : L ∈ Lines := by rw [hLines]; exact ⟨hLC, hL1⟩
      rw [← hf_eq L, Set.ncard_coe_finset]
      exact hcard_eq L (hfinL.mem_toFinset.mpr hL)
    · intro L₁ L₂ hL₁C hL₂C hL₁1 hL₂1 hne
      have hL₁ : L₁ ∈ Lines := by rw [hLines]; exact ⟨hL₁C, hL₁1⟩
      have hL₂ : L₂ ∈ Lines := by rw [hLines]; exact ⟨hL₂C, hL₂1⟩
      have hd := Finset.disjoint_iff_inter_eq_empty.mp
        (hdisj L₁ (hfinL.mem_toFinset.mpr hL₁) L₂ (hfinL.mem_toFinset.mpr hL₂) hne)
      rw [← hf_eq L₁, ← hf_eq L₂, ← Finset.coe_inter, hd, Finset.coe_empty]
  · rintro ⟨hsize, hdisj⟩
    have h1 : (s.biUnion f).card = ∑ L ∈ s, (f L).card := by
      refine (finset_card_biUnion_eq_sum_iff s f).mpr fun L₁ hL₁s L₂ hL₂s hne ↦ ?_
      have hL₁ : L₁ ≤ C ∧ Module.finrank F L₁ = 1 := by
        simpa [hLines] using hfinL.mem_toFinset.mp hL₁s
      have hL₂ : L₂ ≤ C ∧ Module.finrank F L₂ = 1 := by
        simpa [hLines] using hfinL.mem_toFinset.mp hL₂s
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.coe_eq_empty, Finset.coe_inter,
        hf_eq L₁, hf_eq L₂]
      exact hdisj L₁ L₂ hL₁.1 hL₂.1 hL₁.2 hL₂.2 hne
    rw [h1]
    calc
      ∑ L ∈ s, (f L).card = ∑ _L ∈ s, Δ := by
        refine Finset.sum_congr rfl fun L hLs ↦ ?_
        have hL : L ≤ C ∧ Module.finrank F L = 1 := by
          simpa [hLines] using hfinL.mem_toFinset.mp hLs
        rw [← Set.ncard_coe_finset, hf_eq L]
        exact hsize L hL.1 hL.2
      _ = s.card * Δ := by rw [Finset.sum_const, smul_eq_mul]

/-- For the Hamming indicator weight on any nontrivial alphabet with zero, `maxElemWeight`
equals `1`. -/
theorem maxElemWeight_hamming [Zero A] [Nontrivial A] [DecidableEq A] :
    maxElemWeight (fun a : A ↦ if a = 0 then 0 else 1) = 1 := by
  have helem : elemWeightSet (fun a : A ↦ if a = 0 then 0 else 1) = Set.Icc 1 1 := by
    ext d
    rw [mem_elemWeightSet, Set.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; simp [ha]
    · rintro ⟨hd1, hd2⟩
      obtain ⟨a, ha⟩ := exists_ne (0 : A)
      exact ⟨a, ha, by simp only [ha, ↓reduceIte]; omega⟩
  exact maxElemWeight_eq_of_elemWeightSet_eq_Icc le_rfl helem

private lemma weightSet_span_hamming_of_ne_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {u : Fin n → F} (hu : u ≠ 0) :
    weightSet (fun a : F ↦ if a = 0 then 0 else 1)
      (Submodule.span F {u} : Set (Fin n → F)) = {hammingNorm u} := by
  ext d
  rw [mem_weightSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, hc0, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have ha : a ≠ 0 := by rintro rfl; exact hc0 (zero_smul F u)
    rw [coordWeight_hamming]
    exact (TauCeti.hammingNorm_eq_hammingNorm_of_support_eq (by ext i; simp [ha])).symm
  · rintro rfl
    exact ⟨u, Submodule.subset_span (Set.mem_singleton u), hu, coordWeight_hamming u⟩

/-- For the Hamming indicator weight over any field `F`, `lineMaxWeightCard` equals `1`. -/
theorem lineMaxWeightCard_hamming (F : Type*) [Field F] [DecidableEq F] (k : ℕ) :
    lineMaxWeightCard F (fun a : F ↦ if a = 0 then 0 else 1) k = 1 := by
  let wH : F → ℕ := fun a ↦ if a = 0 then 0 else 1
  let n := max k 1
  have hn1 : 1 ≤ n := le_max_right k 1
  let u0 : Fin n → F := fun _ ↦ 1
  have hu0 : u0 ≠ 0 := fun h0 ↦ by
    have h1 : (1 : F) = 0 := by simpa [u0] using congrFun h0 ⟨0, hn1⟩
    exact one_ne_zero h1
  have hwit : (weightSet wH (Submodule.span F {u0} : Set (Fin n → F))).ncard = 1 := by
    rw [weightSet_span_hamming_of_ne_zero hu0, Set.ncard_singleton]
  rw [lineMaxWeightCard_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨1, n, le_max_left k 1, u0, hwit⟩ ?_
    fun b hb ↦ ⟨1, ⟨n, le_max_left k 1, u0, hwit⟩, hb⟩
  rintro d ⟨m, -, u, rfl⟩
  by_cases hu : u = 0
  · subst hu; rw [Submodule.span_eq_bot.mpr (by simp), weightSet_bot, Set.ncard_empty]
    exact Nat.zero_le 1
  · rw [weightSet_span_hamming_of_ne_zero hu, Set.ncard_singleton]

end GeneralSpectrum

/-! ### 2. General length bounds -/

section LengthBounds

variable {A F ι : Type*}

private lemma coordWeight_le_mul_of_support_subset [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) {x : ι → A}
    {T : Set ι} (hsub : Function.support x ⊆ T) :
    coordWeight w x ≤ m * T.ncard := by
  classical
  rw [coordWeight_apply, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (· ∈ T)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬j ∈ T), w (x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hxj : x j = 0 := by
      by_contra hne
      exact (Finset.mem_filter.mp hj).2 (hsub hne)
    rw [hxj, hw.map_zero]
  rw [hzero, add_zero]
  calc
    ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ T), w (x j)
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ T), m := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hxj : x j = 0
        · simp [hxj, hw.map_zero]
        · have hmem : w (x j) ∈ Set.Icc 1 m := by
            rw [← helem]; exact mem_elemWeightSet.mpr ⟨x j, hxj, rfl⟩
          exact hmem.2
    _ = m * T.ncard := by
        have hfin : Finset.univ.filter (fun j : ι ↦ j ∈ T) = (Set.toFinite T).toFinset := by
          ext j; simp
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hfin,
          ← Set.ncard_eq_toFinset_card T (Set.toFinite T)]

/-- Every linear code `C : LinearCode F ι` satisfying `IsFWS w` under a coordinate weight function
`w` with `elemWeightSet w = Set.Icc 1 m` automatically has full length. -/
theorem isFullLength_of_isFWS [Field F] [Fintype ι] {w : F → ℕ} (hw : IsCoordWeight w)
    {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) {C : LinearCode F ι}
    (hfws : IsFWS w (C : Set (ι → F))) :
    C.IsFullLength := by
  rw [LinearCode.isFullLength_iff]
  intro i₀
  have hm : 1 ≤ m := one_le_of_elemWeightSet_eq_Icc helem
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hmem : Fintype.card ι * m ∈ weightSet w (C : Set (ι → F)) := by
    rw [isFWS_iff.mp hfws, weightSet_univ_eq_Icc_of_elemWeightSet hw helem]
    exact ⟨Nat.mul_pos hn hm, le_rfl⟩
  obtain ⟨c, hcC, -, hwc⟩ := mem_weightSet.mp hmem
  refine ⟨c, hcC, ?_⟩
  intro hci
  have hsub : Function.support c ⊆ ({i₀}ᶜ : Set ι) := fun j hj heq ↦ hj (heq ▸ hci)
  have hcard : ({i₀}ᶜ : Set ι).ncard = Fintype.card ι - 1 := by
    rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ i₀),
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hle := coordWeight_le_mul_of_support_subset hw helem hsub
  rw [hcard, mul_comm] at hle
  have hcard_eq : Fintype.card ι = (Fintype.card ι - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hmul : Fintype.card ι * m = (Fintype.card ι - 1) * m + m := by
    conv_lhs => rw [hcard_eq, add_mul, one_mul]
  omega

/-- If `C : LinearCode F (Fin n)` over a finite field `F` is a full-length `k`-dimensional code
satisfying `IsFWS w` under a coordinate weight function `w` with `elemWeightSet w = Set.Icc 1 m`,
then `n * m ≤ maxWeightSetCard F w k`. -/
theorem mul_le_maxWeightSetCard_of_isFWS [Field F] [Finite F] {w : F → ℕ}
    (hw : IsCoordWeight w) {m n k : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F (Fin n)} (hfull : C.IsFullLength) (hdim : Module.finrank F C = k)
    (hfws : IsFWS w (C : Set (Fin n → F))) :
    n * m ≤ maxWeightSetCard F w k := by
  have hcard : (weightSet w (C : Set (Fin n → F))).ncard = n * m := by
    simpa using (isFWS_iff_ncard_weightSet_eq hw helem (C : Set (Fin n → F))).mp hfws
  rw [maxWeightSetCard_def]
  exact le_csSup (bddAbove_weightSetCard F w k) ⟨n, C, hfull, hdim, hcard⟩

/-- Multiplicative length identity for a linear code `C : LinearCode F (Fin n)` over a finite
field `F` that is both `IsFWS w` and `IsMWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`. -/
theorem mul_eq_of_isFWS_of_isMWS [Field F] [Fintype F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m n : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) {C : LinearCode F (Fin n)}
    (hfws : IsFWS w (C : Set (Fin n → F))) (hmws : IsMWS w C) :
    n * m = ((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
      lineMaxWeightCard F w (Module.finrank F C) := by
  have hcard : (weightSet w (C : Set (Fin n → F))).ncard = n * m := by
    simpa using (isFWS_iff_ncard_weightSet_eq hw helem (C : Set (Fin n → F))).mp hfws
  rw [← hcard]
  exact isMWS_iff.mp hmws

/-- Natural-number division length identity for a linear code `C : LinearCode F (Fin n)` over a
finite field `F` that is both `IsFWS w` and `IsMWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`. -/
theorem length_eq_div_of_isFWS_of_isMWS [Field F] [Fintype F] {w : F → ℕ}
    (hw : IsCoordWeight w) {m n : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F (Fin n)} (hfws : IsFWS w (C : Set (Fin n → F))) (hmws : IsMWS w C) :
    n = (((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
      lineMaxWeightCard F w (Module.finrank F C)) / m := by
  have hm : 0 < m := one_le_of_elemWeightSet_eq_Icc helem
  rw [← mul_eq_of_isFWS_of_isMWS hw helem hfws hmws, Nat.mul_div_cancel _ hm]

/-- Rational length identity for a linear code `C : LinearCode F (Fin n)` over a finite field `F`
that is both `IsFWS w` and `IsMWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`. -/
theorem length_eq_rat_of_isFWS_of_isMWS [Field F] [Fintype F] {w : F → ℕ}
    (hw : IsCoordWeight w) {m n : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F (Fin n)} (hfws : IsFWS w (C : Set (Fin n → F))) (hmws : IsMWS w C) :
    (n : ℚ) =
      (((Fintype.card F : ℚ) ^ Module.finrank F C - 1) / ((Fintype.card F : ℚ) - 1)) *
        ((lineMaxWeightCard F w (Module.finrank F C) : ℚ) / (m : ℚ)) := by
  have hm0 : (m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_of_elemWeightSet_eq_Icc helem))
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq0 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast hq1
    linarith
  have hgeom : (∑ i ∈ Finset.range (Module.finrank F C), (Fintype.card F : ℚ) ^ i) *
      ((Fintype.card F : ℚ) - 1) = (Fintype.card F : ℚ) ^ Module.finrank F C - 1 :=
    geom_sum_mul (Fintype.card F : ℚ) (Module.finrank F C)
  have hdiv := pow_sub_one_div_eq_geomSum hq1 (Module.finrank F C)
  have hmul := mul_eq_of_isFWS_of_isMWS hw helem hfws hmws
  rw [hdiv] at hmul
  have hmulQ : (n : ℚ) * (m : ℚ) =
      (∑ i ∈ Finset.range (Module.finrank F C), (Fintype.card F : ℚ) ^ i) *
        (lineMaxWeightCard F w (Module.finrank F C) : ℚ) := by
    exact_mod_cast hmul
  have hfrac : ((Fintype.card F : ℚ) ^ Module.finrank F C - 1) / ((Fintype.card F : ℚ) - 1) =
      ∑ i ∈ Finset.range (Module.finrank F C), (Fintype.card F : ℚ) ^ i := by
    rw [← hgeom, mul_div_cancel_right₀ _ hq0]
  rw [hfrac]
  field_simp [hm0]
  exact hmulQ

private lemma bddAbove_weightFiberCard [Fintype ι] [Finite A] (w : A → ℕ)
    (C : Set (ι → A)) :
    BddAbove {k : ℕ | ∃ d : ℕ, ({u ∈ C | coordWeight w u = d}).ncard = k} :=
  ⟨C.ncard, fun _ ⟨_, h⟩ ↦ h ▸ Set.ncard_le_ncard (fun _ hu ↦ hu.1) (Set.toFinite C)⟩

private lemma ncard_weightFiber_le [Fintype ι] [Finite A] (w : A → ℕ)
    (C : Set (ι → A)) (d : ℕ) :
    ({u ∈ C | coordWeight w u = d}).ncard ≤
      sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k} :=
  le_csSup (bddAbove_weightFiberCard w C) ⟨d, rfl⟩

private lemma ncard_sdiff_singleton_eq [Fintype ι] [Zero A] [Finite A] (w : A → ℕ)
    {C : Set (ι → A)} (hw : IsCoordWeight w) :
    (C \ {0}).ncard = ∑ d ∈ (weightSet_finite hw C).toFinset,
      ({u ∈ C | coordWeight w u = d}).ncard := by
  classical
  let s := (weightSet_finite hw C).toFinset
  let f : ℕ → Finset (ι → A) := fun d ↦ (Set.toFinite {u ∈ C | coordWeight w u = d}).toFinset
  have hunion : (C \ {0}) = ↑(s.biUnion f) := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_biUnion, s, f,
      Set.Finite.mem_toFinset, mem_weightSet]
    constructor
    · rintro ⟨huC, hu0⟩
      exact ⟨coordWeight w u, ⟨u, huC, hu0, rfl⟩, huC, rfl⟩
    · rintro ⟨d, ⟨c, -, hc0, rfl⟩, huC, hwu⟩
      exact ⟨huC, by
        rw [← ne_eq, ← coordWeight_pos_iff hw, hwu]
        exact (coordWeight_pos_iff hw).mpr hc0⟩
  have hdisj : ∀ d₁ ∈ s, ∀ d₂ ∈ s, d₁ ≠ d₂ → Disjoint (f d₁) (f d₂) := by
    intro d₁ _ d₂ _ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [f, Set.Finite.mem_toFinset] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- For a coordinate weight function `w` over a finite alphabet `A` and any code `C : Set (ι → A)`
with maximum weight-fiber cardinality `r`, `C.ncard - 1 ≤ (weightSet w C).ncard * r`. -/
theorem card_sub_one_le_ncard_weightSet_mul [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) (C : Set (ι → A)) {r : ℕ}
    (hr : r = sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k}) :
    C.ncard - 1 ≤ (weightSet w C).ncard * r := by
  calc
    C.ncard - 1 ≤ (C \ {0}).ncard := Set.pred_ncard_le_ncard_sdiff_singleton C 0
    _ = ∑ d ∈ (weightSet_finite hw C).toFinset, ({u ∈ C | coordWeight w u = d}).ncard :=
        ncard_sdiff_singleton_eq w hw
    _ ≤ ∑ _d ∈ (weightSet_finite hw C).toFinset, r := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [hr]
        exact ncard_weightFiber_le w C d
    _ = (weightSet w C).ncard * r := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ (weightSet_finite hw C)]

/-- Rational division bound `((C.ncard : ℚ) - 1) / (r : ℚ) ≤ (weightSet w C).ncard` for a
coordinate weight function `w` over a finite alphabet `A`, where `r` is the maximum weight-fiber
cardinality of `C`. -/
theorem card_sub_one_div_le_ncard_weightSet [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) (C : Set (ι → A)) {r : ℕ}
    (hr : r = sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k}) :
    ((C.ncard : ℚ) - 1) / (r : ℚ) ≤ ((weightSet w C).ncard : ℚ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    rw [div_le_iff₀ hrQ]
    rcases Nat.eq_zero_or_pos C.ncard with hC0 | hCpos
    · rw [hC0, Nat.cast_zero]
      have hnonneg : (0 : ℚ) ≤ ((weightSet w C).ncard : ℚ) * (r : ℚ) := by positivity
      linarith
    · have hnat := card_sub_one_le_ncard_weightSet_mul hw C hr
      have hsub : ((C.ncard - 1 : ℕ) : ℚ) = (C.ncard : ℚ) - 1 := Nat.cast_sub hCpos
      rw [← hsub]
      exact_mod_cast hnat

private lemma one_le_maxFiber_of_mem_zero {ι A : Type*} [Fintype ι] [Zero A] [Finite A]
    {w : A → ℕ} (hw : IsCoordWeight w) {C : Set (ι → A)} (h0 : (0 : ι → A) ∈ C) {r : ℕ}
    (hr : r = sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k}) :
    1 ≤ r := by
  have hmem0 : (0 : ι → A) ∈ {u ∈ C | coordWeight w u = 0} :=
    ⟨h0, coordWeight_zero hw.map_zero⟩
  have h1 : 1 ≤ ({u ∈ C | coordWeight w u = 0}).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hmem0⟩)
  have h2 := ncard_weightFiber_le w C 0
  rw [← hr] at h2
  exact h1.trans h2

/-- Equality characterization for the code-size and weight-set bounds assuming a coordinate weight
function `w` over a finite alphabet `A` and `0 ∈ C`: both
`C.ncard - 1 = (weightSet w C).ncard * r` and
`(weightSet w C).ncard = Fintype.card ι * maxElemWeight w` hold iff every weight in
`Set.Icc 1 (Fintype.card ι * maxElemWeight w)` has fiber cardinality `r`. -/
theorem card_sub_one_eq_and_ncard_weightSet_eq_iff [Fintype ι] [Zero A] [Finite A]
    {w : A → ℕ} (hw : IsCoordWeight w) {C : Set (ι → A)} (h0 : (0 : ι → A) ∈ C) {r : ℕ}
    (hr : r = sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k}) :
    (C.ncard - 1 = (weightSet w C).ncard * r ∧
      (weightSet w C).ncard = Fintype.card ι * maxElemWeight w) ↔
      ∀ δ ∈ Set.Icc 1 (Fintype.card ι * maxElemWeight w),
        ({u ∈ C | coordWeight w u = δ}).ncard = r := by
  have hsdiff : (C \ {0}).ncard = C.ncard - 1 := Set.ncard_sdiff_singleton_of_mem h0
  have hrpos : 1 ≤ r := one_le_maxFiber_of_mem_zero hw h0 hr
  let N := Fintype.card ι * maxElemWeight w
  have hIcc_card : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  constructor
  · rintro ⟨hmul, hcard⟩ δ hδ
    have hw_eq : weightSet w C = Set.Icc 1 N := by
      refine Set.eq_of_subset_of_ncard_le (weightSet_subset_Icc hw C) ?_ (Set.finite_Icc 1 N)
      rw [hcard, ncard_Icc_one]
    have htoFinset : (weightSet_finite hw C).toFinset = Finset.Icc 1 N := by
      ext x; simp [hw_eq]
    have hsum : ∑ d ∈ Finset.Icc 1 N, ({u ∈ C | coordWeight w u = d}).ncard = N * r := by
      rw [← htoFinset, ← ncard_sdiff_singleton_eq w hw, hsdiff, hmul, hcard]
    have hle : ∀ d ∈ Finset.Icc 1 N, ({u ∈ C | coordWeight w u = d}).ncard ≤ r := fun d _ ↦ by
      rw [hr]; exact ncard_weightFiber_le w C d
    by_contra hne
    have hδmem : δ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr hδ
    have hstrict := Finset.sum_lt_sum hle
      ⟨δ, hδmem, lt_of_le_of_ne (hle δ hδmem) hne⟩
    rw [Finset.sum_const, hIcc_card, smul_eq_mul] at hstrict
    omega
  · intro hall
    have hw_eq : weightSet w C = Set.Icc 1 N := by
      refine Set.Subset.antisymm (weightSet_subset_Icc hw C) ?_
      intro δ hδ
      have hpos : 0 < ({u ∈ C | coordWeight w u = δ}).ncard := by rw [hall δ hδ]; exact hrpos
      obtain ⟨u, huC, hwu⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact mem_weightSet.mpr ⟨u, huC, by rw [← coordWeight_pos_iff hw, hwu]; exact hδ.1, hwu⟩
    have hcard : (weightSet w C).ncard = N := by rw [hw_eq, ncard_Icc_one]
    have htoFinset : (weightSet_finite hw C).toFinset = Finset.Icc 1 N := by
      ext x; simp [hw_eq]
    have hmul : C.ncard - 1 = (weightSet w C).ncard * r := by
      rw [← hsdiff, ncard_sdiff_singleton_eq w hw, htoFinset, hcard]
      calc
        ∑ d ∈ Finset.Icc 1 N, ({u ∈ C | coordWeight w u = d}).ncard
          = ∑ _d ∈ Finset.Icc 1 N, r :=
              Finset.sum_congr rfl fun d hd ↦ hall d (Finset.mem_Icc.mp hd)
        _ = N * r := by rw [Finset.sum_const, hIcc_card, smul_eq_mul]
    exact ⟨hmul, hcard⟩

/-- Rational division form of the equality characterization for the code-size and weight-set
bounds assuming a coordinate weight function `w` over a finite alphabet `A` and `0 ∈ C`. -/
theorem card_sub_one_div_eq_and_ncard_weightSet_eq_iff [Fintype ι] [Zero A] [Finite A]
    {w : A → ℕ} (hw : IsCoordWeight w) {C : Set (ι → A)} (h0 : (0 : ι → A) ∈ C) {r : ℕ}
    (hr : r = sSup {k : ℕ | ∃ δ : ℕ, ({u ∈ C | coordWeight w u = δ}).ncard = k}) :
    (((C.ncard : ℚ) - 1) / (r : ℚ) = ((weightSet w C).ncard : ℚ) ∧
      (weightSet w C).ncard = Fintype.card ι * maxElemWeight w) ↔
      ∀ δ ∈ Set.Icc 1 (Fintype.card ι * maxElemWeight w),
        ({u ∈ C | coordWeight w u = δ}).ncard = r := by
  have hrpos : 1 ≤ r := one_le_maxFiber_of_mem_zero hw h0 hr
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos)
  have hCpos : 1 ≤ C.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite C)).mpr ⟨0, h0⟩)
  have hsub : ((C.ncard - 1 : ℕ) : ℚ) = (C.ncard : ℚ) - 1 := Nat.cast_sub hCpos
  have hdiv : ((C.ncard : ℚ) - 1) / (r : ℚ) = ((weightSet w C).ncard : ℚ) ↔
      C.ncard - 1 = (weightSet w C).ncard * r := by
    rw [div_eq_iff hrQ, ← hsub]
    exact_mod_cast Iff.rfl
  rw [hdiv]
  exact card_sub_one_eq_and_ncard_weightSet_eq_iff hw h0 hr

end LengthBounds

/-! ### 3. Generalized Full Weight Spectrum codes -/

section GeneralizedFWS

variable {F ι : Type*}

/-- Basis-support bound for a linear code `C : LinearCode F ι` satisfying `IsFWS w` under a
coordinate weight function `w` with `elemWeightSet w = Set.Icc 1 m` and basis `b` (`1 ≤ k`):
letting `S = Function.support (b i0)` and `T = ⋃ i ≠ i0, Function.support (b i)`, we have
`(S \ T).ncard ≤ m * T.ncard + 1`. -/
theorem general_fws_basis_property [Field F] [Fintype ι] {w : F → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F ι} (hfws : IsFWS w (C : Set (ι → F))) {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) F C) :
    let i0 : Fin k := ⟨0, hk⟩
    let S := Function.support (b i0 : ι → F)
    let T := ⋃ i : {i : Fin k // i ≠ i0}, Function.support (b i.1 : ι → F)
    (S \ T).ncard ≤ m * T.ncard + 1 := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  let S := Function.support (b i0 : ι → F)
  let T := ⋃ i : {i : Fin k // i ≠ i0}, Function.support (b i.1 : ι → F)
  let S' := S \ T
  change S'.ncard ≤ m * T.ncard + 1
  by_cases hS' : S'.ncard = 0
  · rw [hS']; exact Nat.zero_le _
  have hS'pos : 0 < S'.ncard := Nat.pos_of_ne_zero hS'
  have hfull : C.IsFullLength := isFullLength_of_isFWS hw helem hfws
  have hcover : T ∪ S' = Set.univ := by
    ext j
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hjT : j ∈ T
    · exact Or.inl hjT
    · right
      refine ⟨?_, hjT⟩
      obtain ⟨c, hcC, hcj⟩ := LinearCode.isFullLength_iff.mp hfull j
      let x : C := ⟨c, hcC⟩
      have hx : x = ∑ i : Fin k, b.repr x i • b i := (b.sum_repr x).symm
      have hjc : ∃ i : Fin k, (b i : ι → F) j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hc0 : (x : ι → F) j = 0 := by
          rw [hx, Submodule.coe_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        exact hcj hc0
      obtain ⟨i, hi⟩ := hjc
      by_cases hi0 : i = i0
      · subst hi0; exact hi
      · exact (hjT (Set.mem_iUnion.mpr ⟨⟨i, hi0⟩, hi⟩)).elim
  have hcard_univ : T.ncard + S'.ncard = Fintype.card ι := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite T) (Set.toFinite S'),
      hcover, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcase1 : ∀ x ∈ C, Function.support x ∩ S' = ∅ → coordWeight w x ≤ m * T.ncard := by
    intro x _ hxS'
    refine coordWeight_le_mul_of_support_subset hw helem fun j hj ↦ ?_
    rcases hcover ▸ Set.mem_univ j with hjT | hjS'
    · exact hjT
    · have hmem : j ∈ Function.support x ∩ S' := ⟨hj, hjS'⟩
      rw [hxS'] at hmem
      exact hmem.elim
  have hcase2 : ∀ x ∈ C, (Function.support x ∩ S').Nonempty → S'.ncard ≤ coordWeight w x := by
    intro x hxC ⟨j0, hj0x, hj0S'⟩
    let xc : C := ⟨x, hxC⟩
    have hxc : xc = ∑ i : Fin k, b.repr xc i • b i := (b.sum_repr xc).symm
    have hval : ∀ j ∈ S', x j = b.repr xc i0 * (b i0 : ι → F) j := by
      intro j hjS'
      have hother : ∀ i : Fin k, i ≠ i0 → (b i : ι → F) j = 0 := fun i hi ↦ by
        by_contra hne
        exact hjS'.2 (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hne⟩)
      change (xc : ι → F) j = b.repr xc i0 * (b i0 : ι → F) j
      rw [hxc, Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single i0]
      · simp
      · intro i _ hi; simp [hother i hi]
      · intro hi; exact (hi (Finset.mem_univ i0)).elim
    have hc0 : b.repr xc i0 ≠ 0 := fun hc ↦ hj0x (by rw [hval j0 hj0S', hc, zero_mul])
    have hS'sub : S' ⊆ Function.support x := fun j hjS' ↦ by
      rw [Function.mem_support, hval j hjS']
      exact mul_ne_zero hc0 hjS'.1
    calc
      S'.ncard ≤ (Function.support x).ncard := Set.ncard_le_ncard hS'sub (Set.toFinite _)
      _ = hammingNorm x := (TauCeti.hammingNorm_eq_ncard_support x).symm
      _ ≤ coordWeight w x := hammingNorm_le_coordWeight hw x
  have hm : 1 ≤ m := one_le_of_elemWeightSet_eq_Icc helem
  have hbound : m * T.ncard + 1 ≤ Fintype.card ι * m := by
    rw [← hcard_univ, add_mul]; nlinarith
  have hmem : m * T.ncard + 1 ∈ weightSet w (C : Set (ι → F)) := by
    rw [isFWS_iff.mp hfws, weightSet_univ_eq_Icc_of_elemWeightSet hw helem]
    exact ⟨by omega, hbound⟩
  obtain ⟨u, huC, -, hwu⟩ := mem_weightSet.mp hmem
  have hne_inter : (Function.support u ∩ S').Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hle := hcase1 u huC hemp
    omega
  have hS'le := hcase2 u huC hne_inter
  omega

private lemma linearIndependent_snoc {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {t : ℕ} {v : Fin t → V} (hv : LinearIndependent F v) {u : V}
    (hu : u ∉ Submodule.span F (Set.range v)) :
    LinearIndependent F (Fin.snoc v u) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (∑ i : Fin t, g i.castSucc • v i) + g (Fin.last t) • u = 0 := by
    simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hg
  have hglast : g (Fin.last t) = 0 := by
    by_contra h0
    have hu_mem : u ∈ Submodule.span F (Set.range v) := by
      have h1 : g (Fin.last t) • u = -(∑ i : Fin t, g i.castSucc • v i) :=
        eq_neg_of_add_eq_zero_right hsum
      have heq : u = (-(g (Fin.last t))⁻¹) • ∑ i : Fin t, g i.castSucc • v i := by
        calc
          u = (g (Fin.last t))⁻¹ • (g (Fin.last t) • u) := by
                rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g (Fin.last t))⁻¹ • (-∑ i : Fin t, g i.castSucc • v i) := by rw [h1]
          _ = (-(g (Fin.last t))⁻¹) • ∑ i : Fin t, g i.castSucc • v i := by
                rw [smul_neg, neg_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact hu hu_mem
  have hsub : ∑ i : Fin t, g i.castSucc • v i = 0 := by simpa [hglast] using hsum
  have hgcast : ∀ i : Fin t, g i.castSucc = 0 := Fintype.linearIndependent_iff.mp hv _ hsub
  intro i
  exact Fin.lastCases hglast hgcast i

private lemma exists_independent_support_bound [Field F] [Fintype ι] {w : F → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F ι} (hfws : IsFWS w (C : Set (ι → F))) :
    ∀ t ≤ Module.finrank F C,
      ∃ (v : Fin t → C), LinearIndependent F v ∧
        (⋃ i : Fin t, Function.support (v i : ι → F)).ncard ≤
          ∑ i ∈ Finset.range t, (m + 1) ^ i := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_⟩
    simp
  | succ t ih =>
    intro hts
    obtain ⟨v, hv_li, hv_supp⟩ := ih (Nat.le_of_succ_le hts)
    let T : Set ι := ⋃ i : Fin t, Function.support (v i : ι → F)
    let V : Submodule F C := Submodule.span F (Set.range v)
    have hVlt : V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have h1 : Module.finrank F V = t := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      rw [htop, finrank_top] at h1
      omega
    by_cases hT : T = Set.univ
    · have hne_mem : ∃ u : C, u ∉ V := by
        by_contra hall
        push Not at hall
        exact hVlt.ne (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨u, huV⟩ := hne_mem
      let v' : Fin (t + 1) → C := Fin.snoc v u
      refine ⟨v', linearIndependent_snoc hv_li huV, ?_⟩
      have hT' : (⋃ i : Fin (t + 1), Function.support (v' i : ι → F)) = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun j ↦ ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT ▸ Set.mem_univ j)
        exact Set.mem_iUnion.mpr ⟨i.castSucc, by simpa [v', Fin.snoc_castSucc] using hi⟩
      rw [hT', ← hT, Finset.sum_range_succ]
      exact hv_supp.trans (Nat.le_add_right _ _)
    · have hTlt : T.ncard < Fintype.card ι := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := ι)]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hT) (Set.toFinite _)
      have hm : 1 ≤ m := one_le_of_elemWeightSet_eq_Icc helem
      have htarget_le : m * T.ncard + 1 ≤ Fintype.card ι * m := by nlinarith
      have hmem : m * T.ncard + 1 ∈ weightSet w (C : Set (ι → F)) := by
        rw [isFWS_iff.mp hfws, weightSet_univ_eq_Icc_of_elemWeightSet hw helem]
        exact ⟨by omega, htarget_le⟩
      obtain ⟨u_raw, huC, -, hwu⟩ := mem_weightSet.mp hmem
      let u : C := ⟨u_raw, huC⟩
      have huV : u ∉ V := fun hu_mem ↦ by
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu_mem
        have hsupp_u : Function.support u_raw ⊆ T := fun j hj ↦ by
          by_contra hjT
          have hzero : u_raw j = 0 := by
            change (u : ι → F) j = 0
            rw [← hc, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hvi : (v i : ι → F) j = 0 := by
              by_contra hne; exact hjT (Set.mem_iUnion.mpr ⟨i, hne⟩)
            simp [hvi]
          exact hj hzero
        have hle := coordWeight_le_mul_of_support_subset hw helem hsupp_u
        omega
      let v' : Fin (t + 1) → C := Fin.snoc v u
      refine ⟨v', linearIndependent_snoc hv_li huV, ?_⟩
      have hU_eq : (⋃ i : Fin (t + 1), Function.support (v' i : ι → F)) =
          T ∪ Function.support u_raw := by
        ext j
        simp only [Set.mem_iUnion, Set.mem_union, Function.mem_support, T]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases (fun hi' ↦ Or.inr (by simpa [v', Fin.snoc_last] using hi'))
            (fun i0 hi' ↦ Or.inl ⟨i0, by simpa [v', Fin.snoc_castSucc] using hi'⟩)
            i hi
        · rintro (⟨i, hi⟩ | hu_j)
          · exact ⟨i.castSucc, by simpa [v', Fin.snoc_castSucc] using hi⟩
          · exact ⟨Fin.last t, by simpa [v', Fin.snoc_last] using hu_j⟩
      have hsupp_le : (Function.support u_raw).ncard ≤ coordWeight w u_raw := by
        rw [← TauCeti.hammingNorm_eq_ncard_support u_raw]
        exact hammingNorm_le_coordWeight hw u_raw
      have hgeom : (m + 1) * (∑ i ∈ Finset.range t, (m + 1) ^ i) + 1 =
          ∑ i ∈ Finset.range (t + 1), (m + 1) ^ i := by
        rw [← qarySimplexLength_def, ← qarySimplexLength_def, qarySimplexLength_succ', add_comm 1]
      rw [hU_eq]
      calc
        (T ∪ Function.support u_raw).ncard
          ≤ T.ncard + (Function.support u_raw).ncard := Set.ncard_union_le _ _
        _ ≤ T.ncard + (m * T.ncard + 1) := by omega
        _ = (m + 1) * T.ncard + 1 := by ring
        _ ≤ (m + 1) * (∑ i ∈ Finset.range t, (m + 1) ^ i) + 1 := by gcongr
        _ = ∑ i ∈ Finset.range (t + 1), (m + 1) ^ i := hgeom

/-- Geometric-sum upper bound on `Fintype.card ι` for a linear code `C : LinearCode F ι`
satisfying `IsFWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`. -/
theorem card_le_geomSum_of_isFWS [Field F] [Fintype ι] {w : F → ℕ} (hw : IsCoordWeight w)
    {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) {C : LinearCode F ι}
    (hfws : IsFWS w (C : Set (ι → F))) :
    Fintype.card ι ≤ ∑ i ∈ Finset.range (Module.finrank F C), (m + 1) ^ i := by
  have hfull : C.IsFullLength := isFullLength_of_isFWS hw helem hfws
  obtain ⟨v, hv_li, hv_supp⟩ :=
    exists_independent_support_bound hw helem hfws (Module.finrank F C) le_rfl
  have hspan : Submodule.span F (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, Fintype.card_fin])
  have hcover : (⋃ i : Fin (Module.finrank F C), Function.support (v i : ι → F)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun j ↦ ?_
    obtain ⟨c, hcC, hcj⟩ := LinearCode.isFullLength_iff.mp hfull j
    let x : C := ⟨c, hcC⟩
    have hx : x ∈ Submodule.span F (Set.range v) := hspan ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    by_contra hj
    have hc0 : c j = 0 := by
      change (x : ι → F) j = 0
      rw [← hf, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hvi : (v i : ι → F) j = 0 := by
        by_contra hne; exact hj (Set.mem_iUnion.mpr ⟨i, hne⟩)
      simp [hvi]
    exact hcj hc0
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := ι), ← hcover]
  exact hv_supp

/-- Multiplicative form of the geometric-sum upper bound on `m * Fintype.card ι` for a linear
code `C : LinearCode F ι` satisfying `IsFWS w` with `elemWeightSet w = Set.Icc 1 m`. -/
theorem mul_card_le_pow_sub_one_of_isFWS [Field F] [Fintype ι] {w : F → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F ι} (hfws : IsFWS w (C : Set (ι → F))) :
    m * Fintype.card ι ≤ (m + 1) ^ Module.finrank F C - 1 := by
  have h := Nat.mul_le_mul_left m (card_le_geomSum_of_isFWS hw helem hfws)
  have hq := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ m + 1) (Module.finrank F C)
  have hm1 : (m + 1) - 1 = m := Nat.succ_sub_one m
  rw [qarySimplexLength_def, hm1] at hq
  calc
    m * Fintype.card ι ≤ m * ∑ i ∈ Finset.range (Module.finrank F C), (m + 1) ^ i := h
    _ = (m + 1) ^ Module.finrank F C - 1 := by omega

/-- Division form of the geometric-sum upper bound on `Fintype.card ι` for a linear code
`C : LinearCode F ι` satisfying `IsFWS w` with `elemWeightSet w = Set.Icc 1 m`. -/
theorem card_le_pow_sub_one_div_of_isFWS [Field F] [Fintype ι] {w : F → ℕ}
    (hw : IsCoordWeight w) {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F ι} (hfws : IsFWS w (C : Set (ι → F))) :
    Fintype.card ι ≤ ((m + 1) ^ Module.finrank F C - 1) / m := by
  have hm : 0 < m := one_le_of_elemWeightSet_eq_Icc helem
  exact (Nat.le_div_iff_mul_le hm).mpr
    (by rw [mul_comm]; exact mul_card_le_pow_sub_one_of_isFWS hw helem hfws)

private def greedySum (m k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      let s := greedySum m k n i
      s + min (m * s + 1) (n - s - (k - 1 - i))

private def greedyMult (m k n i : ℕ) : ℕ :=
  min (m * greedySum m k n i + 1) (n - greedySum m k n i - (k - 1 - i))

private lemma greedySum_succ (m k n i : ℕ) :
    greedySum m k n (i + 1) = greedySum m k n i + greedyMult m k n i := rfl

private lemma greedySum_eq_min {m k n : ℕ} (hkn : k ≤ n) :
    ∀ i ≤ k, greedySum m k n i = min (n - (k - i)) (∑ j ∈ Finset.range i, (m + 1) ^ j) := by
  intro i
  induction i with
  | zero => intro _; simp [greedySum]
  | succ i ih =>
    intro his
    have hik : i < k := his
    let B := ∑ j ∈ Finset.range i, (m + 1) ^ j
    have hmB : m * B + 1 = (m + 1) ^ i := by
      have hq := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ m + 1) i
      rw [qarySimplexLength_def] at hq
      simpa [B] using hq
    rw [greedySum, ih (Nat.le_of_lt hik), Finset.sum_range_succ]
    by_cases hcase : n - (k - i) ≤ B
    · have hmin1 : min (n - (k - i)) B = n - (k - i) := min_eq_left hcase
      have hrem : n - (n - (k - i)) - (k - 1 - i) = 1 := by omega
      have hpow : 1 ≤ (m + 1) ^ i := Nat.one_le_pow i (m + 1) (by omega)
      rw [hmin1, hrem, min_eq_right (by omega)]
      have hadd : n - (k - i) + 1 = n - (k - (i + 1)) := by omega
      rw [hadd, min_eq_left (by omega)]
    · have hlt : B < n - (k - i) := lt_of_not_ge hcase
      rw [min_eq_right (le_of_lt hlt), hmB]
      rw [min_def, min_def]
      split_ifs <;> omega

private lemma greedyMult_bounds {m k n : ℕ} (hkn : k ≤ n) {i : ℕ} (hi : i < k) :
    1 ≤ greedyMult m k n i ∧ greedyMult m k n i ≤ m * greedySum m k n i + 1 := by
  have hle : greedySum m k n i ≤ n - (k - i) := by
    rw [greedySum_eq_min hkn i (Nat.le_of_lt hi)]
    exact min_le_left _ _
  exact ⟨le_min (by omega) (by omega), min_le_left _ _⟩

private lemma greedySum_eq_sum {m k n : ℕ} (t : ℕ) :
    ∑ i ∈ Finset.range t, greedyMult m k n i = greedySum m k n t := by
  induction t with
  | zero => simp [greedySum]
  | succ t ih => rw [Finset.sum_range_succ, ih, greedySum_succ]

private lemma greedy_representable {m : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ m * (∑ j ∈ Finset.range i, a j) + 1) :
    ∀ t d : ℕ, d ≤ m * (∑ j ∈ Finset.range t, a j) →
      ∃ c : ℕ → ℕ, (∀ i < t, c i ≤ m) ∧ ∑ i ∈ Finset.range t, a i * c i = d := by
  intro t
  induction t with
  | zero =>
    intro d hd
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.le_zero] at hd
    subst hd
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, by simp⟩
  | succ t ih =>
    intro d hd
    rw [Finset.sum_range_succ, mul_add] at hd
    have hat := ha t
    let c_t := min m (d / a t)
    have hct_le_m : c_t ≤ m := min_le_left m (d / a t)
    have hact_le_d : a t * c_t ≤ d :=
      (Nat.mul_le_mul_left (a t) (min_le_right m (d / a t))).trans (Nat.mul_div_le d (a t))
    let d' := d - a t * c_t
    have hd'_le : d' ≤ m * ∑ j ∈ Finset.range t, a j := by
      by_cases hcase : m ≤ d / a t
      · have hmul : a t * c_t = m * a t := by
          dsimp only [c_t]
          rw [min_eq_left hcase, mul_comm]
        dsimp only [d']
        omega
      · have hc : c_t = d / a t := min_eq_right (le_of_not_ge hcase)
        have hdiv : a t * (d / a t) + d % a t = d := Nat.div_add_mod d (a t)
        have hmod : d % a t < a t := Nat.mod_lt d hat.1
        dsimp only [d']
        rw [hc]
        omega
    obtain ⟨c0, hc0_le, hc0_sum⟩ := ih d' hd'_le
    let c : ℕ → ℕ := fun i ↦ if i = t then c_t else c0 i
    refine ⟨c, fun i hi ↦ ?_, ?_⟩
    · dsimp only [c]
      split_ifs with heq
      · exact hct_le_m
      · exact hc0_le i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)
    · rw [Finset.sum_range_succ]
      have hcongr : ∑ i ∈ Finset.range t, a i * c i = ∑ i ∈ Finset.range t, a i * c0 i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [c, Nat.ne_of_lt (Finset.mem_range.mp hi)]
      rw [hcongr, hc0_sum]
      simp only [c, ↓reduceIte]
      omega

/-- Over any field `F` with a coordinate weight function `w` satisfying
`elemWeightSet w = Set.Icc 1 m`, a full-length `k`-dimensional `IsFWS w` linear code of length
`n` exists iff `k ≤ n` and `n ≤ ∑ i ∈ Finset.range k, (m + 1) ^ i`. -/
theorem exists_isFWS_iff (F : Type*) [Field F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m n k : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) :
    (∃ C : LinearCode F (Fin n),
      C.IsFullLength ∧ Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))) ↔
      k ≤ n ∧ n ≤ ∑ i ∈ Finset.range k, (m + 1) ^ i := by
  constructor
  · rintro ⟨C, -, hdim, hfws⟩
    refine ⟨?_, ?_⟩
    · calc
        k = Module.finrank F C := hdim.symm
        _ ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le C
        _ = n := by rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin]
    · have h := card_le_geomSum_of_isFWS hw helem hfws
      rwa [Fintype.card_fin, hdim] at h
  · rintro ⟨hkn, hn_ub⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hn0 : n = 0 := by
        simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hn_ub
        exact hn_ub
      subst hn0
      exact ⟨⊥, by rw [LinearCode.isFullLength_iff]; exact fun i ↦ Fin.elim0 i,
        finrank_bot F _, by rw [isFWS_iff, weightSet_of_isEmpty, weightSet_of_isEmpty]⟩
    · let a : Fin k → ℕ := fun i ↦ greedyMult m k n i.1
      have ha_sum : ∑ i : Fin k, a i = n := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ greedyMult m k n i) k, greedySum_eq_sum k,
          greedySum_eq_min hkn k le_rfl, Nat.sub_self, Nat.sub_zero]
        exact min_eq_left hn_ub
      have ha_bounds : ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ m * greedySum m k n i.1 + 1 := fun i ↦
        greedyMult_bounds hkn i.2
      let v : Fin k → Fin k → F := fun j i ↦ if i = j then 1 else 0
      have hv_ne : ∀ j : Fin k, a j ≠ 0 → v j ≠ 0 := fun j _ h0 ↦ by
        have h1 : (1 : F) = 0 := by simpa [v] using congrFun h0 j
        exact one_ne_zero h1
      have hdot : ∀ (u : Fin k → F) (j : Fin k), dotProduct u (v j) = u j := fun u j ↦ by
        simp [dotProduct, v]
      have hinj : ∀ u : Fin k → F, (∀ j : Fin k, a j ≠ 0 → dotProduct u (v j) = 0) → u = 0 :=
        fun u hu ↦ funext fun j ↦ by
          simpa [hdot u j] using hu j (Nat.ne_of_gt (ha_bounds j).1)
      let C : LinearCode F (Fin n) := TauCeti.reindex (repeatColCode v a) (finCongr ha_sum.symm)
      refine ⟨C, ?_, ?_, ?_⟩
      · rw [LinearCode.isFullLength_reindex_iff]
        exact isFullLength_repeatColCode hv_ne
      · rw [TauCeti.finrank_reindex]
        exact finrank_repeatColCode_of_inj hinj
      · rw [isFWS_reindex_iff, isFWS_iff_Icc_subset hw helem, Fintype.card_fin]
        intro d hd
        have hd_le : d ≤ m * ∑ j : Fin k, a j := by rw [mul_comm]; exact hd.2
        let a' : ℕ → ℕ := fun i ↦ if i < k then greedyMult m k n i else 1
        have ha' : ∀ i, 1 ≤ a' i ∧ a' i ≤ m * (∑ j ∈ Finset.range i, a' j) + 1 := fun i ↦ by
          by_cases hi : i < k
          · have hsum_eq : ∑ j ∈ Finset.range i, a' j = greedySum m k n i := by
              rw [← greedySum_eq_sum i]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp [a', lt_trans (Finset.mem_range.mp hj) hi]
            simp only [a', hi, ↓reduceIte, hsum_eq]
            exact greedyMult_bounds hkn hi
          · simp [a', hi]
        have ha'_sum : ∑ j ∈ Finset.range k, a' j = ∑ j : Fin k, a j := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ greedyMult m k n i) k]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [a', Finset.mem_range.mp hj]
        obtain ⟨c, hc_le, hc_sum⟩ := greedy_representable ha' k d (by rw [ha'_sum]; exact hd_le)
        have hpick : ∀ i : Fin k, ∃ u_i : F, w u_i = c i.1 := fun i ↦ by
          by_cases hci : c i.1 = 0
          · exact ⟨0, by rw [hci, hw.map_zero]⟩
          · have hmem : c i.1 ∈ elemWeightSet w := by
              rw [helem]; exact ⟨Nat.pos_of_ne_zero hci, hc_le i.1 i.2⟩
            obtain ⟨u_i, -, hwu⟩ := mem_elemWeightSet.mp hmem
            exact ⟨u_i, hwu⟩
        choose u hu using hpick
        have hu_sum : ∑ j : Fin k, a j * w (dotProduct u (v j)) = d := by
          have hcongr : ∑ j : Fin k, a j * w (dotProduct u (v j)) =
              ∑ j : Fin k, a' j.1 * c j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [a', a, j.isLt, ↓reduceIte, hdot u j, hu j]
          rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ a' j * c j) k, hc_sum]
        have hu_ne : u ≠ 0 := fun hu0 ↦ by
          have h0 : ∑ j : Fin k, a j * w (dotProduct u (v j)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hu0, dotProduct, hw.map_zero]
          have hd1 := hd.1
          omega
        rw [weightSet_repeatColCode_eq_of_inj w hinj]
        exact ⟨u, hu_ne, hu_sum⟩

/-- Existence criterion for `k`-dimensional `IsFWS w` linear codes of length `n` over a field `F`
with `elemWeightSet w = Set.Icc 1 m`, omitting `IsFullLength` from the existential. -/
theorem exists_isFWS_iff' (F : Type*) [Field F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m n k : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) :
    (∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))) ↔
      k ≤ n ∧ n ≤ ∑ i ∈ Finset.range k, (m + 1) ^ i := by
  constructor
  · rintro ⟨C, hdim, hfws⟩
    exact (exists_isFWS_iff F hw helem).mp ⟨C, isFullLength_of_isFWS hw helem hfws, hdim, hfws⟩
  · intro h
    obtain ⟨C, -, hdim, hfws⟩ := (exists_isFWS_iff F hw helem).mpr h
    exact ⟨C, hdim, hfws⟩

/-- Exact formula for `maxFWSLength F w k` as `∑ i ∈ Finset.range k, (m + 1) ^ i` (for all
`k : ℕ`, including `k = 0`) when `w` is a coordinate weight function over `F` with
`elemWeightSet w = Set.Icc 1 m`. -/
theorem maxFWSLength_eq (F : Type*) [Field F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) (k : ℕ) :
    maxFWSLength F w k = ∑ i ∈ Finset.range k, (m + 1) ^ i := by
  rw [maxFWSLength_def]
  let B := ∑ i ∈ Finset.range k, (m + 1) ^ i
  have hBmem : B ∈ {n : ℕ | ∃ C : LinearCode F (Fin n),
      C.IsFullLength ∧ Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))} := by
    change ∃ C : LinearCode F (Fin B), _
    rw [exists_isFWS_iff F hw helem]
    refine ⟨?_, le_rfl⟩
    calc
      k = ∑ _i ∈ Finset.range k, 1 := by simp
      _ ≤ B := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i (m + 1) (by omega)
  have hB_ub : ∀ n ∈ {n : ℕ | ∃ C : LinearCode F (Fin n),
      C.IsFullLength ∧ Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))}, n ≤ B := by
    intro n hn
    change ∃ C : LinearCode F (Fin n), _ at hn
    rw [exists_isFWS_iff F hw helem] at hn
    exact hn.2
  exact le_antisymm (csSup_le' hB_ub) (le_csSup ⟨B, hB_ub⟩ hBmem)

/-- Division formula `maxFWSLength F w k = ((m + 1) ^ k - 1) / m` for a coordinate weight function
`w` over a field `F` with `elemWeightSet w = Set.Icc 1 m`. -/
theorem maxFWSLength_eq_div (F : Type*) [Field F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) (k : ℕ) :
    maxFWSLength F w k = ((m + 1) ^ k - 1) / m := by
  rw [maxFWSLength_eq F hw helem k]
  have hm : 0 < m := one_le_of_elemWeightSet_eq_Icc helem
  have hq := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ m + 1) k
  have hm1 : (m + 1) - 1 = m := Nat.succ_sub_one m
  rw [qarySimplexLength_def, hm1] at hq
  have hmul : (∑ i ∈ Finset.range k, (m + 1) ^ i) * m = (m + 1) ^ k - 1 := by
    rw [mul_comm]; omega
  rw [← hmul, Nat.mul_div_cancel _ hm]

private lemma elemWeightSet_Icc_le_card_sub_one (F : Type*) [Field F] [Fintype F]
    {w : F → ℕ} {m : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) :
    m ≤ Fintype.card F - 1 := by
  classical
  have hcard_elem : (elemWeightSet w).ncard = m := by rw [helem, ncard_Icc_one]
  rw [← hcard_elem, elemWeightSet_def]
  calc
    (w '' {a : F | a ≠ 0}).ncard ≤ ({a : F | a ≠ 0} : Set F).ncard :=
        Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card F - 1 := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        have hs : (Set.toFinite ({a : F | a ≠ 0} : Set F)).toFinset =
            Finset.univ.erase (0 : F) := by
          ext a; simp
        rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- If a linear code `C : LinearCode F (Fin n)` of dimension `k ≥ 1` over a finite field `F` is
both `IsFWS w` and `IsMWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`, then `lineMaxWeightCard F w k = m` and
`n = (Fintype.card F ^ k - 1) / (Fintype.card F - 1)`. -/
theorem eq_of_isFWS_of_isMWS_of_one_le [Field F] [Fintype F] {w : F → ℕ}
    (hw : IsCoordWeight w) {m n k : ℕ} (helem : elemWeightSet w = Set.Icc 1 m)
    {C : LinearCode F (Fin n)} (hdim : Module.finrank F C = k) (hk : 1 ≤ k)
    (hfws : IsFWS w (C : Set (Fin n → F))) (hmws : IsMWS w C) :
    lineMaxWeightCard F w k = m ∧ n = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  let q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hm1 : 1 ≤ m := one_le_of_elemWeightSet_eq_Icc helem
  have hm_le_Δ : m ≤ lineMaxWeightCard F w k := by
    rw [← ncard_Icc_one m, ← helem]
    exact ncard_elemWeightSet_le_lineMaxWeightCard hw.map_zero k
  have hmq : m + 1 ≤ q := by have := elemWeightSet_Icc_le_card_sub_one F helem; omega
  have hgeom_le : ∑ i ∈ Finset.range k, (m + 1) ^ i ≤ ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hmq i
  have hn_ub : n ≤ ∑ i ∈ Finset.range k, (m + 1) ^ i := by
    simpa [hdim] using card_le_geomSum_of_isFWS hw helem hfws
  have hmul := mul_eq_of_isFWS_of_isMWS hw helem hfws hmws
  rw [hdim, pow_sub_one_div_eq_geomSum hq1 k] at hmul
  let S_q := ∑ i ∈ Finset.range k, q ^ i
  let S_m := ∑ i ∈ Finset.range k, (m + 1) ^ i
  change n * m = S_q * lineMaxWeightCard F w k at hmul
  have hSq_pos : 1 ≤ S_q := by
    have hle : q ^ 0 ≤ S_q :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
    simpa using hle
  have h1 : S_q * m ≤ S_q * lineMaxWeightCard F w k := Nat.mul_le_mul_left S_q hm_le_Δ
  have h2 : n * m ≤ S_m * m := Nat.mul_le_mul_right m hn_ub
  have h3 : S_m * m ≤ S_q * m := Nat.mul_le_mul_right m hgeom_le
  have hΔ_eq : lineMaxWeightCard F w k = m :=
    Nat.eq_of_mul_eq_mul_left hSq_pos (le_antisymm (hmul ▸ h2.trans h3) h1)
  have hn_eq : n = S_q :=
    Nat.eq_of_mul_eq_mul_right hm1 (le_antisymm (hmul ▸ h2.trans h3) (hmul ▸ h1))
  exact ⟨hΔ_eq, by rw [hn_eq, pow_sub_one_div_eq_geomSum hq1 k]⟩

/-- If a linear code `C : LinearCode F (Fin n)` of dimension `k ≥ 2` over a finite field `F` is
both `IsFWS w` and `IsMWS w` under a coordinate weight function `w` with
`elemWeightSet w = Set.Icc 1 m`, then `lineMaxWeightCard F w k = m`, `m = Fintype.card F - 1`,
and `n = (Fintype.card F ^ k - 1) / (Fintype.card F - 1)`. -/
theorem eq_of_isFWS_of_isMWS [Field F] [Fintype F] {w : F → ℕ} (hw : IsCoordWeight w)
    {m n k : ℕ} (helem : elemWeightSet w = Set.Icc 1 m) {C : LinearCode F (Fin n)}
    (hdim : Module.finrank F C = k) (hk : 2 ≤ k) (hfws : IsFWS w (C : Set (Fin n → F)))
    (hmws : IsMWS w C) :
    lineMaxWeightCard F w k = m ∧ m = Fintype.card F - 1 ∧
      n = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  let q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  obtain ⟨hΔ, hn⟩ := eq_of_isFWS_of_isMWS_of_one_le hw helem hdim (by omega) hfws hmws
  have hmq : m + 1 ≤ q := by have := elemWeightSet_Icc_le_card_sub_one F helem; omega
  have hle_pow : ∀ i ∈ Finset.range k, (m + 1) ^ i ≤ q ^ i := fun i _ ↦ Nat.pow_le_pow_left hmq i
  have hn_ub : n ≤ ∑ i ∈ Finset.range k, (m + 1) ^ i := by
    simpa [hdim] using card_le_geomSum_of_isFWS hw helem hfws
  have hsum_eq : ∑ i ∈ Finset.range k, (m + 1) ^ i = ∑ i ∈ Finset.range k, q ^ i :=
    le_antisymm (Finset.sum_le_sum hle_pow)
      (by have : n = ∑ i ∈ Finset.range k, q ^ i := by rw [hn, pow_sub_one_div_eq_geomSum hq1 k]
          omega)
  have hm1_eq : (m + 1) ^ 1 = q ^ 1 := by
    by_contra hne
    have h1mem : 1 ∈ Finset.range k := Finset.mem_range.mpr hk
    have hstrict := Finset.sum_lt_sum hle_pow
      ⟨1, h1mem, lt_of_le_of_ne (hle_pow 1 h1mem) hne⟩
    omega
  exact ⟨hΔ, by simp only [pow_one] at hm1_eq; omega, hn⟩

end GeneralizedFWS

end Papers.arxiv_2207_08031

end
