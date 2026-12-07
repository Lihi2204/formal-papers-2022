module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.RepresentationComplex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Decomposition and First-Dimensional Expansion of the Representation Complex

Formalizes Section 3.2 (`subsec:on-the-expansion-properties-of-the-representation-complex`) of
Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `repComplexCore K hk c hc`: the subcomplex `R̂ᵏ_c(K)` around a core `c ∈ K.facesOfCard k`.
* `coreWeightRatio`: the proportionality constant `t_c = |R̂ᵏ_c(K)(d-k)| / |R̂ᵏ(K)(d-k)|`.
* `cochainAroundCore`, `restrictToCore`, `glueCoreCochains`: restriction and gluing of
  `1`-cochains across cores.

## Main results

* `simplicialIsoLinkRepComplexCore`: `K_c ≅ R̂ᵏ_c(K)`
  (`the-representation-complex-around-a-core-is-isomorphic-to-links`).
* `weight_repComplex_eq_coreWeightRatio_mul`: weight proportionality `w_{R̂ᵏ} = t_c w_{R̂ᵏ_c}`.
* `cochain1DistToCocycle_repComplex_eq_sum`, `restrictToCore_minimizes_of_minimizes_cocycle`:
  core decomposition of cocycle distance (`distance-core-decomposition`).
* `repComplexCore_expands`: every core subcomplex `R̂ᵏ_c(K)` is a `γ`-coboundary expander
  (`the-representation-around-every-core-is-an-expander`).
* `cochain2NormD1_repComplex_eq_sum` and `repComplex_expands_dim1`: coboundary operator
  decomposition (`co-boundary-operator-around-a-core`) and first-dimensional cocycle expansion
  (`representation-complex-expands-in-first-dimension`).
* `repComplex_not_coboundaryExpander`: witnesses `main.tex:383, 1234` that `R̂ᵏ(K)` has nontrivial
  `1`-cohomology and is not a coboundary expander (here on `Δ₃` for `k = 1`, `G = S₂`).
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

/-! ### Representation Complex Around a Core and Link Isomorphism -/

/-- The representation complex `R̂ᵏ_c(K)` around a core `c ∈ K.facesOfCard k` (`k < d`) packaged
as a pure `(d - k)`-dimensional complex (Definition in Section 3.2, `main.tex:1056-1061`).
Faces are faces `s ∈ R̂ᵏ(K)` every vertex of which contains `c` (equivalently `faceCore s = c` for
`s.card ≥ 2`, and `c ⊆ v` for `s = {v}`). -/
def repComplexCore [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) : PureComplex (Finset V) (d - k) where
  toComplex :=
    { faces := {s : Finset (Finset V) |
        s ∈ (repComplex K k hk.le).toComplex ∧ ∀ v ∈ s, c ⊆ v}
      isRelLowerSet_faces := by
        rintro s ⟨hs, hsub⟩
        exact ⟨((repComplex K k hk.le).toComplex.isRelLowerSet_faces hs).1,
          fun {t} hts htne =>
            ⟨((repComplex K k hk.le).toComplex.isRelLowerSet_faces hs).2 hts htne,
              fun v hv => hsub v (hts hv)⟩⟩ }
  finite_faces := (repComplex K k hk.le).finite_faces.subset fun _ hs => hs.1
  card_le _ hs := (repComplex K k hk.le).card_le _ hs.1
  exists_top_superset s hs := by
    obtain ⟨hsR, hsub⟩ := hs
    obtain ⟨hne, hverts, hstruct⟩ := (mem_repComplex_iff K hk.le).mp hsR
    have hccard : c.card = k := K.card_of_mem_facesOfCard hc
    have hrep_mem : repUnion s ∈ K.toComplex := by
      rcases hstruct with hs1 | ⟨hrepK, _, _⟩
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hs1
        rw [repUnion_singleton]
        exact ((K.mem_facesOfDim k).mp (hverts u (mem_singleton_self u))).1
      · exact hrepK
    obtain ⟨τ, hτK, hτcard, hrepτ⟩ := K.exists_top_superset (repUnion s) hrep_mem
    obtain ⟨v₀, hv₀⟩ := hne
    have hcτ : c ⊆ τ := (hsub v₀ hv₀).trans ((subset_repUnion_of_mem hv₀).trans hrepτ)
    have hτ' : τ ∈ K.facesOfDim (k + (d - k)) :=
      (K.mem_facesOfDim (k + (d - k))).mpr ⟨hτK, by omega⟩
    have hmem := repOfCore_mem_facesOfDim K hk.le (by omega : 1 ≤ d - k) hτ' hcτ hccard
    have htopK := ((repComplex K k hk.le).mem_facesOfDim (d - k)).mp hmem.1
    refine ⟨repOfCore c τ, ⟨htopK.1, fun u hu => ?_⟩, htopK.2, ?_⟩
    · obtain ⟨x, _, rfl⟩ := mem_repOfCore.mp hu
      exact subset_insert x c
    · intro u hu
      have huc : c ⊆ u := hsub u hu
      have hucard : u.card = k + 1 := ((K.mem_facesOfDim k).mp (hverts u hu)).2
      have hsdiff : (u \ c).card = 1 := by rw [card_sdiff_of_subset huc, hucard, hccard]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
      have hxmem : x ∈ u \ c := hx ▸ mem_singleton_self x
      obtain ⟨hxu, hxc⟩ := mem_sdiff.mp hxmem
      have hueq : insert x c = u := by
        calc insert x c = {x} ∪ c := (singleton_union x c).symm
          _ = (u \ c) ∪ c := by rw [hx]
          _ = u := sdiff_union_of_subset huc
      have hxτ : x ∈ τ := hrepτ (mem_repUnion.mpr ⟨u, hu, hxu⟩)
      exact mem_repOfCore.mpr ⟨x, mem_sdiff.mpr ⟨hxτ, hxc⟩, hueq⟩
  exists_top := by
    have hccard : c.card = k := K.card_of_mem_facesOfCard hc
    obtain ⟨τ, hτtop, hcτ⟩ := K.exists_topFaces_superset hc
    have hτ' : τ ∈ K.facesOfDim (k + (d - k)) := by
      have hkd : k + (d - k) = d := by omega
      rw [hkd, ← K.topFaces_eq_facesOfDim]
      exact hτtop
    have hmem := repOfCore_mem_facesOfDim K hk.le (by omega : 1 ≤ d - k) hτ' hcτ hccard
    have htopK := ((repComplex K k hk.le).mem_facesOfDim (d - k)).mp hmem.1
    refine ⟨repOfCore c τ, ⟨htopK.1, fun u hu => ?_⟩, htopK.2⟩
    obtain ⟨x, _, rfl⟩ := mem_repOfCore.mp hu
    exact subset_insert x c

/-- Membership characterization for `repComplexCore`. -/
theorem mem_repComplexCore_iff [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k < d) {c : Finset V} (hc : c ∈ K.facesOfCard k) {s : Finset (Finset V)} :
    s ∈ (repComplexCore K hk c hc).toComplex ↔
      s ∈ (repComplex K k hk.le).toComplex ∧ ∀ v ∈ s, c ⊆ v := by rfl

/-- For any face `s ∈ R̂ᵏ_c(K)` with `2 ≤ s.card`, `faceCore s = c`. -/
theorem faceCore_eq_of_mem_repComplexCore [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k < d) {c : Finset V} (hc : c ∈ K.facesOfCard k) {s : Finset (Finset V)}
    (hs : s ∈ (repComplexCore K hk c hc).toComplex) (h2 : 2 ≤ s.card) :
    faceCore s = c := by
  obtain ⟨hsR, hsub⟩ := hs
  have hccard : c.card = k := K.card_of_mem_facesOfCard hc
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcsub : c ⊆ faceCore s :=
    fun x hx => (mem_faceCore hne).mpr fun v hv => hsub v hv hx
  have hcore_card : (faceCore s).card = k := by
    rcases ((mem_repComplex_iff K hk.le).mp hsR).2.2 with hs1 | ⟨_, _, hcc⟩
    · omega
    · exact hcc
  exact (Finset.eq_of_subset_of_card_le hcsub (by omega)).symm

/-- Membership of an `i`-face (`i ≥ 1`) in `R̂ᵏ_c(K)` is equivalent to membership in `R̂ᵏ(K)` with
`faceCore s = c`. -/
theorem mem_repComplexCore_facesOfDim_of_pos [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k < d) (hi : 1 ≤ i) {c : Finset V} (hc : c ∈ K.facesOfCard k)
    {s : Finset (Finset V)} :
    s ∈ (repComplexCore K hk c hc).facesOfDim i ↔
      s ∈ (repComplex K k hk.le).facesOfDim i ∧ faceCore s = c := by
  rw [(repComplexCore K hk c hc).mem_facesOfDim i, (repComplex K k hk.le).mem_facesOfDim i]
  constructor
  · rintro ⟨hs, hcard⟩
    exact ⟨⟨hs.1, hcard⟩, faceCore_eq_of_mem_repComplexCore K hk hc hs (by omega)⟩
  · rintro ⟨⟨hsR, hcard⟩, hcore⟩
    exact ⟨⟨hsR, fun v hv => hcore ▸ faceCore_subset_of_mem hv⟩, hcard⟩

/-- Helper: every `c ∈ K.facesOfCard k` satisfies `c = ∅ ∨ c ∈ K.toComplex`. -/
theorem mem_facesOfCard_eq_empty_or_mem (K : PureComplex V d) {k : ℕ} {c : Finset V}
    (hc : c ∈ K.facesOfCard k) : c = ∅ ∨ c ∈ K.toComplex := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Or.inl (by simpa using hc)
  · exact Or.inr ((K.mem_facesOfCard_of_pos hkpos).mp hc).1

/-- Lemma `the-representation-complex-around-a-core-is-isomorphic-to-links` (Section 3.2,
`main.tex:1065-1090`): for every core `c ∈ K.facesOfCard k` (`k < d`), the link `K_c` is
simplicially isomorphic to `R̂ᵏ_c(K)`. -/
noncomputable def simplicialIsoLinkRepComplexCore [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k < d) (c : Finset V) (hc : c ∈ K.facesOfCard k) :
    PureComplex.SimplicialIso
      (K.link c (mem_facesOfCard_eq_empty_or_mem K hc)
        (by rw [K.card_of_mem_facesOfCard hc]; omega)).toComplex
      (repComplexCore K hk c hc).toComplex := by
  classical
  have hccard : c.card = k := K.card_of_mem_facesOfCard hc
  have hv₀ : ∃ v : V, True := by
    obtain ⟨τ, _, hτcard⟩ := K.exists_top
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    exact ⟨v, trivial⟩
  let v₀ : V := hv₀.choose
  let f : V → Finset V := fun x => insert x c
  let g : Finset V → V := fun u =>
    if h : (u \ c).card = 1 then (Finset.card_eq_one.mp h).choose else v₀
  have hfg : ∀ x : V, x ∉ c → g (f x) = x := by
    intro x hxc
    have hsdiff : insert x c \ c = {x} := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hyc, hync⟩
        · rfl
        · exact absurd hyc hync
      · rintro rfl
        exact ⟨Or.inl rfl, hxc⟩
    have h1 : (insert x c \ c).card = 1 := by rw [hsdiff, card_singleton]
    simp only [f, g, h1, dite_true]
    set y := (Finset.card_eq_one.mp h1).choose
    have hspec : insert x c \ c = {y} := (Finset.card_eq_one.mp h1).choose_spec
    exact (singleton_injective (hsdiff.symm.trans hspec)).symm
  refine PureComplex.simplicialIsoOfVertexEquiv f g ?_ ?_ ?_ ?_
  · intro x hx
    have hdis : Disjoint ({x} : Finset V) c := (K.mem_link_iff _ _).mp hx |>.2.1
    exact hfg x (Finset.disjoint_singleton_left.mp hdis)
  · intro u hu
    obtain ⟨huR, hcu⟩ := hu
    have hu0 : u ∈ K.facesOfDim k := (mem_repComplex_dim0 K hk.le).mp huR
    have hucard : u.card = k + 1 := ((K.mem_facesOfDim k).mp hu0).2
    have hsub : c ⊆ u := hcu u (mem_singleton_self u)
    have h1 : (u \ c).card = 1 := by rw [card_sdiff_of_subset hsub, hucard, hccard]; omega
    simp only [f, g, h1, dite_true]
    set x := (Finset.card_eq_one.mp h1).choose
    have hx : u \ c = {x} := (Finset.card_eq_one.mp h1).choose_spec
    calc insert x c = {x} ∪ c := (singleton_union x c).symm
      _ = (u \ c) ∪ c := by rw [hx]
      _ = u := sdiff_union_of_subset hsub
  · intro σ hσ
    obtain ⟨hne, hdis, hσcK⟩ := (K.mem_link_iff _ _).mp hσ
    have himg : σ.image f = repOfCore c (σ ∪ c) := by
      rw [repOfCore_eq_image, union_sdiff_cancel_right hdis]
    rw [himg]
    have hsub_all : ∀ u ∈ repOfCore c (σ ∪ c), c ⊆ u := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := mem_repOfCore.mp hu
      exact subset_insert x c
    by_cases h1 : σ.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hxc : x ∉ c := Finset.disjoint_singleton_left.mp hdis
      have hrep1 : repOfCore c ({x} ∪ c) = {insert x c} := by
        rw [← himg, Finset.image_singleton]
      rw [hrep1]
      refine ⟨(mem_repComplex_dim0 K hk.le).mpr
        ((K.mem_facesOfDim k).mpr ⟨by simpa [singleton_union] using hσcK,
          by rw [card_insert_of_notMem hxc, hccard]⟩), fun u hu => ?_⟩
      rw [mem_singleton.mp hu]
      exact subset_insert x c
    · have h2 : 2 ≤ σ.card := by
        have := Finset.card_pos.mpr hne
        omega
      have hσc_dim : σ ∪ c ∈ K.facesOfDim (k + (σ.card - 1)) :=
        (K.mem_facesOfDim _).mpr ⟨hσcK, by
          rw [card_union_of_disjoint hdis, hccard]; omega⟩
      have hmem := repOfCore_mem_facesOfDim K hk.le (by omega : 1 ≤ σ.card - 1) hσc_dim
        subset_union_right hccard
      exact ⟨(((repComplex K k hk.le).mem_facesOfDim _).mp hmem.1).1, hsub_all⟩
  · intro s hs
    obtain ⟨hsR, hsub⟩ := hs
    obtain ⟨hne, hverts, hstruct⟩ := (mem_repComplex_iff K hk.le).mp hsR
    have himg : s.image g = repUnion s \ c := by
      ext x
      simp only [mem_image, mem_sdiff, mem_repUnion]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huc : c ⊆ u := hsub u hu
        have hucard : u.card = k + 1 := ((K.mem_facesOfDim k).mp (hverts u hu)).2
        have h1 : (u \ c).card = 1 := by rw [card_sdiff_of_subset huc, hucard, hccard]; omega
        simp only [g, h1, dite_true]
        set y := (Finset.card_eq_one.mp h1).choose
        have hspec : u \ c = {y} := (Finset.card_eq_one.mp h1).choose_spec
        have hxmem : y ∈ u \ c := by
          have h0 : y ∈ ({y} : Finset V) := mem_singleton_self y
          rwa [← hspec] at h0
        obtain ⟨hxu, hxc⟩ := mem_sdiff.mp hxmem
        exact ⟨⟨u, hu, hxu⟩, hxc⟩
      · rintro ⟨⟨u, hu, hxu⟩, hxc⟩
        have huc : c ⊆ u := hsub u hu
        have hucard : u.card = k + 1 := ((K.mem_facesOfDim k).mp (hverts u hu)).2
        have h1 : (u \ c).card = 1 := by rw [card_sdiff_of_subset huc, hucard, hccard]; omega
        refine ⟨u, hu, ?_⟩
        simp only [g, h1, dite_true]
        set y := (Finset.card_eq_one.mp h1).choose
        have hspec : u \ c = {y} := (Finset.card_eq_one.mp h1).choose_spec
        have hxmem : x ∈ u \ c := mem_sdiff.mpr ⟨hxu, hxc⟩
        rw [hspec, mem_singleton] at hxmem
        exact hxmem.symm
    rw [himg, K.mem_link_iff]
    obtain ⟨v₀, hv₀⟩ := hne
    have hcv₀ : c ⊆ v₀ := hsub v₀ hv₀
    have hc_rep : c ⊆ repUnion s := hcv₀.trans (subset_repUnion_of_mem hv₀)
    have hrep_mem : repUnion s ∈ K.toComplex := by
      rcases hstruct with hs1 | ⟨hrepK, _, _⟩
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hs1
        rw [repUnion_singleton]
        exact ((K.mem_facesOfDim k).mp (hverts u (mem_singleton_self u))).1
      · exact hrepK
    refine ⟨?_, disjoint_sdiff_self_left, ?_⟩
    · have hv₀card : v₀.card = k + 1 := ((K.mem_facesOfDim k).mp (hverts v₀ hv₀)).2
      have hpos : 0 < (v₀ \ c).card := by rw [card_sdiff_of_subset hcv₀, hv₀card, hccard]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, sdiff_subset_sdiff (subset_repUnion_of_mem hv₀) Subset.rfl hx⟩
    · rwa [sdiff_union_of_subset hc_rep]

/-- Proportionality constant `t_c = |R̂ᵏ_c(K)(d - k)| / |R̂ᵏ(K)(d - k)|` (Section 3.2,
`main.tex:1097-1107`). -/
noncomputable def coreWeightRatio [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) : ℝ :=
  ((repComplexCore K hk c hc).topFaces.card : ℝ) / ((repComplex K k hk.le).topFaces.card : ℝ)

theorem coreWeightRatio_nonneg [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) : 0 ≤ coreWeightRatio K hk c hc := by
  unfold coreWeightRatio
  exact div_nonneg (Nat.cast_nonneg (repComplexCore K hk c hc).topFaces.card)
    (Nat.cast_nonneg _)

/-- Lemma (Section 3.2, `main.tex:1097-1107`): for every face `s ∈ R̂ᵏ_c(K)` of dimension `≥ 1`
(so `faceCore s = c`), `w_{R̂ᵏ(K)}(s) = t_c * w_{R̂ᵏ_c(K)}(s)`. -/
theorem weight_repComplex_eq_coreWeightRatio_mul [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k < d) {c : Finset V} (hc : c ∈ K.facesOfCard k)
    {s : Finset (Finset V)} (hs : s ∈ (repComplexCore K hk c hc).toComplex) (h2 : 2 ≤ s.card) :
    (repComplex K k hk.le).weight s =
      coreWeightRatio K hk c hc * (repComplexCore K hk c hc).weight s := by
  classical
  have hfilt :
      (repComplex K k hk.le).topFaces.filter (fun τ => s ⊆ τ) =
        (repComplexCore K hk c hc).topFaces.filter (fun τ => s ⊆ τ) := by
    ext τ
    simp only [mem_filter]
    constructor
    · rintro ⟨hτtop, hsτ⟩
      rw [(repComplex K k hk.le).topFaces_eq_facesOfDim] at hτtop
      have hcore_s : faceCore s = c := faceCore_eq_of_mem_repComplexCore K hk hc hs h2
      have hcore_τ : faceCore τ = c := by
        have hsub : faceCore τ ⊆ faceCore s := fun x hx =>
          (mem_faceCore (Finset.card_pos.mp (by omega))).mpr
            fun v hv => faceCore_subset_of_mem (hsτ hv) hx
        have hccard : c.card = k := K.card_of_mem_facesOfCard hc
        have hτc :=
          ((mem_repComplex_facesOfDim_of_pos K hk.le (by omega : 1 ≤ d - k)).mp hτtop).2.2.2
        have h1 : faceCore τ = faceCore s :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcore_s]; omega)
        exact h1.trans hcore_s
      rw [(repComplexCore K hk c hc).topFaces_eq_facesOfDim]
      exact ⟨(mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k) hc).mpr
        ⟨hτtop, hcore_τ⟩, hsτ⟩
    · rintro ⟨hτtop, hsτ⟩
      rw [(repComplexCore K hk c hc).topFaces_eq_facesOfDim] at hτtop
      rw [(repComplex K k hk.le).topFaces_eq_facesOfDim]
      exact ⟨((mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k) hc).mp hτtop).1,
        hsτ⟩
  rw [(repComplex K k hk.le).weight_eq_div, (repComplexCore K hk c hc).weight_eq_div,
    coreWeightRatio, hfilt]
  have hne : ((repComplexCore K hk c hc).topFaces.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (repComplexCore K hk c hc).topFaces_card_pos.ne'
  field_simp [hne]

/-! ### Core Decomposition of Cochains and First-Dimensional Expansion -/

section CochainDecomposition

variable {G : Type*} [Group G]

/-- The `1`-cochain `αᶜ` restricted around core `c` (Definition `co-chain-around-core`,
Section 3.2 `main.tex:1120-1129`): equals `α u v` if `u ∩ v = c`, and `1` otherwise. -/
noncomputable def cochainAroundCore [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    (c : Finset V) (α : TauCeti.Cochain (repComplex K k hk).toTwoComplex G) :
    TauCeti.Cochain (repComplex K k hk).toTwoComplex G :=
  TauCeti.Cochain.ofFn (repComplex K k hk).toTwoComplex
    (fun u v => if u ∩ v = c then α u v else 1)
    (fun u v _ => by
      rw [inter_comm u v]
      split_ifs
      · exact α.apply_swap u v
      · simp)

open TauCeti (Cochain) in
@[simp]
theorem cochainAroundCore_apply_of_adj [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    (c : Finset V) (α : TauCeti.Cochain (repComplex K k hk).toTwoComplex G)
    {u v : Finset V} (huv : (repComplex K k hk).toTwoComplex.Adj u v) :
    cochainAroundCore K hk c α u v = if u ∩ v = c then α u v else 1 :=
  Cochain.ofFn_apply_of_adj (X := (repComplex K k hk).toTwoComplex) _ huv

/-- The `1`-cochain on `R̂ᵏ_c(K)` obtained by restricting `α ∈ C¹(R̂ᵏ(K); G)` to edges with core
`c`. -/
noncomputable def restrictToCore [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (c : Finset V) (hc : c ∈ K.facesOfCard k)
    (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    TauCeti.Cochain (repComplexCore K hk c hc).toTwoComplex G :=
  TauCeti.Cochain.ofFn (repComplexCore K hk c hc).toTwoComplex
    (fun u v => α u v) (fun u v _ => α.apply_swap u v)

open TauCeti (Cochain) in
@[simp]
theorem restrictToCore_apply_of_adj [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (c : Finset V) (hc : c ∈ K.facesOfCard k)
    (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G)
    {u v : Finset V} (huv : (repComplexCore K hk c hc).toTwoComplex.Adj u v) :
    restrictToCore K hk c hc α u v = α u v :=
  Cochain.ofFn_apply_of_adj (X := (repComplexCore K hk c hc).toTwoComplex) _ huv

/-- Adjacency in `R̂ᵏ_c(K)` implies adjacency in `R̂ᵏ(K)` with `u ∩ v = c`. -/
theorem adj_repComplex_of_adj_repComplexCore [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k < d) {c : Finset V} (hc : c ∈ K.facesOfCard k) {u v : Finset V}
    (huv : (repComplexCore K hk c hc).toTwoComplex.Adj u v) :
    (repComplex K k hk.le).toTwoComplex.Adj u v ∧ u ∩ v = c := by
  have he := ((repComplexCore K hk c hc).toTwoComplex.adj_iff_pair_mem_edges u v).mp huv
  rw [(repComplexCore K hk c hc).toTwoComplex_edges,
    mem_repComplexCore_facesOfDim_of_pos K hk le_rfl hc, faceCore_pair] at he
  exact ⟨((repComplex K k hk.le).toTwoComplex.adj_iff_pair_mem_edges u v).mpr
    ((repComplex K k hk.le).toTwoComplex_edges ▸ he.1), he.2⟩

/-- Adjacency in `R̂ᵏ(K)` with `u ∩ v = c` implies adjacency in `R̂ᵏ_c(K)`. -/
theorem adj_repComplexCore_of_adj_repComplex [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k < d) {c : Finset V} (hc : c ∈ K.facesOfCard k) {u v : Finset V}
    (huv : (repComplex K k hk.le).toTwoComplex.Adj u v) (hinter : u ∩ v = c) :
    (repComplexCore K hk c hc).toTwoComplex.Adj u v := by
  have he := ((repComplex K k hk.le).toTwoComplex.adj_iff_pair_mem_edges u v).mp huv
  rw [(repComplex K k hk.le).toTwoComplex_edges] at he
  rw [(repComplexCore K hk c hc).toTwoComplex.adj_iff_pair_mem_edges,
    (repComplexCore K hk c hc).toTwoComplex_edges,
    mem_repComplexCore_facesOfDim_of_pos K hk le_rfl hc, faceCore_pair]
  exact ⟨he, hinter⟩

/-- Every edge `{u, v}` of `R̂ᵏ(K)` has its core `u ∩ v` in `K.facesOfCard k`. -/
theorem inter_mem_facesOfCard_of_adj_repComplex [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k ≤ d) {u v : Finset V}
    (huv : (repComplex K k hk).toTwoComplex.Adj u v) :
    u ∩ v ∈ K.facesOfCard k := by
  have ⟨_, hu, _, _, hcard⟩ := (repComplex_adj_iff K hk).mp huv
  have huK := ((K.mem_facesOfDim k).mp hu).1
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : u ∩ v = ∅ := Finset.card_eq_zero.mp hcard
    simp [this]
  · refine (K.mem_facesOfCard_of_pos hkpos).mpr ⟨?_, hcard⟩
    exact (K.toComplex.isRelLowerSet_faces huK).2 inter_subset_left (Finset.card_pos.mp (by omega))

/-- Lemma (Section 3.2, `main.tex:1131-1145`): on every edge `(u, v)` of `R̂ᵏ(K)`, at most one core
`c ∈ K.facesOfCard k` satisfies `αᶜ(u, v) ≠ 1` (namely `c = u ∩ v`), and `α(u, v)` equals
`α^{u ∩ v}(u, v)`. -/
theorem cochainAroundCore_unique_support [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k ≤ d) (α : TauCeti.Cochain (repComplex K k hk).toTwoComplex G)
    {u v : Finset V} (huv : (repComplex K k hk).toTwoComplex.Adj u v) :
    cochainAroundCore K hk (u ∩ v) α u v = α u v ∧
      ∀ c, c ≠ u ∩ v → cochainAroundCore K hk c α u v = 1 := by
  refine ⟨by simp [cochainAroundCore_apply_of_adj K hk _ α huv], fun c hc => ?_⟩
  rw [cochainAroundCore_apply_of_adj K hk c α huv]
  simp [hc.symm]

/-- Relation between `cochain1Dist` around core `c` in `R̂ᵏ(K)` and `cochain1Dist` in `R̂ᵏ_c(K)`. -/
theorem cochain1Dist_aroundCore_eq [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    {c : Finset V} (hc : c ∈ K.facesOfCard k)
    (α β : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.cochain1Dist (repComplex K k hk.le)
        (cochainAroundCore K hk.le c α) (cochainAroundCore K hk.le c β) =
      coreWeightRatio K hk c hc *
        PureComplex.cochain1Dist (repComplexCore K hk c hc)
          (restrictToCore K hk c hc α) (restrictToCore K hk c hc β) := by
  classical
  rw [PureComplex.cochain1Dist_eq, PureComplex.cochain1Dist_eq,
    PureComplex.faceNorm_eq_sum, PureComplex.faceNorm_eq_sum, Finset.mul_sum]
  have hfilt :
      ((repComplex K k hk.le).facesOfDim 1).filter
          (fun e => ∃ u ∈ e, ∃ v ∈ e,
            cochainAroundCore K hk.le c α u v ≠ cochainAroundCore K hk.le c β u v) =
        ((repComplexCore K hk c hc).facesOfDim 1).filter
          (fun e => ∃ u ∈ e, ∃ v ∈ e,
            restrictToCore K hk c hc α u v ≠ restrictToCore K hk c hc β u v) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, u, hu, v, hv, hne⟩
      have huv : u ≠ v := by rintro rfl; exact hne (by simp)
      have hadj : (repComplex K k hk.le).toTwoComplex.Adj u v :=
        (repComplex K k hk.le).toTwoComplex.adj_of_mem_edges
          ((repComplex K k hk.le).toTwoComplex_edges ▸ he) hu hv huv
      rw [cochainAroundCore_apply_of_adj K hk.le c α hadj,
        cochainAroundCore_apply_of_adj K hk.le c β hadj] at hne
      have hinter : u ∩ v = c := by by_contra h; exact hne (by simp [h])
      have he_eq : e = {u, v} := by
        have hcard : e.card = 2 := ((repComplex K k hk.le).mem_facesOfDim 1).mp he |>.2
        exact (Finset.eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
          (by rw [hcard, Finset.card_pair huv])).symm
      have hec : e ∈ (repComplexCore K hk c hc).facesOfDim 1 := by
        rw [mem_repComplexCore_facesOfDim_of_pos K hk le_rfl hc, he_eq, faceCore_pair]
        exact ⟨he_eq ▸ he, hinter⟩
      have hadjc := adj_repComplexCore_of_adj_repComplex K hk hc hadj hinter
      refine ⟨hec, u, hu, v, hv, ?_⟩
      rw [restrictToCore_apply_of_adj K hk c hc α hadjc,
        restrictToCore_apply_of_adj K hk c hc β hadjc]
      simpa [hinter] using hne
    · rintro ⟨hec, u, hu, v, hv, hne⟩
      have huv : u ≠ v := by rintro rfl; exact hne (by simp)
      have hadjc : (repComplexCore K hk c hc).toTwoComplex.Adj u v :=
        (repComplexCore K hk c hc).toTwoComplex.adj_of_mem_edges
          ((repComplexCore K hk c hc).toTwoComplex_edges ▸ hec) hu hv huv
      have ⟨hadj, hinter⟩ := adj_repComplex_of_adj_repComplexCore K hk hc hadjc
      rw [restrictToCore_apply_of_adj K hk c hc α hadjc,
        restrictToCore_apply_of_adj K hk c hc β hadjc] at hne
      have he : e ∈ (repComplex K k hk.le).facesOfDim 1 :=
        ((mem_repComplexCore_facesOfDim_of_pos K hk le_rfl hc).mp hec).1
      refine ⟨he, u, hu, v, hv, ?_⟩
      rw [cochainAroundCore_apply_of_adj K hk.le c α hadj,
        cochainAroundCore_apply_of_adj K hk.le c β hadj]
      simpa [hinter] using hne
  rw [hfilt]
  refine Finset.sum_congr rfl fun e he => ?_
  have hec := (mem_filter.mp he).1
  have he_mem := ((repComplexCore K hk c hc).mem_facesOfDim 1).mp hec
  exact weight_repComplex_eq_coreWeightRatio_mul K hk hc he_mem.1 (by omega)

/-- Core sum decomposition of `cochain1Dist` in `R̂ᵏ(K)` (generalizing Corollary `main.tex:1146`).
-/
theorem cochain1Dist_repComplex_eq_sum [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (α β : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.cochain1Dist (repComplex K k hk.le) α β =
      ∑ c ∈ (K.facesOfCard k).attach,
        coreWeightRatio K hk c.1 c.2 *
          PureComplex.cochain1Dist (repComplexCore K hk c.1 c.2)
            (restrictToCore K hk c.1 c.2 α) (restrictToCore K hk c.1 c.2 β) := by
  classical
  have hrew : ∀ c : {c // c ∈ K.facesOfCard k},
      coreWeightRatio K hk c.1 c.2 *
          PureComplex.cochain1Dist (repComplexCore K hk c.1 c.2)
            (restrictToCore K hk c.1 c.2 α) (restrictToCore K hk c.1 c.2 β) =
        PureComplex.cochain1Dist (repComplex K k hk.le)
          (cochainAroundCore K hk.le c.1 α) (cochainAroundCore K hk.le c.1 β) :=
    fun c => (cochain1Dist_aroundCore_eq K hk c.2 α β).symm
  simp_rw [hrew, PureComplex.cochain1Dist_eq, PureComplex.faceNorm_eq_sum]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext e
    simp only [mem_filter, mem_biUnion, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨he, u, hu, v, hv, hne⟩
      have huv : u ≠ v := by rintro rfl; exact hne (by simp)
      have hadj : (repComplex K k hk.le).toTwoComplex.Adj u v :=
        (repComplex K k hk.le).toTwoComplex.adj_of_mem_edges
          ((repComplex K k hk.le).toTwoComplex_edges ▸ he) hu hv huv
      refine ⟨u ∩ v, inter_mem_facesOfCard_of_adj_repComplex K hk.le hadj, he, u, hu, v, hv, ?_⟩
      rw [cochainAroundCore_apply_of_adj K hk.le _ α hadj,
        cochainAroundCore_apply_of_adj K hk.le _ β hadj]
      simpa using hne
    · rintro ⟨c, _, he, u, hu, v, hv, hne⟩
      have huv : u ≠ v := by rintro rfl; exact hne (by simp)
      have hadj : (repComplex K k hk.le).toTwoComplex.Adj u v :=
        (repComplex K k hk.le).toTwoComplex.adj_of_mem_edges
          ((repComplex K k hk.le).toTwoComplex_edges ▸ he) hu hv huv
      rw [cochainAroundCore_apply_of_adj K hk.le c α hadj,
        cochainAroundCore_apply_of_adj K hk.le c β hadj] at hne
      have hinter : u ∩ v = c := by by_contra h; exact hne (by simp [h])
      exact ⟨he, u, hu, v, hv, by simpa [hinter] using hne⟩
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨he, u₁, hu₁, v₁, hv₁, hne₁⟩ := mem_filter.mp he₁
    obtain ⟨_, u₂, hu₂, v₂, hv₂, hne₂⟩ := mem_filter.mp he₂
    have huv₁ : u₁ ≠ v₁ := by rintro rfl; exact hne₁ (by simp)
    have huv₂ : u₂ ≠ v₂ := by rintro rfl; exact hne₂ (by simp)
    have hadj₁ := (repComplex K k hk.le).toTwoComplex.adj_of_mem_edges
      ((repComplex K k hk.le).toTwoComplex_edges ▸ he) hu₁ hv₁ huv₁
    have hadj₂ := (repComplex K k hk.le).toTwoComplex.adj_of_mem_edges
      ((repComplex K k hk.le).toTwoComplex_edges ▸ he) hu₂ hv₂ huv₂
    rw [cochainAroundCore_apply_of_adj K hk.le _ α hadj₁,
      cochainAroundCore_apply_of_adj K hk.le _ β hadj₁] at hne₁
    rw [cochainAroundCore_apply_of_adj K hk.le _ α hadj₂,
      cochainAroundCore_apply_of_adj K hk.le _ β hadj₂] at hne₂
    have h1 : u₁ ∩ v₁ = c₁.1 := by by_contra h; exact hne₁ (by simp [h])
    have h2 : u₂ ∩ v₂ = c₂.1 := by by_contra h; exact hne₂ (by simp [h])
    have hcard : e.card = 2 := ((repComplex K k hk.le).mem_facesOfDim 1).mp he |>.2
    have he1 : e = {u₁, v₁} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩)
      (by rw [hcard, Finset.card_pair huv₁])).symm
    have he2 : e = {u₂, v₂} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩)
      (by rw [hcard, Finset.card_pair huv₂])).symm
    have hfc1 : faceCore e = c₁.1 := by rw [he1, faceCore_pair, h1]
    have hfc2 : faceCore e = c₂.1 := by rw [he2, faceCore_pair, h2]
    exact hne (Subtype.ext (hfc1.symm.trans hfc2))

/-- Corollary (Section 3.2, `main.tex:1146-1148`): `‖α‖_{R̂ᵏ} = ∑_c ‖αᶜ‖_{R̂ᵏ}`. -/
theorem cochain1Norm_repComplex_eq_sum [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.cochain1Norm (repComplex K k hk.le) α =
      ∑ c ∈ K.facesOfCard k,
        PureComplex.cochain1Norm (repComplex K k hk.le) (cochainAroundCore K hk.le c α) := by
  classical
  have h1 : PureComplex.cochain1Norm (repComplex K k hk.le) α =
      PureComplex.cochain1Dist (repComplex K k hk.le) α 1 := by
    rw [PureComplex.cochain1Norm_eq, PureComplex.cochain1Dist_eq]; congr 1
  have h2 : ∀ c, PureComplex.cochain1Norm (repComplex K k hk.le) (cochainAroundCore K hk.le c α) =
      PureComplex.cochain1Dist (repComplex K k hk.le)
        (cochainAroundCore K hk.le c α) (cochainAroundCore K hk.le c 1) := by
    intro c
    have hone : cochainAroundCore K hk.le c (1 : TauCeti.Cochain _ G) = 1 := by
      ext u v huv
      rw [cochainAroundCore_apply_of_adj K hk.le c 1 huv]
      simp
    rw [hone, PureComplex.cochain1Norm_eq, PureComplex.cochain1Dist_eq]; congr 1
  rw [h1, cochain1Dist_repComplex_eq_sum K hk α 1]
  rw [← Finset.sum_attach (s := K.facesOfCard k)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h2 c.1, cochain1Dist_aroundCore_eq K hk c.2 α 1]

/-- Lemma `co-boundary-operator-around-a-core` (Section 3.2, `main.tex:1193-1214`):
every triangle `{u, v, w}` of `R̂ᵏ(K)` has all three edges sharing the core `faceCore {u, v, w}`,
so `(d₁ α)ᶜ = d₁ (αᶜ)` and `‖d₁ α‖_{R̂ᵏ} = ∑_c t_c ‖d₁ (α|_c)‖_{R̂ᵏ_c}`. -/
theorem cochain2NormD1_repComplex_eq_sum [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k < d) (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.cochain2NormD1 (repComplex K k hk.le) α =
      ∑ c ∈ (K.facesOfCard k).attach,
        coreWeightRatio K hk c.1 c.2 *
          PureComplex.cochain2NormD1 (repComplexCore K hk c.1 c.2)
            (restrictToCore K hk c.1 c.2 α) := by
  classical
  rw [PureComplex.cochain2NormD1_eq, PureComplex.faceNorm_eq_sum]
  have hterm : ∀ c : {c // c ∈ K.facesOfCard k},
      coreWeightRatio K hk c.1 c.2 *
          PureComplex.cochain2NormD1 (repComplexCore K hk c.1 c.2)
            (restrictToCore K hk c.1 c.2 α) =
        ∑ t ∈ ((repComplexCore K hk c.1 c.2).facesOfDim 2).filter
            (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1),
          (repComplex K k hk.le).weight t := by
    intro c
    rw [PureComplex.cochain2NormD1_eq, PureComplex.faceNorm_eq_sum, Finset.mul_sum]
    have hfilt :
        ((repComplexCore K hk c.1 c.2).facesOfDim 2).filter
            (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t,
              (restrictToCore K hk c.1 c.2 α).holonomy u v w ≠ 1) =
          ((repComplexCore K hk c.1 c.2).facesOfDim 2).filter
            (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1) := by
      ext t
      simp only [mem_filter]
      refine and_congr_right fun ht => exists_congr fun u => and_congr_right fun hu =>
        exists_congr fun v => and_congr_right fun hv =>
        exists_congr fun w => and_congr_right fun hw => ?_
      by_cases huv : u = v
      · subst huv; simp [TauCeti.Cochain.holonomy_self_left]
      by_cases hvw : v = w
      · subst hvw; simp [TauCeti.Cochain.holonomy_self_right]
      by_cases hwu : w = u
      · subst hwu; simp [TauCeti.Cochain.holonomy_self_left_right]
      have htri := (repComplexCore K hk c.1 c.2).toTwoComplex_triangles ▸ ht
      have h1 := (repComplexCore K hk c.1 c.2).toTwoComplex.adj_of_mem_triangles htri hu hv huv
      have h2 := (repComplexCore K hk c.1 c.2).toTwoComplex.adj_of_mem_triangles htri hv hw hvw
      have h3 := (repComplexCore K hk c.1 c.2).toTwoComplex.adj_of_mem_triangles htri hw hu hwu
      simp only [TauCeti.Cochain.holonomy_def,
        restrictToCore_apply_of_adj K hk c.1 c.2 α h1,
        restrictToCore_apply_of_adj K hk c.1 c.2 α h2,
        restrictToCore_apply_of_adj K hk c.1 c.2 α h3]
    rw [hfilt]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht2 := (mem_filter.mp ht).1
    have ht_mem := ((repComplexCore K hk c.1 c.2).mem_facesOfDim 2).mp ht2
    exact (weight_repComplex_eq_coreWeightRatio_mul K hk c.2 ht_mem.1 (by omega)).symm
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext t
    simp only [mem_filter, mem_biUnion, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨ht, hhol⟩
      obtain ⟨htcard, hverts, _, hcore_card⟩ :=
        (mem_repComplex_facesOfDim_of_pos K hk.le (by omega : 1 ≤ 2)).mp ht
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      have hv₀K := ((K.mem_facesOfDim k).mp (hverts v₀ hv₀)).1
      have hcmem : faceCore t ∈ K.facesOfCard k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [Finset.card_eq_zero.mp hcore_card]
        · exact (K.mem_facesOfCard_of_pos hkpos).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hv₀K).2 (faceCore_subset_of_mem hv₀)
              (Finset.card_pos.mp (by omega)), hcore_card⟩
      exact ⟨faceCore t, hcmem,
        (mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ 2) hcmem).mpr ⟨ht, rfl⟩, hhol⟩
    · rintro ⟨c, hc, htc, hhol⟩
      exact ⟨((mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ 2) hc).mp htc).1, hhol⟩
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have h1 := ((mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ 2) c₁.2).mp
      (mem_filter.mp ht₁).1).2
    have h2 := ((mem_repComplexCore_facesOfDim_of_pos K hk (by omega : 1 ≤ 2) c₂.2).mp
      (mem_filter.mp ht₂).1).2
    exact hne (Subtype.ext (h1.symm.trans h2))

/-- A `1`-cochain `α` on `R̂ᵏ(K)` is a `1`-cocycle iff every core restriction `α|_c` is a
`1`-cocycle on `R̂ᵏ_c(K)`. -/
theorem isOneCocycle_repComplex_iff [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.IsOneCocycle (repComplex K k hk.le) α ↔
      ∀ (c : Finset V) (hc : c ∈ K.facesOfCard k),
        PureComplex.IsOneCocycle (repComplexCore K hk c hc) (restrictToCore K hk c hc α) := by
  rw [← PureComplex.cochain2NormD1_eq_zero_iff, cochain2NormD1_repComplex_eq_sum K hk α]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (coreWeightRatio_nonneg K hk c.1 c.2) (PureComplex.cochain2NormD1_nonneg _ _)]
  constructor
  · intro h c hc
    have hc_pos : 0 < coreWeightRatio K hk c hc := by
      unfold coreWeightRatio
      have h1 : 0 < ((repComplexCore K hk c hc).topFaces.card : ℝ) :=
        Nat.cast_pos.mpr (repComplexCore K hk c hc).topFaces_card_pos
      have h2 : 0 < ((repComplex K k hk.le).topFaces.card : ℝ) :=
        Nat.cast_pos.mpr (repComplex K k hk.le).topFaces_card_pos
      exact div_pos h1 h2
    have hzero := h ⟨c, hc⟩ (mem_attach _ _)
    rw [mul_eq_zero] at hzero
    exact (PureComplex.cochain2NormD1_eq_zero_iff _).mp (hzero.resolve_left hc_pos.ne')
  · intro h c _
    rw [(PureComplex.cochain2NormD1_eq_zero_iff _).mpr (h c.1 c.2), mul_zero]

/-- Glue a family of `1`-cochains `β_c ∈ C¹(R̂ᵏ_c(K); G)` across all cores `c ∈ K.facesOfCard k`
into a single `1`-cochain on `R̂ᵏ(K)`. -/
noncomputable def glueCoreCochains [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (β : ∀ (c : Finset V) (hc : c ∈ K.facesOfCard k),
      TauCeti.Cochain (repComplexCore K hk c hc).toTwoComplex G) :
    TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G :=
  TauCeti.Cochain.ofFn (repComplex K k hk.le).toTwoComplex
    (fun u v => if hc : u ∩ v ∈ K.facesOfCard k then β (u ∩ v) hc u v else 1)
    (fun u v _ => by
      have heq : v ∩ u = u ∩ v := inter_comm v u
      have hswap : ∀ {c₁ c₂ : Finset V} (_ : c₁ = c₂)
          (hc₁ : c₁ ∈ K.facesOfCard k) (hc₂ : c₂ ∈ K.facesOfCard k),
          β c₁ hc₁ v u = (β c₂ hc₂ u v)⁻¹ := by
        rintro c _ rfl hc _
        exact (β c hc).apply_swap u v
      by_cases hc : u ∩ v ∈ K.facesOfCard k
      · have hc' : v ∩ u ∈ K.facesOfCard k := heq ▸ hc
        simp only [hc, hc', dite_true]
        exact hswap heq hc' hc
      · have hc' : v ∩ u ∉ K.facesOfCard k := heq ▸ hc
        simp only [hc, hc', dite_false, inv_one])

/-- Restricting `glueCoreCochains` to core `c` recovers `β c hc`. -/
theorem restrictToCore_glueCoreCochains [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (β : ∀ (c : Finset V) (hc : c ∈ K.facesOfCard k),
      TauCeti.Cochain (repComplexCore K hk c hc).toTwoComplex G)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) :
    restrictToCore K hk c hc (glueCoreCochains K hk β) = β c hc := by
  ext u v huv
  have ⟨hadj, hinter⟩ := adj_repComplex_of_adj_repComplexCore K hk hc huv
  rw [restrictToCore_apply_of_adj K hk c hc _ huv, glueCoreCochains,
    TauCeti.Cochain.ofFn_apply_of_adj _ hadj]
  have hc' : u ∩ v ∈ K.facesOfCard k := hinter ▸ hc
  simp only [hc', dite_true]
  subst hinter
  rfl

/-- Lemma `distance-core-decomposition` (Section 3.2, `main.tex:1151-1184`):
the distance from `α ∈ C¹(R̂ᵏ(K); G)` to the `1`-cocycles `Z¹(R̂ᵏ(K); G)` decomposes as the
`t_c`-weighted sum of the core distances `dist(α|_c, Z¹(R̂ᵏ_c(K); G))`. -/
theorem cochain1DistToCocycle_repComplex_eq_sum [DecidableEq V] [Finite G]
    (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (α : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G) :
    PureComplex.cochain1DistToCocycle (repComplex K k hk.le) α =
      ∑ c ∈ (K.facesOfCard k).attach,
        coreWeightRatio K hk c.1 c.2 *
          PureComplex.cochain1DistToCocycle (repComplexCore K hk c.1 c.2)
            (restrictToCore K hk c.1 c.2 α) := by
  apply le_antisymm
  · -- `≤`: pick optimal cocycle `z_c` on each core `c` and glue them into a global cocycle `z`.
    choose z hz_coc hz_dist using fun (c : {c // c ∈ K.facesOfCard k}) =>
      PureComplex.exists_cochain1Dist_eq_distToCocycle
        (repComplexCore K hk c.1 c.2) (restrictToCore K hk c.1 c.2 α)
    let zg := glueCoreCochains K hk (fun c hc => z ⟨c, hc⟩)
    have hzg_coc : PureComplex.IsOneCocycle (repComplex K k hk.le) zg := by
      rw [isOneCocycle_repComplex_iff K hk]
      intro c hc
      rw [restrictToCore_glueCoreCochains]
      exact hz_coc ⟨c, hc⟩
    refine (PureComplex.cochain1DistToCocycle_le _ α zg hzg_coc).trans_eq ?_
    rw [cochain1Dist_repComplex_eq_sum K hk α zg]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [restrictToCore_glueCoreCochains, hz_dist c]
  · -- `≥`: every global cocycle `z` restricts to a cocycle on every core `c`.
    obtain ⟨z, hz_coc, hz_dist⟩ :=
      PureComplex.exists_cochain1Dist_eq_distToCocycle (repComplex K k hk.le) α
    rw [← hz_dist, cochain1Dist_repComplex_eq_sum K hk α z]
    refine Finset.sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (coreWeightRatio_nonneg K hk c.1 c.2)
    exact PureComplex.cochain1DistToCocycle_le _ _ _
      ((isOneCocycle_repComplex_iff K hk z).mp hz_coc c.1 c.2)

/-- Minimizer form of Lemma `distance-core-decomposition` (`main.tex:1154`):
any cocycle `z ∈ Z¹(R̂ᵏ(K); G)` attaining `dist(α, Z¹(R̂ᵏ(K); G))` restricts on every core `c` to
a cocycle attaining `dist(α|_c, Z¹(R̂ᵏ_c(K); G))`. -/
theorem restrictToCore_minimizes_of_minimizes_cocycle [DecidableEq V] [Finite G]
    (K : PureComplex V d) {k : ℕ} (hk : k < d)
    (α z : TauCeti.Cochain (repComplex K k hk.le).toTwoComplex G)
    (hz : PureComplex.IsOneCocycle (repComplex K k hk.le) z)
    (hmin : PureComplex.cochain1Dist (repComplex K k hk.le) α z =
      PureComplex.cochain1DistToCocycle (repComplex K k hk.le) α)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) :
    PureComplex.cochain1Dist (repComplexCore K hk c hc)
        (restrictToCore K hk c hc α) (restrictToCore K hk c hc z) =
      PureComplex.cochain1DistToCocycle (repComplexCore K hk c hc)
        (restrictToCore K hk c hc α) := by
  have hge : ∀ c' : {c // c ∈ K.facesOfCard k},
      coreWeightRatio K hk c'.1 c'.2 *
        PureComplex.cochain1DistToCocycle (repComplexCore K hk c'.1 c'.2)
          (restrictToCore K hk c'.1 c'.2 α) ≤
      coreWeightRatio K hk c'.1 c'.2 *
        PureComplex.cochain1Dist (repComplexCore K hk c'.1 c'.2)
          (restrictToCore K hk c'.1 c'.2 α) (restrictToCore K hk c'.1 c'.2 z) := by
    intro c'
    exact mul_le_mul_of_nonneg_left
      (PureComplex.cochain1DistToCocycle_le _ _ _
        ((isOneCocycle_repComplex_iff K hk z).mp hz c'.1 c'.2))
      (coreWeightRatio_nonneg K hk c'.1 c'.2)
  have hsum_eq :
      ∑ c' ∈ (K.facesOfCard k).attach,
        coreWeightRatio K hk c'.1 c'.2 *
          PureComplex.cochain1Dist (repComplexCore K hk c'.1 c'.2)
            (restrictToCore K hk c'.1 c'.2 α) (restrictToCore K hk c'.1 c'.2 z) =
      ∑ c' ∈ (K.facesOfCard k).attach,
        coreWeightRatio K hk c'.1 c'.2 *
          PureComplex.cochain1DistToCocycle (repComplexCore K hk c'.1 c'.2)
            (restrictToCore K hk c'.1 c'.2 α) := by
    rw [← cochain1Dist_repComplex_eq_sum K hk α z, hmin,
      cochain1DistToCocycle_repComplex_eq_sum K hk α]
  have hterm :
      coreWeightRatio K hk c hc *
        PureComplex.cochain1Dist (repComplexCore K hk c hc)
          (restrictToCore K hk c hc α) (restrictToCore K hk c hc z) =
      coreWeightRatio K hk c hc *
        PureComplex.cochain1DistToCocycle (repComplexCore K hk c hc)
          (restrictToCore K hk c hc α) := by
    by_contra hne
    have hlt :
        coreWeightRatio K hk c hc *
          PureComplex.cochain1DistToCocycle (repComplexCore K hk c hc)
            (restrictToCore K hk c hc α) <
        coreWeightRatio K hk c hc *
          PureComplex.cochain1Dist (repComplexCore K hk c hc)
            (restrictToCore K hk c hc α) (restrictToCore K hk c hc z) :=
      lt_of_le_of_ne (hge ⟨c, hc⟩) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun c' _ => hge c') ⟨⟨c, hc⟩, mem_attach _ _, hlt⟩
    linarith
  have hc_pos : 0 < coreWeightRatio K hk c hc := by
    unfold coreWeightRatio
    exact div_pos (Nat.cast_pos.mpr (repComplexCore K hk c hc).topFaces_card_pos)
      (Nat.cast_pos.mpr (repComplex K k hk.le).topFaces_card_pos)
  exact mul_left_cancel₀ hc_pos.ne' hterm

/-- Lemma `the-representation-around-every-core-is-an-expander` (Section 3.2, `main.tex:1185-1192`):
if `K` is a `γ`-coboundary expander and `k + 2 ≤ d`, then for every core `c ∈ K.facesOfCard k`,
`R̂ᵏ_c(K)` `γ`-expands in dimensions `0` and `1`. -/
theorem repComplexCore_expands [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k + 2 ≤ d)
    {γ : ℝ} (hK : PureComplex.IsCoboundaryExpander K G γ) (c : Finset V)
    (hc : c ∈ K.facesOfCard k) :
    PureComplex.ExpandsDim0 (repComplexCore K (by omega) c hc) G γ ∧
      PureComplex.ExpandsDim1 (repComplexCore K (by omega) c hc) G γ := by
  have hccard : c.card = k := K.card_of_mem_facesOfCard hc
  have hlink := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).2 c
    (mem_facesOfCard_eq_empty_or_mem K hc) (by omega)
  let e := simplicialIsoLinkRepComplexCore K (by omega : k < d) c hc
  have h0 : PureComplex.ExpandsDim0
      (K.link c (mem_facesOfCard_eq_empty_or_mem K hc) (by omega)) G γ := hlink.1
  have h1 : PureComplex.ExpandsDim1
      (K.link c (mem_facesOfCard_eq_empty_or_mem K hc) (by omega)) G γ := hlink.2
  subst hccard
  exact ⟨PureComplex.expandsDim0_of_simplicialIso e h0,
    PureComplex.expandsDim1_of_simplicialIso e h1⟩

/-- Lemma `representation-complex-expands-in-first-dimension` (Section 3.2, `main.tex:1215-1233`):
if `K` is a `γ`-coboundary expander with finite group `G` and `k + 2 ≤ d`, then for every
`1`-cochain `α ∈ C¹(R̂ᵏ(K); G)`,
`γ * dist(α, Z¹(R̂ᵏ(K); G)) ≤ ‖d₁ α‖_{R̂ᵏ(K)}` (cocycle expansion, matching `main.tex:1219` up to
its stray subscript typo `\repcplx{\stdcomplex}_\stdface`). -/
theorem repComplex_expands_dim1 [DecidableEq V] [Finite G] (K : PureComplex V d) {k : ℕ}
    (hk : k + 2 ≤ d) {γ : ℝ} (hK : PureComplex.IsCoboundaryExpander K G γ)
    (α : TauCeti.Cochain (repComplex K k (by omega)).toTwoComplex G) :
    γ * PureComplex.cochain1DistToCocycle (repComplex K k (by omega)) α ≤
      PureComplex.cochain2NormD1 (repComplex K k (by omega)) α := by
  have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
  rw [cochain1DistToCocycle_repComplex_eq_sum K (by omega) α,
    cochain2NormD1_repComplex_eq_sum K (by omega) α, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hexp := (repComplexCore_expands K hk hK c.1 c.2).2
  have hstep := (PureComplex.expandsDim1_iff _ G γ).mp hexp (restrictToCore K (by omega) c.1 c.2 α)
  have hle : PureComplex.cochain1DistToCocycle (repComplexCore K (by omega) c.1 c.2)
        (restrictToCore K (by omega) c.1 c.2 α) ≤
      PureComplex.cochain1DistToCoboundary (repComplexCore K (by omega) c.1 c.2)
        (restrictToCore K (by omega) c.1 c.2 α) :=
    PureComplex.cochain1DistToCocycle_le_distToCoboundary _ _
  have hmul : γ * PureComplex.cochain1DistToCocycle (repComplexCore K (by omega) c.1 c.2)
        (restrictToCore K (by omega) c.1 c.2 α) ≤
      PureComplex.cochain2NormD1 (repComplexCore K (by omega) c.1 c.2)
        (restrictToCore K (by omega) c.1 c.2 α) :=
    (mul_le_mul_of_nonneg_left hle hγ.le).trans hstep
  calc γ * (coreWeightRatio K (by omega) c.1 c.2 *
          PureComplex.cochain1DistToCocycle (repComplexCore K (by omega) c.1 c.2)
            (restrictToCore K (by omega) c.1 c.2 α))
      = coreWeightRatio K (by omega) c.1 c.2 *
          (γ * PureComplex.cochain1DistToCocycle (repComplexCore K (by omega) c.1 c.2)
            (restrictToCore K (by omega) c.1 c.2 α)) := by ring
    _ ≤ coreWeightRatio K (by omega) c.1 c.2 *
          PureComplex.cochain2NormD1 (repComplexCore K (by omega) c.1 c.2)
            (restrictToCore K (by omega) c.1 c.2 α) :=
        mul_le_mul_of_nonneg_left hmul (coreWeightRatio_nonneg K (by omega) c.1 c.2)

end CochainDecomposition

/-- Witness confirming `main.tex:383, 1234` that the representation complex `R̂¹(Δ₃)` has
nontrivial `1`-cohomology and is NOT a `1`-coboundary expander (even though `Δ₃` itself is a
`1`-coboundary expander): there exists a `1`-cocycle `α ∈ Z¹(R̂¹(Δ₃); S₂)` (`‖d₁ α‖ = 0`) that is
not a `1`-coboundary (`0 < dist(α, B¹)`), supported on the empty triangle
`{{0, 1}, {0, 2}, {1, 2}}`. -/
theorem repComplex_not_coboundaryExpander (K : PureComplex (Fin 4) 3)
    (hK_complete : ∀ σ : Finset (Fin 4), σ ∈ K.toComplex ↔ σ.Nonempty) :
    let R := repComplex K 1 (by omega)
    (∃ α : TauCeti.Cochain R.toTwoComplex (Equiv.Perm (Fin 2)),
      PureComplex.IsOneCocycle R α ∧
      ¬ PureComplex.IsOneCoboundary R α ∧
      PureComplex.cochain2NormD1 R α = 0 ∧
      0 < PureComplex.cochain1DistToCoboundary R α) ∧
    (∀ γ : ℝ, 0 < γ → ¬ PureComplex.ExpandsDim1 R (Equiv.Perm (Fin 2)) γ) := by
  classical
  let R := repComplex K 1 (by omega)
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let h : Finset (Fin 4) → Finset (Fin 4) → Equiv.Perm (Fin 2) :=
    fun c u => if c = ({0} : Finset (Fin 4)) ∧ u = ({0, 1} : Finset (Fin 4)) then s else 1
  let α : TauCeti.Cochain R.toTwoComplex (Equiv.Perm (Fin 2)) :=
    TauCeti.Cochain.ofFn R.toTwoComplex
      (fun u v => h (u ∩ v) u * (h (u ∩ v) v)⁻¹)
      (fun u v _ => by rw [inter_comm v u]; group)
  have hcoc : PureComplex.IsOneCocycle R α := by
    refine (isOneCocycle_repComplex_iff K (by omega : 1 < 3) α).mpr fun c hc => ?_
    have hrest : restrictToCore K (by omega : 1 < 3) c hc α =
        PureComplex.d0 (repComplexCore K (by omega : 1 < 3) c hc) (h c) := by
      ext u v huv
      obtain ⟨huvR, hinter⟩ := adj_repComplex_of_adj_repComplexCore K (by omega) hc huv
      rw [restrictToCore_apply_of_adj K (by omega) c hc α huv,
        TauCeti.Cochain.ofFn_apply_of_adj _ huvR,
        PureComplex.d0_apply_of_adj _ _ huv, hinter]
    rw [hrest]
    exact PureComplex.isOneCocycle_of_isOneCoboundary _
      ((PureComplex.isOneCoboundary_iff_exists_d0 _ _).mpr ⟨h c, rfl⟩)
  have hnotcob : ¬ PureComplex.IsOneCoboundary R α := by
    intro hcob
    obtain ⟨g, hg⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 R α).mp hcob
    let u : Finset (Fin 4) := {0, 1}
    let v : Finset (Fin 4) := {0, 2}
    let w : Finset (Fin 4) := {1, 2}
    have hdim1 : ∀ {a b : Finset (Fin 4)}, a ∈ K.facesOfDim 1 → b ∈ K.facesOfDim 1 →
        a ≠ b → (a ∪ b).card = 3 → (a ∩ b).card = 1 → R.toTwoComplex.Adj a b := by
      intro a b ha hb hab hun hcard
      refine (repComplex_adj_iff K (by omega)).mpr ⟨hab, ha, hb, ?_, hcard⟩
      exact (K.mem_facesOfDim 2).mpr ⟨(hK_complete _).mpr (by
        obtain ⟨x, hx⟩ := (hK_complete a).mp ((K.mem_facesOfDim 1).mp ha).1
        exact ⟨x, mem_union_left b hx⟩), hun⟩
    have hu : u ∈ K.facesOfDim 1 :=
      (K.mem_facesOfDim 1).mpr ⟨(hK_complete u).mpr (by decide), by decide⟩
    have hv : v ∈ K.facesOfDim 1 :=
      (K.mem_facesOfDim 1).mpr ⟨(hK_complete v).mpr (by decide), by decide⟩
    have hw : w ∈ K.facesOfDim 1 :=
      (K.mem_facesOfDim 1).mpr ⟨(hK_complete w).mpr (by decide), by decide⟩
    have huv : R.toTwoComplex.Adj u v := hdim1 hu hv (by decide) (by decide) (by decide)
    have hvw : R.toTwoComplex.Adj v w := hdim1 hv hw (by decide) (by decide) (by decide)
    have hwu : R.toTwoComplex.Adj w u := hdim1 hw hu (by decide) (by decide) (by decide)
    have hα : α.holonomy u v w = s := by
      rw [TauCeti.Cochain.holonomy_def,
        TauCeti.Cochain.ofFn_apply_of_adj _ huv,
        TauCeti.Cochain.ofFn_apply_of_adj _ hvw,
        TauCeti.Cochain.ofFn_apply_of_adj _ hwu]
      have h1 : u ∩ v = {0} := by decide
      have h2 : v ∩ w = {2} := by decide
      have h3 : w ∩ u = {1} := by decide
      have hv01 : v ≠ ({0, 1} : Finset (Fin 4)) := by decide
      have h20 : ({2} : Finset (Fin 4)) ≠ {0} := by decide
      have h10 : ({1} : Finset (Fin 4)) ≠ {0} := by decide
      simp only [h, h1, h2, h3, hv01, h20, h10, and_self, and_false, false_and, ↓reduceIte,
        inv_one, mul_one]
      rfl
    have hd0 : (PureComplex.d0 R g).holonomy u v w = 1 := by
      rw [TauCeti.Cochain.holonomy_def,
        PureComplex.d0_apply_of_adj R g huv,
        PureComplex.d0_apply_of_adj R g hvw,
        PureComplex.d0_apply_of_adj R g hwu]
      group
    have hs1 : s = 1 := by
      have heq := congrArg (fun c => c.holonomy u v w) hg
      exact hα.symm.trans (heq.trans hd0)
    have hs0 : s 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrArg (fun π => π 0) hs1
    simp [s] at hs0
  have hnorm0 : PureComplex.cochain2NormD1 R α = 0 :=
    (PureComplex.cochain2NormD1_eq_zero_iff R).mpr hcoc
  have hdist_pos : 0 < PureComplex.cochain1DistToCoboundary R α := by
    have hne : PureComplex.cochain1DistToCoboundary R α ≠ 0 := by
      intro h0
      exact hnotcob ((PureComplex.cochain1DistToCoboundary_eq_zero_iff R).mp h0)
    exact lt_of_le_of_ne (PureComplex.cochain1DistToCoboundary_nonneg R α) (Ne.symm hne)
  refine ⟨⟨α, hcoc, hnotcob, hnorm0, hdist_pos⟩, fun γ hγ hexp => ?_⟩
  have hle := (PureComplex.expandsDim1_iff R (Equiv.Perm (Fin 2)) γ).mp hexp α
  rw [hnorm0] at hle
  linarith [mul_pos hγ hdist_pos]

end Papers.arxiv_2210_15714
