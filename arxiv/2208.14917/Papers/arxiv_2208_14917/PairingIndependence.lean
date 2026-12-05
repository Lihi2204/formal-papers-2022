module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_14917.BlockCoord
public import Papers.arxiv_2208_14917.ConfigSpace
public import Papers.arxiv_2208_14917.UniformForms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Metric Comparisons and Connected-Complement Independence of Local Pairings

Formalizes the metric comparisons between graph balls/diameters and block balls/diameters,
finite connected-enclosure lemmas, connected-complement independence of `localPairing`, and
block-ball cardinality/separation tools for
`\label{def: pairing}` (`arXiv:2208.14917v1`, §3.1).
-/

@[expose] public section
universe u v w uS
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative

/-! ### Metric, set-distance, and connected-enclosure helpers -/

section Helpers

/-- Every graph ball `X.ball x R` is contained in the block ball `C.blockBall x R`. -/
theorem ball_subset_blockBall {G : Type w} [CommGroup G] [Group.FG G]
    {L : CrystalLattice.{u, v, w} G} {d : ℕ} (C : BlockCoordinate L d)
    (x : L.toSymMultigraph.V) (R : ℕ) :
    L.toSymMultigraph.ball x R ⊆ C.blockBall x R := fun y hy ↦ by
  rw [C.blockBall_eq_preimage_ball]
  change C.blockMultigraph.edist (C.coord x) (C.coord y) ≤ R
  rw [← BlockCoordinate.blockEdist_def]
  exact (C.blockEdist_le_edist x y).trans (mem_ball.mp hy)

/-- Every thickened graph neighborhood `X.setBall Λ R` is contained in `C.blockSetBall Λ R`. -/
theorem setBall_subset_blockSetBall {G : Type w} [CommGroup G] [Group.FG G]
    {L : CrystalLattice.{u, v, w} G} {d : ℕ} (C : BlockCoordinate L d)
    (Λ : Set L.toSymMultigraph.V) (R : ℕ) :
    L.toSymMultigraph.setBall Λ R ⊆ C.blockSetBall Λ R := fun _ hy ↦ by
  obtain ⟨x, hx, hxy⟩ := mem_setBall.mp hy
  exact C.mem_blockSetBall.mpr ⟨x, hx,
    Nat.cast_le (α := ℕ∞).mp <| C.coe_blockDist_eq_blockEdist x _ ▸
      (C.blockEdist_le_edist x _).trans hxy⟩

/-- If `Λ₂ ⊆ Set.univ \ X.setBall Λ₁ R`, then `R < X.setEdist Λ₁ Λ₂`. -/
theorem lt_setEdist_of_subset_compl_setBall {X : SymMultigraph.{u, v}} {Λ₁ Λ₂ : Set X.V} {R : ℕ}
    (h : Λ₂ ⊆ Set.univ \ X.setBall Λ₁ R) : (R : ℕ∞) < X.setEdist Λ₁ Λ₂ := by
  rw [setEdist_def]
  refine lt_of_le_of_ne (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_) ?_
  · have hno : ¬ X.edist x y ≤ R := fun hle ↦ (h hy).2 (mem_setBall.mpr ⟨x, hx, hle⟩)
    exact (not_le.mp hno).le
  · intro heq
    have hinf : ⨅ x ∈ Λ₁, ⨅ y ∈ Λ₂, X.edist x y < ((R + 1 : ℕ) : ℕ∞) := by
      rw [← heq]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self R)
    rw [iInf_lt_iff] at hinf; obtain ⟨x, hinf⟩ := hinf
    rw [iInf_lt_iff] at hinf; obtain ⟨hx, hinf⟩ := hinf
    rw [iInf_lt_iff] at hinf; obtain ⟨y, hinf⟩ := hinf
    rw [iInf_lt_iff] at hinf; obtain ⟨hy, hlt⟩ := hinf
    have hle : X.edist x y ≤ R := by
      cases hed : X.edist x y with
      | top => rw [hed] at hlt; simp at hlt
      | coe n =>
          have hn : n ≤ R := Nat.lt_succ_iff.mp (by exact_mod_cast (hed ▸ hlt))
          exact WithTop.coe_le_coe.mpr hn
    exact (h hy).2 (mem_setBall.mpr ⟨x, hx, hle⟩)

/-- If `Λ₂ ⊆ Set.univ \ C.blockSetBall Λ₁ R`, then `R < C.blockSetEdist Λ₁ Λ₂` and
`R < L.toSymMultigraph.setEdist Λ₁ Λ₂`. -/
theorem lt_blockSetEdist_of_subset_compl_blockSetBall {G : Type w} [CommGroup G] [Group.FG G]
    {L : CrystalLattice.{u, v, w} G} {d : ℕ} (C : BlockCoordinate L d)
    {Λ₁ Λ₂ : Set L.toSymMultigraph.V} {R : ℕ}
    (h : Λ₂ ⊆ Set.univ \ C.blockSetBall Λ₁ R) :
    (R : ℕ∞) < C.blockSetEdist Λ₁ Λ₂ ∧ (R : ℕ∞) < L.toSymMultigraph.setEdist Λ₁ Λ₂ := by
  have h1 : (R : ℕ∞) < C.blockSetEdist Λ₁ Λ₂ := by
    rw [BlockCoordinate.blockSetEdist_def]
    refine lt_of_le_of_ne (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_) ?_
    · have hno : ¬ C.blockDist x y ≤ R := fun hle ↦ (h hy).2 (C.mem_blockSetBall.mpr ⟨x, hx, hle⟩)
      rw [← C.coe_blockDist_eq_blockEdist]; exact_mod_cast (not_le.mp hno).le
    · intro heq
      have hinf : ⨅ x ∈ Λ₁, ⨅ y ∈ Λ₂, C.blockEdist x y < ((R + 1 : ℕ) : ℕ∞) := by
        rw [← heq]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self R)
      rw [iInf_lt_iff] at hinf; obtain ⟨x, hinf⟩ := hinf
      rw [iInf_lt_iff] at hinf; obtain ⟨hx, hinf⟩ := hinf
      rw [iInf_lt_iff] at hinf; obtain ⟨y, hinf⟩ := hinf
      rw [iInf_lt_iff] at hinf; obtain ⟨hy, hlt⟩ := hinf
      rw [← C.coe_blockDist_eq_blockEdist] at hlt
      have hltN : C.blockDist x y ≤ R := Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      exact (h hy).2 (C.mem_blockSetBall.mpr ⟨x, hx, hltN⟩)
  have h2 : Λ₂ ⊆ Set.univ \ L.toSymMultigraph.setBall Λ₁ R := fun y hy ↦
    ⟨trivial, fun hm ↦ (h hy).2 (setBall_subset_blockSetBall C Λ₁ R hm)⟩
  exact ⟨h1, lt_setEdist_of_subset_compl_setBall h2⟩

private theorem exists_prefix_path_to_endpoint {X : SymMultigraph.{u, v}} {e : X.E} {z : X.V}
    (hzt : z = X.o e ∨ z = X.t e) (E₀ : Set X.E) :
    ∀ {a b : X.V} (p : X.Path a b), e ∈ p.edges → (∀ e' ∈ p.edges, e' ∈ E₀) →
      ∃ q : X.Path a z, ∀ e' ∈ q.edges, e' ∈ E₀
  | _, _, .nil, hep, _ => by cases hep
  | a, _, .cons e₀ ho ht p', hep, hsub => by
      rw [Path.edges_cons, List.mem_cons] at hep
      rcases hep with heq | hep'
      · have he_o : X.o e = a := heq ▸ ho
        have he_t : X.t e = X.t e₀ := congrArg X.t heq
        rcases hzt with hz | hz
        · have haz : a = z := he_o.symm.trans hz.symm
          cases haz
          exact ⟨.nil, fun _ h ↦ nomatch h⟩
        · exact ⟨.cons e₀ ho (he_t.symm.trans hz.symm) .nil, fun e' he' ↦ by
            rw [Path.edges_cons] at he'
            have hnil : (Path.nil : X.Path z z).edges = [] := rfl
            rw [hnil, List.mem_singleton] at he'
            exact he' ▸ hsub e₀ (by simp)⟩
      · obtain ⟨q', hq'⟩ := exists_prefix_path_to_endpoint hzt E₀ p' hep' fun e' he' ↦
          hsub e' (by simp [he'])
        refine ⟨.cons e₀ ho ht q', fun e' he' ↦ ?_⟩
        rw [Path.edges_cons, List.mem_cons] at he'
        rcases he' with rfl | he''
        · exact hsub e' (by simp)
        · exact hq' e' he''

/-- Finite connected enclosure of `Λ₂ ∪ Λ₂'` inside a connected subset `Y`. -/
theorem exists_finite_connected_supset_pair {X : SymMultigraph.{u, v}} {Y Λ₂ Λ₂' : Set X.V}
    (hY : X.IsConnectedSubset Y) (hΛ₂ : Λ₂.Finite) (hΛ₂' : Λ₂'.Finite)
    (hsub₂ : Λ₂ ⊆ Y) (hsub₂' : Λ₂' ⊆ Y) (hne : (Λ₂ ∪ Λ₂').Nonempty) :
    ∃ K : Set X.V, K.Finite ∧ X.IsConnectedSubset K ∧ Λ₂ ∪ Λ₂' ⊆ K ∧ K ⊆ Y := by
  classical
  let s := (hΛ₂.union hΛ₂').toFinset
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀Y : x₀ ∈ Y := (Set.union_subset hsub₂ hsub₂') hx₀
  let pfun : ∀ y ∈ s, X.Path x₀ y := fun y hy ↦
    (hY x₀ hx₀Y y ((Set.union_subset hsub₂ hsub₂') ((hΛ₂.union hΛ₂').mem_toFinset.mp hy))).choose
  have hpfun : ∀ (y : X.V) (hy : y ∈ s), ∀ e ∈ (pfun y hy).edges, X.o e ∈ Y ∧ X.t e ∈ Y :=
    fun y hy ↦ (hY x₀ hx₀Y y ((Set.union_subset hsub₂ hsub₂')
      ((hΛ₂.union hΛ₂').mem_toFinset.mp hy))).choose_spec
  let K : Set X.V := {z | z ∈ Λ₂ ∪ Λ₂' ∨ ∃ (y : X.V) (hy : y ∈ s) (e : X.E),
    e ∈ (pfun y hy).edges ∧ (z = X.o e ∨ z = X.t e)}
  refine ⟨K, ?_, ?_, fun z hz ↦ Or.inl hz, ?_⟩
  · have hEfin : ∀ (y : X.V) (hy : y ∈ s),
        {z : X.V | ∃ e ∈ (pfun y hy).edges, z = X.o e ∨ z = X.t e}.Finite := fun y hy ↦ by
      let L := (pfun y hy).edges.flatMap (fun e ↦ [X.o e, X.t e])
      refine L.finite_toSet.subset fun z ⟨e, he, hzt⟩ ↦ ?_
      change z ∈ L
      rw [List.mem_flatMap]
      exact ⟨e, he, hzt.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
    have hU : (⋃ y : s, {z : X.V | ∃ e ∈ (pfun y.1 y.2).edges, z = X.o e ∨ z = X.t e}).Finite :=
      Set.finite_iUnion fun ⟨y, hy⟩ ↦ hEfin y hy
    refine ((hΛ₂.union hΛ₂').union hU).subset fun z hz ↦ ?_
    rcases hz with hz | ⟨y, hy, e, he, hzt⟩
    · exact Or.inl hz
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, e, he, hzt⟩)
  · have hto : ∀ z ∈ K, ∃ q : X.Path x₀ z, ∀ e ∈ q.edges, X.o e ∈ K ∧ X.t e ∈ K := by
      intro z hz
      rcases hz with hzU | ⟨y, hy, e, he, hzt⟩
      · refine ⟨pfun z ((hΛ₂.union hΛ₂').mem_toFinset.mpr hzU), fun e he ↦ ?_⟩
        refine ⟨Or.inr ⟨z, (hΛ₂.union hΛ₂').mem_toFinset.mpr hzU, e, he, Or.inl rfl⟩, ?_⟩
        exact Or.inr ⟨z, (hΛ₂.union hΛ₂').mem_toFinset.mpr hzU, e, he, Or.inr rfl⟩
      · obtain ⟨q, hq⟩ :=
          exists_prefix_path_to_endpoint hzt {e' | e' ∈ (pfun y hy).edges} (pfun y hy) he
            fun _ h ↦ h
        exact ⟨q, fun e' he' ↦
          ⟨Or.inr ⟨y, hy, e', hq e' he', Or.inl rfl⟩, Or.inr ⟨y, hy, e', hq e' he', Or.inr rfl⟩⟩⟩
    intro a ha b hb
    obtain ⟨pa, hpa⟩ := hto a ha
    obtain ⟨pb, hpb⟩ := hto b hb
    refine ⟨pa.reverse.append pb, fun e he ↦ ?_⟩
    rw [Path.edges_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨ho, ht⟩ := hpa (X.inv e) ((Path.mem_edges_reverse pa).mp he)
      exact ⟨by simpa using ht, by simpa using ho⟩
    · exact hpb e he
  · rintro z (hz | ⟨y, hy, e, he, hzt⟩)
    · exact (Set.union_subset hsub₂ hsub₂') hz
    · obtain ⟨ho, ht⟩ := hpfun y hy e he
      exact hzt.elim (fun h ↦ h ▸ ho) (fun h ↦ h ▸ ht)

/-- Upper bound `X.diam Λ ≤ (X.diam C.fundDom + 1) * C.blockDiam Λ + X.diam C.fundDom`. -/
theorem diam_le_of_blockDiam {G : Type w} [CommGroup G] [Group.FG G]
    {L : CrystalLattice.{u, v, w} G} {d : ℕ} (C : BlockCoordinate L d)
    {Λ : Set L.toSymMultigraph.V} :
    L.toSymMultigraph.diam Λ ≤
      (L.toSymMultigraph.diam C.fundDom + 1) * C.blockDiam Λ +
        L.toSymMultigraph.diam C.fundDom := by
  rw [SymMultigraph.diam_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  calc L.toSymMultigraph.edist x y
      ≤ (L.toSymMultigraph.diam C.fundDom + 1) * C.blockEdist x y +
          L.toSymMultigraph.diam C.fundDom :=
        C.edist_le_of_blockEdist x y
    _ ≤ (L.toSymMultigraph.diam C.fundDom + 1) * C.blockDiam Λ +
          L.toSymMultigraph.diam C.fundDom := by
        gcongr
        rw [BlockCoordinate.blockDiam_def]
        exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

end Helpers

/-! ### Lemma 3.4 -/

section Independence
variable {S : Type uS} {I : Interaction S} {base : S} {X : SymMultigraph.{u, v}}

/-- Glue two pointed configurations along `A : Set V` (`η₁` on `A`, `η₂` outside `A`). -/
noncomputable def gluePair {V : Type v} (A : Set V) (η₁ η₂ : PointedConfig S base V) :
    PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if x ∈ A then η₁ x else η₂ x, by
    classical exact (η₁.finite_support.union η₂.finite_support).subset fun x hx ↦
      if h : x ∈ A then Or.inl (by simpa [h] using hx) else Or.inr (by simpa [h] using hx)⟩

/-- Pointwise evaluation of `gluePair`. -/
@[simp] theorem gluePair_apply {V : Type v} (A : Set V) (η₁ η₂ : PointedConfig S base V)
    (x : V) : by classical exact gluePair A η₁ η₂ x = if x ∈ A then η₁ x else η₂ x := rfl

/-- Restriction onto a superset preserves `conservedEvalOn I A`. -/
theorem conservedEvalOn_restrict_eq_of_subset {V : Type v} {A B : Set V} (hAB : A ⊆ B)
    (τ : PointedConfig S base V) : conservedEvalOn I A (τ.restrict B) = conservedEvalOn I A τ := by
  classical
  refine LinearMap.ext fun ξ ↦ ?_
  rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum, conservedSumOn_eq_sum,
    PointedConfig.support_restrict, Finset.filter_filter,
    show {x ∈ τ.support | x ∈ B ∧ x ∈ A} = {x ∈ τ.support | x ∈ A} by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hAB h₂, h₂⟩⟩]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [PointedConfig.restrict_apply_of_mem _ (hAB (Finset.mem_filter.mp hx).2)]

/-- Connected-complement independence: if `∂_X f ∈ C¹_R(S^X)`, `Λ₁, Λ₂, Λ₂'` are finite connected
subsets, and `Λ₂, Λ₂'` lie in the same connected subset `Y ⊆ X \ X.setBall Λ₁ R` (hence in the
same connected component of `X \ X.setBall Λ₁ R`), then
`localPairing I base f Λ₁ Λ₂ α β = localPairing I base f Λ₁ Λ₂' α β` for all
`α ∈ ℳ_{|Λ₁|}` and `β ∈ ℳ_{min |Λ₂| |Λ₂'|}`. -/
theorem localPairing_eq_of_subset_connected_compl
    (hlf : X.IsLocallyFinite) (hIQ : I.IsIrreduciblyQuantified base)
    {R : ℕ} {f : PointedConfig S base X.V → ℝ}
    (hf : IsRUniformForm R (formDiff I base X f)) {Λ₁ Λ₂ Λ₂' Y : Set X.V}
    (hΛ₁conn : X.IsConnectedSubset Λ₁) (hΛ₂conn : X.IsConnectedSubset Λ₂)
    (hΛ₂'conn : X.IsConnectedSubset Λ₂')
    (hΛ₁fin : Λ₁.Finite) (hΛ₂fin : Λ₂.Finite) (hΛ₂'fin : Λ₂'.Finite)
    (hYconn : X.IsConnectedSubset Y) (hYdisj : Y ⊆ Set.univ \ X.setBall Λ₁ R)
    (hΛ₂Y : Λ₂ ⊆ Y) (hΛ₂'Y : Λ₂' ⊆ Y)
    {α β : Module.Dual ℝ (ConservedSubspace I base)}
    (hα : α ∈ conservedImageCard I base Λ₁.ncard)
    (hβ : β ∈ conservedImageCard I base (min Λ₂.ncard Λ₂'.ncard)) :
    localPairing I base f Λ₁ Λ₂ α β = localPairing I base f Λ₁ Λ₂' α β := by
  classical
  have hβ₂ : β ∈ conservedImageCard I base Λ₂.ncard :=
    conservedImageCard_mono I base (min_le_left _ _) hβ
  have hβ₂' : β ∈ conservedImageCard I base Λ₂'.ncard :=
    conservedImageCard_mono I base (min_le_right _ _) hβ
  have hdist₁₂ : (R : ℕ∞) < X.setEdist Λ₁ Λ₂ :=
    lt_setEdist_of_subset_compl_setBall (fun y hy ↦ hYdisj (hΛ₂Y hy))
  have hdist₁₂' : (R : ℕ∞) < X.setEdist Λ₁ Λ₂' :=
    lt_setEdist_of_subset_compl_setBall (fun y hy ↦ hYdisj (hΛ₂'Y hy))
  have hdisj₁Y : Disjoint Λ₁ Y := Set.disjoint_left.mpr fun x hx₁ hxY ↦
    (hYdisj hxY).2 (mem_setBall.mpr ⟨x, hx₁, by simp⟩)
  have hdisj₁₂ : Disjoint Λ₁ Λ₂ := hdisj₁Y.mono_right hΛ₂Y
  have hdisj₁₂' : Disjoint Λ₁ Λ₂' := hdisj₁Y.mono_right hΛ₂'Y
  obtain ⟨η₁, rfl⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard Λ₁ hΛ₁fin hα
  obtain ⟨η₂, rfl⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard Λ₂ hΛ₂fin hβ₂
  have hβ₂'' : conservedEvalOn I Λ₂ η₂ ∈ conservedImageCard I base Λ₂'.ncard := hβ₂'
  obtain ⟨η₂', hη₂'eq⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard Λ₂' hΛ₂'fin hβ₂''
  let η : PointedConfig S base X.V := (gluePair Λ₁ η₁ η₂).restrict (Λ₁ ∪ Λ₂)
  let η' : PointedConfig S base X.V := (gluePair Λ₁ η₁ η₂').restrict (Λ₁ ∪ Λ₂')
  have hres1 : η.restrict Λ₁ = η₁.restrict Λ₁ := by
    ext x; by_cases hx : x ∈ Λ₁ <;> simp [η, hx]
  have hres1' : η'.restrict Λ₁ = η₁.restrict Λ₁ := by
    ext x; by_cases hx : x ∈ Λ₁ <;> simp [η', hx]
  have hres2 : η.restrict Λ₂ = η₂.restrict Λ₂ := by
    ext x; by_cases hx : x ∈ Λ₂
    · have hx1 : x ∉ Λ₁ := Set.disjoint_right.mp hdisj₁₂ hx
      simp [η, hx, hx1]
    · simp [η, hx]
  have hres2' : η'.restrict Λ₂' = η₂'.restrict Λ₂' := by
    ext x; by_cases hx : x ∈ Λ₂'
    · have hx1 : x ∉ Λ₁ := Set.disjoint_right.mp hdisj₁₂' hx
      simp [η', hx, hx1]
    · simp [η', hx]
  have he1 : conservedEvalOn I Λ₁ η = conservedEvalOn I Λ₁ η₁ := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hres1,
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₁]
  have he1' : conservedEvalOn I Λ₁ η' = conservedEvalOn I Λ₁ η₁ := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η', hres1',
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₁]
  have he2 : conservedEvalOn I Λ₂ η = conservedEvalOn I Λ₂ η₂ := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hres2,
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₂]
  have he2' : conservedEvalOn I Λ₂' η' = conservedEvalOn I Λ₂ η₂ := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η', hres2',
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₂', hη₂'eq]
  rw [← he1, ← he2, ← localPairing_conservedEvalOn hlf hIQ hf hΛ₁conn hΛ₂conn hdist₁₂ η]
  rw [he1, he2, ← he1', ← he2',
    ← localPairing_conservedEvalOn hlf hIQ hf hΛ₁conn hΛ₂'conn hdist₁₂' η']
  by_cases hU : (Λ₂ ∪ Λ₂').Nonempty
  · obtain ⟨K, hKfin, hKconn, hsubK, hKY⟩ :=
      exists_finite_connected_supset_pair hYconn hΛ₂fin hΛ₂'fin hΛ₂Y hΛ₂'Y hU
    have hdisj₁K : Disjoint Λ₁ K := hdisj₁Y.mono_right hKY
    have hballdisj : Disjoint (X.setBall K R) Λ₁ := Set.disjoint_left.mpr fun z hzK hz₁ ↦ by
      obtain ⟨y, hyK, hyz⟩ := mem_setBall.mp hzK
      rw [edist_comm] at hyz
      exact (hYdisj (hKY hyK)).2 (mem_setBall.mpr ⟨z, hz₁, hyz⟩)
    let W := X.setBall K R
    have hout : η.restrict (Set.univ \ K) = η'.restrict (Set.univ \ K) := by
      ext x; by_cases hxK : x ∈ K
      · simp [hxK]
      · simp only [PointedConfig.restrict_apply_of_mem _
          (show x ∈ Set.univ \ K from ⟨trivial, hxK⟩)]
        by_cases hx₁ : x ∈ Λ₁
        · have hx1 : η x = η₁ x := by
            have := congrArg (fun τ : PointedConfig S base X.V ↦ τ x) hres1
            simpa [hx₁] using this
          have hx1' : η' x = η₁ x := by
            have := congrArg (fun τ : PointedConfig S base X.V ↦ τ x) hres1'
            simpa [hx₁] using this
          exact hx1.trans hx1'.symm
        · have hx2 : x ∉ Λ₂ := fun hm ↦ hxK (hsubK (Or.inl hm))
          have hx2' : x ∉ Λ₂' := fun hm ↦ hxK (hsubK (Or.inr hm))
          simp [η, η', hx₁, hx2, hx2']
    have heK : conservedEvalOn I K η = conservedEvalOn I K η' := by
      have hK_eq_2 : ∀ x, x ∈ η.support → x ∈ K → x ∈ Λ₂ := fun x hxs hxK ↦ by
        have hxU : x ∈ Λ₁ ∪ Λ₂ := by
          by_contra hno
          exact PointedConfig.mem_support.mp hxs (by simp [η, hno])
        exact hxU.elim (fun hm ↦ absurd hm (Set.disjoint_right.mp hdisj₁K hxK)) id
      have hK_eq_2' : ∀ x, x ∈ η'.support → x ∈ K → x ∈ Λ₂' := fun x hxs hxK ↦ by
        have hxU : x ∈ Λ₁ ∪ Λ₂' := by
          by_contra hno
          exact PointedConfig.mem_support.mp hxs (by simp [η', hno])
        exact hxU.elim (fun hm ↦ absurd hm (Set.disjoint_right.mp hdisj₁K hxK)) id
      have heK1 : conservedEvalOn I K η = conservedEvalOn I Λ₂ η := LinearMap.ext fun ξ ↦ by
        rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
          conservedSumOn_eq_sum]
        refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hs, hxk⟩ ↦ ⟨hs, hK_eq_2 x hs hxk⟩, fun ⟨hs, hx2⟩ ↦ ⟨hs, hsubK (Or.inl hx2)⟩⟩
      have heK2 : conservedEvalOn I K η' = conservedEvalOn I Λ₂' η' := LinearMap.ext fun ξ ↦ by
        rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
          conservedSumOn_eq_sum]
        refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hs, hxk⟩ ↦ ⟨hs, hK_eq_2' x hs hxk⟩, fun ⟨hs, hx2⟩ ↦ ⟨hs, hsubK (Or.inr hx2)⟩⟩
      rw [heK1, heK2, he2, he2']
    have hdep := sub_trunc_eq_of_conservedEvalOn_eq hlf hIQ hf hKconn Set.Subset.rfl hout heK
    have hres_W1 : η.restrict W = η.restrict Λ₂ := by
      ext x; by_cases hx₂ : x ∈ Λ₂
      · have hxW : x ∈ W := mem_setBall.mpr ⟨x, hsubK (Or.inl hx₂), by simp⟩
        simp [hxW, hx₂]
      · simp only [PointedConfig.restrict_apply_of_notMem _ hx₂]
        by_cases hxW : x ∈ W
        · have hx₁ : x ∉ Λ₁ := Set.disjoint_left.mp hballdisj hxW
          simp [η, hx₁, hx₂]
        · simp [hxW]
    have hres_W2 : η'.restrict W = η'.restrict Λ₂' := by
      ext x; by_cases hx₂ : x ∈ Λ₂'
      · have hxW : x ∈ W := mem_setBall.mpr ⟨x, hsubK (Or.inr hx₂), by simp⟩
        simp [hxW, hx₂]
      · simp only [PointedConfig.restrict_apply_of_notMem _ hx₂]
        by_cases hxW : x ∈ W
        · have hx₁ : x ∉ Λ₁ := Set.disjoint_left.mp hballdisj hxW
          simp [η', hx₁, hx₂]
        · simp [hxW]
    have hη_sup : η = η.restrict (Λ₁ ∪ Λ₂) := by
      ext x; by_cases hx : x ∈ Λ₁ ∪ Λ₂ <;> simp [η, hx]
    have hη'_sup : η' = η'.restrict (Λ₁ ∪ Λ₂') := by
      ext x; by_cases hx : x ∈ Λ₁ ∪ Λ₂' <;> simp [η', hx]
    have hfη : f η = trunc base (Λ₁ ∪ Λ₂) f η := by rw [trunc_apply, ← hη_sup]
    have hfη' : f η' = trunc base (Λ₁ ∪ Λ₂') f η' := by rw [trunc_apply, ← hη'_sup]
    have htr1 : trunc base Λ₁ f η = trunc base Λ₁ f η' := by simp [trunc_apply, hres1, hres1']
    have hW1 : trunc base W f η = trunc base Λ₂ f η := by simp [trunc_apply, hres_W1]
    have hW2 : trunc base W f η' = trunc base Λ₂' f η' := by simp [trunc_apply, hres_W2]
    rw [← hfη, ← hfη', ← hW1, ← hW2, htr1]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.union_empty_iff] at hU
    obtain ⟨rfl, rfl⟩ := hU
    have hηeq : η = η' := by ext x; by_cases hx : x ∈ Λ₁ <;> simp [η, η', hx]
    rw [hηeq]

end Independence

/-! ### Block-ball cardinality, separation, and axis-shift vertices -/

section BlockBallTools
variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G] {L : CrystalLattice.{u, v, w} G}

/-- Given any coordinate vector `v : Fin d → ℤ`, choose a representative vertex `x` with
`C.coord x = v`. -/
noncomputable def vertOfCoord {d : ℕ} (C : BlockCoordinate L d) (v : Fin d → ℤ) :
    L.toSymMultigraph.V :=
  (C.coord_surjective v).choose

@[simp] theorem coord_vertOfCoord {d : ℕ} (C : BlockCoordinate L d) (v : Fin d → ℤ) :
    C.coord (vertOfCoord C v) = v := (C.coord_surjective v).choose_spec

/-- Canonical center shift along coordinate `0` (`C.coord` equals `m` on index `0` and `0`
elsewhere). -/
noncomputable def axisShiftVert (C : BlockCoordinate L L.dim) (m : ℤ) : L.toSymMultigraph.V :=
  vertOfCoord C (fun i ↦ if i = ⟨0, L.rank_pos⟩ then m else 0)

@[simp] theorem coord_axisShiftVert (C : BlockCoordinate L L.dim) (m : ℤ) (i : Fin L.dim) :
    C.coord (axisShiftVert C m) i = if i = ⟨0, L.rank_pos⟩ then m else 0 := by
  rw [axisShiftVert, coord_vertOfCoord]

/-- Distance bound between two block balls in an essentially Euclidean coordinate: if
`‖C.coord x - C.coord y‖₁ > R + r₁ + r₂`, then
`C.blockBall y r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r₁) R`. -/
theorem blockBall_subset_compl_blockSetBall_of_l1_gt {C : BlockCoordinate L L.dim}
    (hEE : C.IsEssentiallyEuclideanCoord) {x y : L.toSymMultigraph.V} {r₁ r₂ R : ℕ}
    (hgt : R + r₁ + r₂ < ∑ i : Fin L.dim, (C.coord x i - C.coord y i).natAbs) :
    C.blockBall y r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r₁) R := fun z hz ↦ by
  refine ⟨trivial, fun hm ↦ ?_⟩
  rw [C.blockSetBall_blockBall, C.mem_blockBall] at hm
  have hyz : C.blockDist y z ≤ r₂ := C.mem_blockBall.mp hz
  have hxy : C.blockDist x y ≤ (r₁ + R) + r₂ :=
    (C.blockDist_triangle x z y).trans (add_le_add hm (C.blockDist_comm y z ▸ hyz))
  have hed : (C.blockDist x y : ℕ∞) =
      ∑ i : Fin L.dim, (C.coord x i - C.coord y i).natAbs := by
    rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
      edist_euclideanMultigraph]
  have hnat : C.blockDist x y = ∑ i : Fin L.dim, (C.coord x i - C.coord y i).natAbs := by
    exact_mod_cast hed
  omega

/-- Coordinate-`0` separation implies `blockBall_subset_compl_blockSetBall` in any essentially
Euclidean coordinate. -/
theorem blockBall_subset_compl_blockSetBall_of_coord0 {C : BlockCoordinate L L.dim}
    (hEE : C.IsEssentiallyEuclideanCoord) {x y : L.toSymMultigraph.V} {r₁ r₂ R : ℕ}
    (hgt : (R + r₁ + r₂ : ℤ) < |C.coord x ⟨0, L.rank_pos⟩ - C.coord y ⟨0, L.rank_pos⟩|) :
    C.blockBall y r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r₁) R :=
  blockBall_subset_compl_blockSetBall_of_l1_gt hEE <| by
    have h0 : (C.coord x ⟨0, L.rank_pos⟩ - C.coord y ⟨0, L.rank_pos⟩).natAbs ≤
        ∑ i : Fin L.dim, (C.coord x i - C.coord y i).natAbs :=
      Finset.single_le_sum (f := fun i : Fin L.dim ↦ (C.coord x i - C.coord y i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, L.rank_pos⟩ : Fin L.dim))
    have hnatAbs : ((C.coord x ⟨0, L.rank_pos⟩ - C.coord y ⟨0, L.rank_pos⟩).natAbs : ℤ) =
        |C.coord x ⟨0, L.rank_pos⟩ - C.coord y ⟨0, L.rank_pos⟩| := Int.natCast_natAbs _
    omega

/-- Bound on the `0`-th coordinate inside a block ball of an essentially Euclidean coordinate. -/
theorem blockDist_coord0_bound {d : ℕ} (C : BlockCoordinate L d)
    (hEE : C.IsEssentiallyEuclideanCoord) (hd : 0 < d) {x y : L.toSymMultigraph.V} {r : ℕ}
    (hy : y ∈ C.blockBall x r) :
    (C.coord x ⟨0, hd⟩ - C.coord y ⟨0, hd⟩).natAbs ≤ r := by
  have hed : (C.blockDist x y : ℕ∞) = ∑ i : Fin d, (C.coord x i - C.coord y i).natAbs := by
    rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
      edist_euclideanMultigraph]
  have hnat : C.blockDist x y = ∑ i : Fin d, (C.coord x i - C.coord y i).natAbs := by
    exact_mod_cast hed
  exact (Finset.single_le_sum (f := fun i : Fin d ↦ (C.coord x i - C.coord y i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hd⟩)).trans
    (hnat ▸ C.mem_blockBall.mp hy)

private theorem add_one_le_ncard_ball_of_isLocale {X : SymMultigraph.{u, v}} (hloc : X.IsLocale)
    [Infinite X.V] (x₀ : X.V) : ∀ k : ℕ, k + 1 ≤ (X.ball x₀ k).ncard
  | 0 => by rw [ball_zero, Set.ncard_singleton]
  | k + 1 => by
      have ih := add_one_le_ncard_ball_of_isLocale hloc x₀ k
      have hkfin := X.ball_finite hloc.2 x₀ k
      have hkp1fin := X.ball_finite hloc.2 x₀ (k + 1)
      have hss : X.ball x₀ k ⊂ X.ball x₀ (k + 1) := by
        refine ⟨ball_subset_ball (Nat.le_succ k), fun heq ↦ ?_⟩
        obtain ⟨w, hw⟩ := ((Set.infinite_univ (α := X.V)).sdiff hkfin).nonempty
        have hwB : ¬ X.edist x₀ w ≤ k := hw.2
        have hstep : ∀ {a b : X.V} (p : X.Path a b), X.edist x₀ a ≤ k →
            ¬ X.edist x₀ b ≤ k →
            ∃ u : X.V, X.edist x₀ u ≤ k + 1 ∧ ¬ X.edist x₀ u ≤ k := by
          intro a b p
          let rec walk : ∀ {a b : X.V} (p : X.Path a b), X.edist x₀ a ≤ k →
              ¬ X.edist x₀ b ≤ k →
              ∃ u : X.V, X.edist x₀ u ≤ k + 1 ∧ ¬ X.edist x₀ u ≤ k
            | _, _, .nil, ha, hb => absurd ha hb
            | _, _, .cons e ho ht q, ha, hb => by
                by_cases htm : X.edist x₀ (X.t e) ≤ k
                · exact walk q (ht ▸ htm) hb
                · refine ⟨X.t e, ?_, htm⟩
                  calc X.edist x₀ (X.t e)
                      ≤ X.edist x₀ (X.o e) + X.edist (X.o e) (X.t e) := edist_triangle _ _ _
                    _ ≤ (k : ℕ∞) + 1 := add_le_add (ho ▸ ha) (X.edist_o_t_le_one e)
          exact walk p
        obtain ⟨p⟩ := hloc.1.2 x₀ w
        have h0 : X.edist x₀ x₀ ≤ k := by rw [edist_self]; exact bot_le
        obtain ⟨u, hu1, hu2⟩ := hstep p h0 hwB
        exact hu2 (heq hu1)
      have hlt := Set.ncard_lt_ncard hss hkp1fin
      omega

/-- Every block ball of radius `k` has cardinality at least `k + 1`. -/
theorem add_one_le_ncard_blockBall (C : BlockCoordinate L L.dim)
    (x : L.toSymMultigraph.V) (k : ℕ) : k + 1 ≤ (C.blockBall x k).ncard := by
  classical
  have _ : Infinite C.blockMultigraph.V := by
    have _ : Nonempty (Fin L.dim) := ⟨⟨0, L.rank_pos⟩⟩
    change Infinite (Fin L.dim → ℤ)
    infer_instance
  have hlb := add_one_le_ncard_ball_of_isLocale C.isLocale_blockMultigraph (C.coord x) k
  have hb : (C.blockMultigraph.ball (C.coord x) k).Finite :=
    C.blockMultigraph.ball_finite C.isLocale_blockMultigraph.2 (C.coord x) k
  have hfin : (C.blockBall x k).Finite := C.blockBall_finite x k
  have hsub : (C.blockMultigraph.ball (C.coord x) k).ncard ≤ (C.blockBall x k).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hb, Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_le_card_of_injOn (fun v ↦ vertOfCoord C v) (fun v hv ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, C.blockBall_eq_preimage_ball]
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv
      have hcv : C.coord (vertOfCoord C v) = v := coord_vertOfCoord C v
      change C.blockMultigraph.edist (C.coord x) (C.coord (vertOfCoord C v)) ≤ k
      rwa [hcv])
      (fun v₁ _ v₂ _ h ↦ by
        have h' := congrArg C.coord h
        have hc₁ : C.coord (vertOfCoord C v₁) = v₁ := coord_vertOfCoord C v₁
        have hc₂ : C.coord (vertOfCoord C v₂) = v₂ := coord_vertOfCoord C v₂
        change C.coord (vertOfCoord C v₁) = C.coord (vertOfCoord C v₂) at h'
        rwa [hc₁, hc₂] at h')
  exact hlb.trans hsub

/-- Realizing `α ∈ ℳ_k` on any block ball of radius `r ≥ k`. -/
theorem mem_conservedImageCard_blockBall (C : BlockCoordinate L L.dim)
    {α : Module.Dual ℝ (ConservedSubspace I base)} {k : ℕ} (hα : α ∈ conservedImageCard I base k)
    (x : L.toSymMultigraph.V) {r : ℕ} (hkr : k ≤ r) :
    α ∈ conservedImageCard I base (C.blockBall x r).ncard :=
  conservedImageCard_mono I base
    (hkr.trans (Nat.le_trans (Nat.le_succ r) (add_one_le_ncard_blockBall C x r))) hα

/-- Given finite `Λ`, there is `z` far to the right along axis `0` such that `C.blockBall z r`
avoids `C.blockSetBall Λ R`. -/
theorem exists_far_blockBall (C : BlockCoordinate L L.dim) (hEE : C.IsEssentiallyEuclideanCoord)
    (R r : ℕ) (Λ : Set L.toSymMultigraph.V) (hΛ : Λ.Finite) :
    ∃ z : L.toSymMultigraph.V,
      (∀ w ∈ Λ, C.coord w ⟨0, L.rank_pos⟩ + (R + r + 1 : ℤ) ≤ C.coord z ⟨0, L.rank_pos⟩) ∧
      C.blockBall z r ⊆ Set.univ \ C.blockSetBall Λ R := by
  classical
  let s := hΛ.toFinset
  let M' : ℤ := if hs : s.Nonempty then s.sup' hs (fun w ↦ C.coord w ⟨0, L.rank_pos⟩) else 0
  have hM' : ∀ w ∈ Λ, C.coord w ⟨0, L.rank_pos⟩ ≤ M' := fun w hw ↦ by
    have hws : w ∈ s := hΛ.mem_toFinset.mpr hw
    have hs : s.Nonempty := ⟨w, hws⟩
    dsimp only [M']; rw [dite_eq_left hs]
    exact Finset.le_sup' (fun u ↦ C.coord u ⟨0, L.rank_pos⟩) hws
  let z := axisShiftVert C (M' + (R : ℤ) + (r : ℤ) + 1)
  refine ⟨z, fun w hw ↦ ?_, fun y hy ↦ ⟨trivial, fun hm ↦ ?_⟩⟩
  · have := hM' w hw
    simp only [z, coord_axisShiftVert, ↓reduceIte]; omega
  · rw [C.mem_blockSetBall] at hm
    obtain ⟨w, hw, hwy⟩ := hm
    have hyz : C.blockDist y z ≤ r := C.blockDist_comm z y ▸ C.mem_blockBall.mp hy
    have hwz : C.blockDist w z ≤ R + r :=
      (C.blockDist_triangle w y z).trans (add_le_add hwy hyz)
    have hed : (C.blockDist w z : ℕ∞) =
        ∑ i : Fin L.dim, (C.coord w i - C.coord z i).natAbs := by
      rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
        edist_euclideanMultigraph]
    have hnat : C.blockDist w z = ∑ i : Fin L.dim, (C.coord w i - C.coord z i).natAbs := by
      exact_mod_cast hed
    have h0 : (C.coord w ⟨0, L.rank_pos⟩ - C.coord z ⟨0, L.rank_pos⟩).natAbs ≤ C.blockDist w z :=
      hnat ▸ Finset.single_le_sum (f := fun i : Fin L.dim ↦ (C.coord w i - C.coord z i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, L.rank_pos⟩ : Fin L.dim))
    have hm' := hM' w hw
    have hc_z : C.coord z ⟨0, L.rank_pos⟩ = M' + (R : ℤ) + (r : ℤ) + 1 := by
      simp [z]
    have hleZ : ((C.coord w ⟨0, L.rank_pos⟩ - C.coord z ⟨0, L.rank_pos⟩).natAbs : ℤ) ≤
        (C.blockDist w z : ℤ) := Int.ofNat_le.mpr h0
    have hna : |C.coord w ⟨0, L.rank_pos⟩ - C.coord z ⟨0, L.rank_pos⟩| =
        ((C.coord w ⟨0, L.rank_pos⟩ - C.coord z ⟨0, L.rank_pos⟩).natAbs : ℤ) :=
      (Int.natCast_natAbs _).symm
    rw [hc_z] at hna
    omega

end BlockBallTools

end Papers.arxiv_2208_14917
