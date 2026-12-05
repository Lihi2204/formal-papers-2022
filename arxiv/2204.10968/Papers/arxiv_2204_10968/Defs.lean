module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.KonigRay

import PaperLib.Combinatorics.SimpleGraph.BorodinKostochka

/-!
# Cooperative Colorings of Forests: Core Definitions and Parameters

Foundational definitions and API for Peter Bradshaw, *Cooperative colorings of forests*
(`arXiv:2204.10968`, *The Electronic Journal of Combinatorics*, 2023,
`CC.tex`).

## Main declarations

All declarations live in `Papers.«arxiv-2204.10968»`:

- **Degree bounds**: `HasMaxDegreeLe`, `hasMaxDegreeLe_iff_maxDegree_le`,
  `hasMaxDegreeLe_iff_forall_degree_le`, `hasMaxDegreeLe_zero_iff`.
- **Independent transversals**: `HasIndependentTransversal`,
  `hasIndependentTransversal_iff_exists_inter_nonempty`,
  `hasIndependentTransversal_of_two_mul_degree_le`.
- **Cooperative & list colorings**: `HasCooperativeColoring`,
  `coopColoringAuxGraph`, `HasCooperativeListColoring`,
  `coopListColoringAuxGraph`, `HasListColoring`,
  `hasListColoring_iff_hasCooperativeListColoring`.
- **Parameters & hereditary closure**: `HasCoopColoringBound`,
  `HasCoopListColoringBound`, `coopColoringNum`,
  `coopListColoringNum`, `coopColoringNum_le_coopListColoringNum`,
  `coopListColoringNum_le_two_mul`, `coopColoringNum_le_two_mul`,
  `hasCooperativeListColoring_of_embedding_le_coopListColoringNum`,
  `hasCooperativeListColoring_induce_of_le_coopListColoringNum`.
- **Graph classes**: `edgelessClass`, `forestClass`,
  `IsStarForest`, `IsStarForest.exists_edgeless_partition`,
  `starForestClass`, `maxDegreeLeClass`,
  `componentCardLeClass`, `coopListColoringNum_componentCardLeClass_lt`.
- **Adapted colorings**: `IsAdaptedColoring`, `IsAdaptedSimpleColoring`,
  `monoSubgraph`, `monoMultigraphSubgraph`,
  `exists_isAdaptedSimpleColoring_iff_hasCooperativeColoring`,
  `exists_isAdaptedColoring_iff_hasCooperativeColoring`,
  `hasCooperativeColoring_iff_exists_isAdaptedColoring_sigma`.
- **Sanity witness**: `coopColoringNum_starForestClass_one`.

## Source correspondence

Corresponds to `CC.tex` Section 1 (lines 59–105,
`\label{eqn:haxell}`) and Section 2 (lines 110–115).
-/

@[expose] public section

namespace Papers.arxiv_2204_10968

open SimpleGraph

/-! ### 1. Degree Bounds -/

section MaxDegree
variable {V W : Type*}
/-- Every vertex of `G` has neighborhood of extended cardinality at most `d`
(reusing `SimpleGraph.HasMaxDegreeLE`). -/
def HasMaxDegreeLe (G : SimpleGraph V) (d : ℕ) : Prop := G.HasMaxDegreeLE d
lemma hasMaxDegreeLe_def (G : SimpleGraph V) (d : ℕ) :
    HasMaxDegreeLe G d = G.HasMaxDegreeLE d := rfl
@[simp, grind =] lemma hasMaxDegreeLe_iff (G : SimpleGraph V) (d : ℕ) :
    HasMaxDegreeLe G d ↔ ∀ v : V, (G.neighborSet v).encard ≤ (d : ℕ∞) := Iff.rfl
/-- On finite `V` with decidable adjacency, `HasMaxDegreeLe G d` iff `∀ v, G.degree v ≤ d`. -/
theorem hasMaxDegreeLe_iff_forall_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : HasMaxDegreeLe G d ↔ ∀ v : V, G.degree v ≤ d :=
  G.hasMaxDegreeLE_iff_degree_le d
/-- On finite `V` with decidable adjacency, `HasMaxDegreeLe G d` iff `G.maxDegree ≤ d`. -/
theorem hasMaxDegreeLe_iff_maxDegree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : HasMaxDegreeLe G d ↔ G.maxDegree ≤ d := by
  rw [hasMaxDegreeLe_iff_forall_degree_le]
  exact ⟨G.maxDegree_le_of_forall_degree_le d, fun h v ↦ (G.degree_le_maxDegree v).trans h⟩
lemma HasMaxDegreeLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hG : HasMaxDegreeLe G d₁) (hle : d₁ ≤ d₂) : HasMaxDegreeLe G d₂ :=
  SimpleGraph.HasMaxDegreeLE.mono hG hle
lemma HasMaxDegreeLe.induce {G : SimpleGraph V} {d : ℕ}
    (hG : HasMaxDegreeLe G d) (s : Set V) : HasMaxDegreeLe (G.induce s) d := fun v ↦ by
  rw [← Subtype.val_injective.encard_image]
  exact (Set.encard_le_encard (by rintro _ ⟨_, hw, rfl⟩; exact hw)).trans (hG v.1)
lemma HasMaxDegreeLe.anti {G₁ G₂ : SimpleGraph V} {d : ℕ}
    (hle : G₁ ≤ G₂) (hG₂ : HasMaxDegreeLe G₂ d) : HasMaxDegreeLe G₁ d :=
  fun v ↦ (Set.encard_le_encard (fun _ hw ↦ hle hw)).trans (hG₂ v)
lemma Iso.hasMaxDegreeLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    HasMaxDegreeLe G d ↔ HasMaxDegreeLe H d := by
  have hcard : ∀ v : V, (H.neighborSet (e v)).encard = (G.neighborSet v).encard := fun v ↦ by
    have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
      ext w; simp only [Set.mem_image, mem_neighborSet]
      exact ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ e.map_rel_iff.mpr hu,
        fun hw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
    rw [← himg, e.injective.encard_image]
  exact ⟨fun hG w ↦ by simpa [e.apply_symm_apply] using (hcard (e.symm w)).le.trans (hG (e.symm w)),
    fun hH v ↦ (hcard v).symm.le.trans (hH (e v))⟩
lemma hasMaxDegreeLe_bot (d : ℕ) : HasMaxDegreeLe (⊥ : SimpleGraph V) d := fun v ↦ by
  rw [show (⊥ : SimpleGraph V).neighborSet v = ∅ by ext; simp, Set.encard_empty]; exact zero_le
/-- `HasMaxDegreeLe G 0` iff `G = ⊥`. -/
theorem hasMaxDegreeLe_zero_iff (G : SimpleGraph V) : HasMaxDegreeLe G 0 ↔ G = ⊥ := by
  refine ⟨fun hG ↦ ?_, fun h ↦ h ▸ hasMaxDegreeLe_bot 0⟩
  ext u v; simp only [bot_adj, iff_false]; intro hadj
  have hpos : 0 < (G.neighborSet u).encard := Set.encard_pos.mpr ⟨v, hadj⟩
  have hle : (G.neighborSet u).encard ≤ 0 := by simpa using hG u
  exact not_lt_of_ge hle hpos
end MaxDegree

/-! ### 2. Independent Transversals -/

section IndependentTransversal
variable {W κ : Type*}
/-- `H` has an *independent transversal* for `P : κ → Set W` if some independent set `I` meets
each `P k` in a unique vertex. -/
def HasIndependentTransversal (H : SimpleGraph W) (P : κ → Set W) : Prop :=
  ∃ I : Set W, H.IsIndepSet I ∧ ∀ k, ∃! w, w ∈ I ∧ w ∈ P k
lemma hasIndependentTransversal_def (H : SimpleGraph W) (P : κ → Set W) :
    HasIndependentTransversal H P = (∃ I, H.IsIndepSet I ∧ ∀ k, ∃! w, w ∈ I ∧ w ∈ P k) := rfl
@[simp, grind =] lemma hasIndependentTransversal_iff (H : SimpleGraph W) (P : κ → Set W) :
    HasIndependentTransversal H P ↔ ∃ I, H.IsIndepSet I ∧ ∀ k, ∃! w, w ∈ I ∧ w ∈ P k := Iff.rfl
/-- For pairwise disjoint parts `P`, an independent transversal exists iff an independent set
meets every `P k` nonemptily. -/
theorem hasIndependentTransversal_iff_exists_inter_nonempty {H : SimpleGraph W} {P : κ → Set W}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    HasIndependentTransversal H P ↔ ∃ I : Set W, H.IsIndepSet I ∧ ∀ k, (I ∩ P k).Nonempty := by
  refine ⟨fun ⟨I, hI, hu⟩ ↦ ⟨I, hI, fun k ↦ let ⟨w, hw, _⟩ := hu k; ⟨w, hw⟩⟩, fun ⟨I, hI, hne⟩ ↦ ?_⟩
  refine ⟨Set.range (fun k ↦ (hne k).choose), ?_,
    fun k ↦ ⟨(hne k).choose, ⟨⟨k, rfl⟩, (hne k).choose_spec.2⟩, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne'; exact hI (hne i).choose_spec.1 (hne j).choose_spec.1 hne'
  · rintro _ ⟨⟨j, rfl⟩, hwP⟩
    have hjk : j = k := by
      by_contra hne'; exact Set.disjoint_left.mp (hdisj hne') (hne j).choose_spec.2 hwP
    rw [hjk]
/-- **Haxell's Independent Transversal Theorem**: a finite graph with `HasMaxDegreeLe H d` and
finite pairwise disjoint nonempty parts of size `≥ 2 * d` admits an independent transversal. -/
theorem hasIndependentTransversal_of_two_mul_degree_le [Finite W] [Finite κ]
    {H : SimpleGraph W} {d : ℕ} (hdeg : HasMaxDegreeLe H d) {P : κ → Set W}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hne : ∀ k, (P k).Nonempty) (hcard : ∀ k, 2 * d ≤ (P k).ncard) :
    HasIndependentTransversal H P := by
  classical
  have := Fintype.ofFinite W; rw [hasIndependentTransversal_iff_exists_inter_nonempty hdisj]
  let Pf : κ → Finset W := fun k ↦ (Set.toFinite (P k)).toFinset
  have hPf : ∀ k, (Pf k : Set W) = P k := fun k ↦ Set.Finite.coe_toFinset _
  obtain ⟨I, hI_ind, hI_ne⟩ := exists_isIndepSet_inter_nonempty_of_two_mul_degree_le
    ((hasMaxDegreeLe_iff_forall_degree_le H d).mp hdeg) Pf
    (fun i j hij ↦ Finset.disjoint_coe.mp (by rw [hPf i, hPf j]; exact hdisj hij))
    (fun k ↦ Finset.coe_nonempty.mp (by rw [hPf k]; exact hne k))
    (fun k ↦ by have hnc : (P k).ncard = (Pf k).card := by rw [← hPf k, Set.ncard_coe_finset]
                exact hnc ▸ hcard k)
  exact ⟨(I : Set W), hI_ind, fun k ↦ let ⟨w, hw⟩ := hI_ne k
    ⟨w, (Finset.mem_inter.mp hw).1, hPf k ▸ (Finset.mem_inter.mp hw).2⟩⟩
end IndependentTransversal

/-! ### 3. Cooperative Colorings -/

section CooperativeColoring
variable {V ι κ : Type*}

/-- `G : ι → SimpleGraph V` admits a *cooperative coloring* if there exist `R : ι → Set V` with
each `R i` independent in `G i` and `⋃ i, R i = Set.univ`. -/
def HasCooperativeColoring (G : ι → SimpleGraph V) : Prop :=
  ∃ R : ι → Set V, (∀ i, (G i).IsIndepSet (R i)) ∧ ⋃ i, R i = Set.univ
lemma hasCooperativeColoring_def (G : ι → SimpleGraph V) : HasCooperativeColoring G =
    (∃ R : ι → Set V, (∀ i, (G i).IsIndepSet (R i)) ∧ ⋃ i, R i = Set.univ) := rfl
@[simp, grind =] lemma hasCooperativeColoring_iff (G : ι → SimpleGraph V) :
    HasCooperativeColoring G ↔
      ∃ R : ι → Set V, (∀ i, (G i).IsIndepSet (R i)) ∧ ⋃ i, R i = Set.univ := Iff.rfl
/-- `G` has a cooperative coloring iff some `c : V → ι` has no monochromatic edge in any `G i`. -/
theorem hasCooperativeColoring_iff_exists_coloring (G : ι → SimpleGraph V) :
    HasCooperativeColoring G ↔ ∃ c : V → ι, ∀ i u v, (G i).Adj u v → ¬ (c u = i ∧ c v = i) := by
  refine ⟨fun ⟨R, hR, hun⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨fun i ↦ {v | c v = i},
    fun i _ hu _ hv _ huv ↦ hc i _ _ huv ⟨hu, hv⟩, by ext v; simp⟩⟩
  have hex : ∀ v : V, ∃ i : ι, v ∈ R i := fun v ↦ Set.mem_iUnion.mp (hun.symm ▸ Set.mem_univ v)
  exact ⟨fun v ↦ (hex v).choose, fun i u v huv ⟨hu, hv⟩ ↦
    hR i (hu ▸ (hex u).choose_spec) (hv ▸ (hex v).choose_spec) huv.ne huv⟩
/-- A constant family of `k` copies of `G` has a cooperative coloring iff `G` is `k`-colorable. -/
theorem hasCooperativeColoring_const_iff_colorable (k : ℕ) (G : SimpleGraph V) :
    HasCooperativeColoring (fun _ : Fin k ↦ G) ↔ G.Colorable k := by
  rw [hasCooperativeColoring_iff_exists_coloring]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun {u v} huv heq ↦ hc (c u) u v huv ⟨rfl, heq.symm⟩⟩,
    fun ⟨c⟩ ↦ ⟨c, fun _ u v huv ⟨hu, hv⟩ ↦ c.valid huv (hu.trans hv.symm)⟩⟩
/-- Auxiliary graph on `V × ι` translating cooperative colorings into independent transversals. -/
def coopColoringAuxGraph (G : ι → SimpleGraph V) : SimpleGraph (V × ι) where
  Adj p q := p.2 = q.2 ∧ (G p.2).Adj p.1 q.1
  symm := ⟨fun _ _ ⟨h2, h1⟩ ↦ ⟨h2.symm, h2 ▸ h1.symm⟩⟩
  loopless := ⟨fun p ⟨_, h1⟩ ↦ (G p.2).loopless.irrefl p.1 h1⟩
lemma coopColoringAuxGraph_def (G : ι → SimpleGraph V) : coopColoringAuxGraph G =
    ⟨fun p q ↦ p.2 = q.2 ∧ (G p.2).Adj p.1 q.1,
      (coopColoringAuxGraph G).symm, (coopColoringAuxGraph G).loopless⟩ := rfl
@[simp, grind =] lemma coopColoringAuxGraph_adj (G : ι → SimpleGraph V) (p q : V × ι) :
    (coopColoringAuxGraph G).Adj p q ↔ p.2 = q.2 ∧ (G p.2).Adj p.1 q.1 := Iff.rfl
/-- `G` has a cooperative coloring iff `coopColoringAuxGraph G` has an independent transversal for
the fibers `{v} × ι`. -/
theorem hasCooperativeColoring_iff_hasIndependentTransversal (G : ι → SimpleGraph V) :
    HasCooperativeColoring G ↔
      HasIndependentTransversal (coopColoringAuxGraph G) (fun v ↦ {p : V × ι | p.1 = v}) := by
  rw [hasCooperativeColoring_iff_exists_coloring, hasIndependentTransversal_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨{p : V × ι | p.2 = c p.1}, ?_, fun v ↦ ⟨(v, c v), ⟨rfl, rfl⟩, ?_⟩⟩
    · rintro ⟨u, i⟩ hui ⟨v, j⟩ hvj _ ⟨hij, hadj⟩; simp only [Set.mem_ofPred_eq] at hui hvj
      exact hc i u v hadj ⟨hui.symm, hvj.symm.trans hij.symm⟩
    · rintro ⟨u, i⟩ ⟨hi, hu⟩; simp only [Set.mem_ofPred_eq] at hi hu
      exact Prod.ext hu (hi.trans (congrArg c hu))
  · rintro ⟨I, hI, huniq⟩
    let p : V → V × ι := fun v ↦ (huniq v).choose
    have hpI : ∀ v, p v ∈ I := fun v ↦ (huniq v).choose_spec.1.1
    refine ⟨fun v ↦ (p v).2, fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
    have hpu : p u = (u, i) := Prod.ext (huniq u).choose_spec.1.2 hu
    have hpv : p v = (v, i) := Prod.ext (huniq v).choose_spec.1.2 hv
    have hne : p u ≠ p v := by rw [hpu, hpv]; intro h; exact huv.ne (congrArg Prod.fst h)
    exact hI (hpI u) (hpI v) hne (by rw [hpu, hpv, coopColoringAuxGraph_adj]; exact ⟨rfl, huv⟩)
lemma HasCooperativeColoring.of_comp {G : ι → SimpleGraph V} {f : κ → ι}
    (hf : Function.Injective f) (h : HasCooperativeColoring (G ∘ f)) :
    HasCooperativeColoring G := by
  rw [hasCooperativeColoring_iff_exists_coloring] at h ⊢; obtain ⟨c, hc⟩ := h
  refine ⟨f ∘ c, fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
  have huv' : (G (f (c u))).Adj u v := by have h1 : f (c u) = i := hu; rwa [h1]
  exact hc (c u) u v huv' ⟨rfl, (hf (hu.trans hv.symm)).symm⟩
lemma HasCooperativeColoring.of_equiv {G : ι → SimpleGraph V} (e : κ ≃ ι)
    (h : HasCooperativeColoring (G ∘ e)) : HasCooperativeColoring G :=
  HasCooperativeColoring.of_comp e.injective h
end CooperativeColoring

/-! ### 4. Cooperative List Colorings and List Colorings -/

section CooperativeListColoring
variable {V ι : Type*}
/-- `G : ∀ i, SimpleGraph (S i)` on `S i ⊆ V` admits a *cooperative list coloring* if there exist
`R : ι → Set V` with `R i ⊆ S i`, `{x : S i | x.1 ∈ R i}` independent in `G i`, and
`⋃ i, R i = Set.univ`. -/
def HasCooperativeListColoring (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)) : Prop :=
  ∃ R : ι → Set V, (∀ i, R i ⊆ S i) ∧
    (∀ i, (G i).IsIndepSet {x : S i | x.1 ∈ R i}) ∧ ⋃ i, R i = Set.univ
lemma hasCooperativeListColoring_def (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)) :
    HasCooperativeListColoring S G = (∃ R : ι → Set V, (∀ i, R i ⊆ S i) ∧
      (∀ i, (G i).IsIndepSet {x : S i | x.1 ∈ R i}) ∧ ⋃ i, R i = Set.univ) := rfl
@[simp, grind =] lemma hasCooperativeListColoring_iff (S : ι → Set V)
    (G : ∀ i, SimpleGraph (S i)) : HasCooperativeListColoring S G ↔ ∃ R : ι → Set V,
      (∀ i, R i ⊆ S i) ∧ (∀ i, (G i).IsIndepSet {x : S i | x.1 ∈ R i}) ∧ ⋃ i, R i = Set.univ :=
  Iff.rfl
/-- `(S, G)` admits a cooperative list coloring iff some `c : V → ι` chooses `v ∈ S (c v)` with no
monochromatic edge in any `G i`. -/
theorem hasCooperativeListColoring_iff_exists_coloring (S : ι → Set V)
    (G : ∀ i, SimpleGraph (S i)) : HasCooperativeListColoring S G ↔ ∃ c : V → ι,
      (∀ v, v ∈ S (c v)) ∧ ∀ i (u v : S i), (G i).Adj u v → ¬ (c u.1 = i ∧ c v.1 = i) := by
  refine ⟨fun ⟨R, hRS, hRind, hun⟩ ↦ ?_, fun ⟨c, hcS, hcadj⟩ ↦ ⟨fun i ↦ {v | c v = i},
    fun _ _ hv ↦ hv ▸ hcS _, fun i _ hu _ hv _ huv ↦ hcadj i _ _ huv ⟨hu, hv⟩, by ext v; simp⟩⟩
  have hex : ∀ v : V, ∃ i : ι, v ∈ R i := fun v ↦ Set.mem_iUnion.mp (hun.symm ▸ Set.mem_univ v)
  refine ⟨fun v ↦ (hex v).choose, fun v ↦ hRS _ (hex v).choose_spec, fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
  have huR : u ∈ {x : S i | x.1 ∈ R i} := by
    have h1 : (hex u.1).choose = i := hu; have h2 := (hex u.1).choose_spec; rwa [h1] at h2
  have hvR : v ∈ {x : S i | x.1 ∈ R i} := by
    have h1 : (hex v.1).choose = i := hv; have h2 := (hex v.1).choose_spec; rwa [h1] at h2
  exact hRind i huR hvR huv.ne huv
/-- Auxiliary graph on `Σ i : ι, S i` translating cooperative list colorings into independent
transversals. -/
def coopListColoringAuxGraph (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)) :
    SimpleGraph (Σ i : ι, S i) where
  Adj p q := ∃ h : p.1 = q.1, (G q.1).Adj (h ▸ p.2) q.2
  symm := ⟨by rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩; dsimp only at h hadj; subst h; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by rintro ⟨i, u⟩ ⟨_, hadj⟩; exact (G i).loopless.irrefl u hadj⟩
lemma coopListColoringAuxGraph_def (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)) :
    coopListColoringAuxGraph S G =
      ⟨fun p q ↦ ∃ h : p.1 = q.1, (G q.1).Adj (h ▸ p.2) q.2,
        (coopListColoringAuxGraph S G).symm, (coopListColoringAuxGraph S G).loopless⟩ := rfl
@[simp, grind =] lemma coopListColoringAuxGraph_adj_same (S : ι → Set V)
    (G : ∀ i, SimpleGraph (S i)) (i : ι) (u v : S i) :
    (coopListColoringAuxGraph S G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
/-- `(S, G)` has a cooperative list coloring iff `coopListColoringAuxGraph S G` has an independent
transversal for the fibers `{p : Σ i, S i | p.2.1 = v}`. -/
theorem hasCooperativeListColoring_iff_hasIndependentTransversal (S : ι → Set V)
    (G : ∀ i, SimpleGraph (S i)) : HasCooperativeListColoring S G ↔
      HasIndependentTransversal (coopListColoringAuxGraph S G)
        (fun v ↦ {p : Σ i, S i | p.2.1 = v}) := by
  rw [hasCooperativeListColoring_iff_exists_coloring, hasIndependentTransversal_iff]
  constructor
  · rintro ⟨c, hcS, hcadj⟩
    refine ⟨{p : Σ i, S i | p.1 = c p.2.1}, ?_, fun v ↦ ⟨⟨c v, ⟨v, hcS v⟩⟩, ⟨rfl, rfl⟩, ?_⟩⟩
    · rintro ⟨i, u⟩ hui ⟨j, v⟩ hvj _ ⟨h, hadj⟩
      dsimp only at h hadj; subst h; simp only [Set.mem_ofPred_eq] at hui hvj
      exact hcadj i u v hadj ⟨hui.symm, hvj.symm⟩
    · rintro ⟨i, ⟨u, hu⟩⟩ ⟨hi, huv⟩
      simp only [Set.mem_ofPred_eq] at hi huv; subst huv; subst hi; rfl
  · rintro ⟨I, hI, huniq⟩
    let q : V → Σ i, S i := fun v ↦ (huniq v).choose
    have hqI : ∀ v, q v ∈ I := fun v ↦ (huniq v).choose_spec.1.1
    have hq2 : ∀ v, (q v).2.1 = v := fun v ↦ (huniq v).choose_spec.1.2
    have hq_eq : ∀ {i} (x : S i), (q x.1).1 = i → q x.1 = ⟨i, x⟩ := fun {i} x h1 ↦ by
      have h2 := hq2 x.1; cases h : q x.1 with
      | mk j y => rw [h] at h1 h2; subst h1; exact congrArg (Sigma.mk _) (Subtype.ext h2)
    refine ⟨fun v ↦ (q v).1, fun v ↦ by have hm := (q v).2.2; rwa [hq2 v] at hm,
      fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
    have hqu := hq_eq u hu; have hqv := hq_eq v hv
    have hne : q u.1 ≠ q v.1 := by
      rw [hqu, hqv]; intro heq; exact huv.ne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    exact hI (hqI u.1) (hqI v.1) hne
      (by rw [hqu, hqv, coopListColoringAuxGraph_adj_same]; exact huv)
/-- `G` admits a *list coloring* for color lists `L : V → Set ι` if some proper coloring `c : V → ι`
satisfies `c v ∈ L v` for all `v`. -/
def HasListColoring (G : SimpleGraph V) (L : V → Set ι) : Prop :=
  ∃ c : V → ι, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v
lemma hasListColoring_def (G : SimpleGraph V) (L : V → Set ι) :
    HasListColoring G L = (∃ c : V → ι, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v) := rfl
@[simp, grind =] lemma hasListColoring_iff (G : SimpleGraph V) (L : V → Set ι) :
    HasListColoring G L ↔ ∃ c : V → ι, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := Iff.rfl
/-- List coloring of `(G, L)` is equivalent to cooperative list coloring of the color-induced
subgraphs `G.induce {v | i ∈ L v}`. -/
theorem hasListColoring_iff_hasCooperativeListColoring (G : SimpleGraph V) (L : V → Set ι) :
    HasListColoring G L ↔
      HasCooperativeListColoring (fun i : ι ↦ {v : V | i ∈ L v})
        (fun i : ι ↦ G.induce {v : V | i ∈ L v}) := by
  rw [hasListColoring_iff, hasCooperativeListColoring_iff_exists_coloring]
  exact exists_congr fun c ↦
    ⟨fun ⟨hcL, hproper⟩ ↦ ⟨hcL, fun _ u v huv ⟨hu, hv⟩ ↦ hproper u.1 v.1 huv (hu.trans hv.symm)⟩,
      fun ⟨hcL, hcoop⟩ ↦ ⟨hcL, fun u v huv heq ↦
        hcoop (c u) ⟨u, hcL u⟩ ⟨v, heq ▸ hcL v⟩ huv ⟨rfl, heq.symm⟩⟩⟩
lemma HasCooperativeListColoring.of_subset {S' S : ι → Set V} {G : ∀ i, SimpleGraph (S i)}
    (hsub : ∀ i, S' i ⊆ S i)
    (h : HasCooperativeListColoring S' (fun i ↦ (G i).comap (Set.inclusion (hsub i)))) :
    HasCooperativeListColoring S G := by
  rw [hasCooperativeListColoring_iff_exists_coloring] at h ⊢; obtain ⟨c, hcS', hcadj⟩ := h
  exact ⟨c, fun v ↦ hsub (c v) (hcS' v), fun i u v huv ⟨hu, hv⟩ ↦
    hcadj i ⟨u.1, by have h1 := hcS' u.1; rwa [hu] at h1⟩
      ⟨v.1, by have h1 := hcS' v.1; rwa [hv] at h1⟩ huv ⟨hu, hv⟩⟩
end CooperativeListColoring

/-! ### 5. Parameters $m_{\mathcal{H}}(d)$ and $\ell_{\mathcal{H}}(d)$ and Hereditary Closure -/

section Parameters

/-- Every finite family of `≥ m` graphs in `ℋ` of max degree `≤ d` on a common finite vertex set
admits a cooperative coloring. -/
def HasCoopColoringBound (ℋ : GraphClass) (d m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι] (G : ι → SimpleGraph V),
    m ≤ Fintype.card ι → (∀ i, ℋ (G i)) → (∀ i, HasMaxDegreeLe (G i) d) → HasCooperativeColoring G
lemma hasCoopColoringBound_def (ℋ : GraphClass) (d m : ℕ) : HasCoopColoringBound ℋ d m =
    (∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι] (G : ι → SimpleGraph V), m ≤ Fintype.card ι →
      (∀ i, ℋ (G i)) → (∀ i, HasMaxDegreeLe (G i) d) → HasCooperativeColoring G) := rfl
@[simp, grind =] lemma hasCoopColoringBound_iff (ℋ : GraphClass) (d m : ℕ) :
    HasCoopColoringBound ℋ d m ↔ ∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι]
      (G : ι → SimpleGraph V), m ≤ Fintype.card ι → (∀ i, ℋ (G i)) →
      (∀ i, HasMaxDegreeLe (G i) d) → HasCooperativeColoring G := Iff.rfl

/-- Every finite family of graphs in `ℋ` of max degree `≤ d` on subsets `S i` of a finite `V`,
covering each vertex `≥ ℓ` times, admits a cooperative list coloring. -/
def HasCoopListColoringBound (ℋ : GraphClass) (d ℓ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι] (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)),
    (∀ i, ℋ (G i)) → (∀ i, HasMaxDegreeLe (G i) d) →
    (∀ v : V, ℓ ≤ ({i : ι | v ∈ S i}).ncard) → HasCooperativeListColoring S G
lemma hasCoopListColoringBound_def (ℋ : GraphClass) (d ℓ : ℕ) : HasCoopListColoringBound ℋ d ℓ =
    (∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι] (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)),
      (∀ i, ℋ (G i)) → (∀ i, HasMaxDegreeLe (G i) d) →
      (∀ v : V, ℓ ≤ ({i : ι | v ∈ S i}).ncard) → HasCooperativeListColoring S G) := rfl
@[simp, grind =] lemma hasCoopListColoringBound_iff (ℋ : GraphClass) (d ℓ : ℕ) :
    HasCoopListColoringBound ℋ d ℓ ↔ ∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι]
      (S : ι → Set V) (G : ∀ i, SimpleGraph (S i)), (∀ i, ℋ (G i)) →
      (∀ i, HasMaxDegreeLe (G i) d) → (∀ v : V, ℓ ≤ ({i : ι | v ∈ S i}).ncard) →
      HasCooperativeListColoring S G := Iff.rfl

/-- **Haxell's cooperative list coloring bound** (`d ≥ 1`) with threshold `2 * d`. -/
theorem hasCoopListColoringBound_all_two_mul {d : ℕ} (hd : 1 ≤ d) :
    HasCoopListColoringBound (fun _ _ ↦ True) d (2 * d) := by
  intro V _ ι _ S G _ hdeg hcov
  rw [hasCooperativeListColoring_iff_hasIndependentTransversal]
  have haux : HasMaxDegreeLe (coopListColoringAuxGraph S G) d := by
    rintro ⟨i, u⟩; let f : S i → Σ j : ι, S j := fun x ↦ ⟨i, x⟩
    have hf : Function.Injective f := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have himg : f '' (G i).neighborSet u = (coopListColoringAuxGraph S G).neighborSet ⟨i, u⟩ := by
      ext ⟨j, v⟩; simp only [Set.mem_image, mem_neighborSet, f]
      exact ⟨fun ⟨_, hw, heq⟩ ↦ by cases heq; exact ⟨rfl, hw⟩,
        fun ⟨h, hadj⟩ ↦ by dsimp only at h hadj; subst h; exact ⟨v, hadj, rfl⟩⟩
    rw [← himg, hf.encard_image]; exact hdeg i u
  let P : V → Set (Σ i : ι, S i) := fun v ↦ {p | p.2.1 = v}
  have hdisj : Pairwise fun u v ↦ Disjoint (P u) (P v) := fun _ _ huv ↦
    Set.disjoint_left.mpr fun _ hpu hpv ↦ huv (hpu.symm.trans hpv)
  have hcard : ∀ v : V, (P v).ncard = ({i : ι | v ∈ S i}).ncard := fun v ↦ by
    let f : {i : ι | v ∈ S i} → Σ i : ι, S i := fun i ↦ ⟨i.1, ⟨v, i.2⟩⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Sigma.mk.inj_iff.mp h).1
    have hrange : Set.range f = P v := by
      ext ⟨i, ⟨w, hw⟩⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, P, f]
      refine ⟨fun ⟨⟨j, _⟩, heq⟩ ↦ ?_, fun hwv ↦ hwv ▸ ⟨⟨i, hw⟩, rfl⟩⟩
      have h1 : j = i := (Sigma.mk.inj_iff.mp heq).1; subst h1
      exact (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
    rw [← hrange, Set.ncard_range_of_injective hf]; rfl
  have hne : ∀ v : V, (P v).Nonempty := fun v ↦ by
    rw [← Set.ncard_pos (Set.toFinite _), hcard v]; have := hcov v; omega
  exact hasIndependentTransversal_of_two_mul_degree_le haux hdisj hne
    (fun v ↦ (hcard v).symm ▸ hcov v)

/-- All-degree Haxell cooperative list coloring bound with threshold `max 1 (2 * d)`. -/
theorem hasCoopListColoringBound_all_max_one_two_mul (d : ℕ) :
    HasCoopListColoringBound (fun _ _ ↦ True) d (max 1 (2 * d)) := by
  by_cases hd : d = 0
  · subst hd; intro V _ ι _ S G _ hdeg hcov
    rw [hasCooperativeListColoring_iff_exists_coloring]
    have hex : ∀ v : V, ∃ i : ι, v ∈ S i := fun v ↦
      (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le Nat.zero_lt_one (hcov v))
    refine ⟨fun v ↦ (hex v).choose, fun v ↦ (hex v).choose_spec, fun i u v huv _ ↦ ?_⟩
    have hbot : G i = ⊥ := (hasMaxDegreeLe_zero_iff (G i)).mp (hdeg i); rw [hbot] at huv; exact huv
  · simpa [Nat.max_eq_right (by omega : 1 ≤ 2 * d)] using
      hasCoopListColoringBound_all_two_mul (Nat.pos_of_ne_zero hd)

/-- Cooperative coloring number $m_{\mathcal{H}}(d)$. -/
noncomputable def coopColoringNum (ℋ : GraphClass) (d : ℕ) : ℕ :=
  sInf {m : ℕ | HasCoopColoringBound ℋ d m}
lemma coopColoringNum_def (ℋ : GraphClass) (d : ℕ) :
    coopColoringNum ℋ d = sInf {m : ℕ | HasCoopColoringBound ℋ d m} := rfl
/-- Cooperative list coloring number $\ell_{\mathcal{H}}(d)$. -/
noncomputable def coopListColoringNum (ℋ : GraphClass) (d : ℕ) : ℕ :=
  sInf {ℓ : ℕ | HasCoopListColoringBound ℋ d ℓ}
lemma coopListColoringNum_def (ℋ : GraphClass) (d : ℕ) :
    coopListColoringNum ℋ d = sInf {ℓ : ℕ | HasCoopListColoringBound ℋ d ℓ} := rfl

private lemma hasCoopColoringBound_of_list_univ {ℋ : GraphClass} {d ℓ : ℕ}
    (h : HasCoopListColoringBound ℋ d ℓ) (hℋ : ∀ {V : Type} (G : SimpleGraph V),
      ℋ G → ℋ (G.induce Set.univ)) : HasCoopColoringBound ℋ d ℓ := by
  intro V _ ι _ G hcard hG hdeg
  have hlist := h V ι (fun _ ↦ Set.univ) (fun i ↦ (G i).induce Set.univ) (fun i ↦ hℋ _ (hG i))
    (fun i ↦ HasMaxDegreeLe.induce (hdeg i) Set.univ) fun v ↦ by
      rw [show {i : ι | v ∈ (Set.univ : Set V)} = Set.univ by ext; simp,
        Set.ncard_univ, Nat.card_eq_fintype_card]; exact hcard
  rw [hasCooperativeListColoring_iff_exists_coloring] at hlist
  rw [hasCooperativeColoring_iff_exists_coloring]; obtain ⟨c, _, hcadj⟩ := hlist
  exact ⟨c, fun i u v huv hcol ↦ hcadj i ⟨u, trivial⟩ ⟨v, trivial⟩ huv hcol⟩

theorem hasCoopColoringBound_coopColoringNum (ℋ : GraphClass) (d : ℕ) :
    HasCoopColoringBound ℋ d (coopColoringNum ℋ d) :=
  Nat.sInf_mem (s := {m : ℕ | HasCoopColoringBound ℋ d m})
    ⟨max 1 (2 * d), fun V _ ι _ G hcard _ hdeg ↦
      hasCoopColoringBound_of_list_univ (hasCoopListColoringBound_all_max_one_two_mul d)
        (fun _ _ ↦ trivial) V ι G hcard (fun _ ↦ trivial) hdeg⟩
theorem hasCoopListColoringBound_coopListColoringNum (ℋ : GraphClass) (d : ℕ) :
    HasCoopListColoringBound ℋ d (coopListColoringNum ℋ d) :=
  Nat.sInf_mem (s := {ℓ : ℕ | HasCoopListColoringBound ℋ d ℓ})
    ⟨max 1 (2 * d), fun V _ ι _ S G _ hdeg hcov ↦
      hasCoopListColoringBound_all_max_one_two_mul d V ι S G (fun _ ↦ trivial) hdeg hcov⟩
theorem coopColoringNum_le_iff {ℋ : GraphClass} {d m : ℕ} :
    coopColoringNum ℋ d ≤ m ↔ HasCoopColoringBound ℋ d m :=
  ⟨fun hle V _ ι _ G hcard hℋ hdeg ↦
    hasCoopColoringBound_coopColoringNum ℋ d V ι G (hle.trans hcard) hℋ hdeg,
    fun hm ↦ Nat.sInf_le hm⟩
theorem coopListColoringNum_le_iff {ℋ : GraphClass} {d ℓ : ℕ} :
    coopListColoringNum ℋ d ≤ ℓ ↔ HasCoopListColoringBound ℋ d ℓ :=
  ⟨fun hle V _ ι _ S G hℋ hdeg hcov ↦ hasCoopListColoringBound_coopListColoringNum ℋ d V ι S G
    hℋ hdeg (fun v ↦ hle.trans (hcov v)), fun hℓ ↦ Nat.sInf_le hℓ⟩
lemma coopColoringNum_le_of_bound {ℋ : GraphClass} {d m : ℕ}
    (hm : HasCoopColoringBound ℋ d m) : coopColoringNum ℋ d ≤ m := coopColoringNum_le_iff.mpr hm
lemma le_coopColoringNum_of_not_bound {ℋ : GraphClass} {d m : ℕ}
    (hnot : ¬ HasCoopColoringBound ℋ d m) : m + 1 ≤ coopColoringNum ℋ d := by
  by_contra hlt; push Not at hlt; exact hnot (coopColoringNum_le_iff.mp (Nat.le_of_lt_succ hlt))
lemma one_le_coopColoringNum (ℋ : GraphClass) (d : ℕ) : 1 ≤ coopColoringNum ℋ d := by
  refine le_coopColoringNum_of_not_bound fun h0 ↦ ?_
  have hcc := h0 PUnit PEmpty (fun i ↦ PEmpty.elim i) (Nat.zero_le _)
    (fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i)
  rw [hasCooperativeColoring_iff_exists_coloring] at hcc
  obtain ⟨c, _⟩ := hcc; exact PEmpty.elim (c PUnit.unit)
lemma coopListColoringNum_le_of_bound {ℋ : GraphClass} {d ℓ : ℕ}
    (hℓ : HasCoopListColoringBound ℋ d ℓ) : coopListColoringNum ℋ d ≤ ℓ :=
  coopListColoringNum_le_iff.mpr hℓ
lemma le_coopListColoringNum_of_not_bound {ℋ : GraphClass} {d ℓ : ℕ}
    (hnot : ¬ HasCoopListColoringBound ℋ d ℓ) : ℓ + 1 ≤ coopListColoringNum ℋ d := by
  by_contra hlt; push Not at hlt; exact hnot (coopListColoringNum_le_iff.mp (Nat.le_of_lt_succ hlt))
lemma one_le_coopListColoringNum (ℋ : GraphClass) (d : ℕ) : 1 ≤ coopListColoringNum ℋ d := by
  refine le_coopListColoringNum_of_not_bound fun h0 ↦ ?_
  have hcc := h0 PUnit PEmpty (fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i)
    (fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i) (fun _ ↦ Nat.zero_le _)
  rw [hasCooperativeListColoring_iff_exists_coloring] at hcc
  obtain ⟨c, _, _⟩ := hcc; exact PEmpty.elim (c PUnit.unit)
lemma coopColoringNum_mono_class {ℋ₁ ℋ₂ : GraphClass} (hsub : ℋ₁.Subset ℋ₂) (d : ℕ) :
    coopColoringNum ℋ₁ d ≤ coopColoringNum ℋ₂ d :=
  coopColoringNum_le_of_bound fun V _ ι _ G hcard hℋ₁ hdeg ↦
    hasCoopColoringBound_coopColoringNum ℋ₂ d V ι G hcard (fun i ↦ hsub _ (hℋ₁ i)) hdeg
lemma coopListColoringNum_mono_class {ℋ₁ ℋ₂ : GraphClass} (hsub : ℋ₁.Subset ℋ₂) (d : ℕ) :
    coopListColoringNum ℋ₁ d ≤ coopListColoringNum ℋ₂ d :=
  coopListColoringNum_le_of_bound fun V _ ι _ S G hℋ₁ hdeg hcov ↦
    hasCoopListColoringBound_coopListColoringNum ℋ₂ d V ι S G (fun i ↦ hsub _ (hℋ₁ i)) hdeg hcov
lemma coopColoringNum_mono_degree (ℋ : GraphClass) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    coopColoringNum ℋ d₁ ≤ coopColoringNum ℋ d₂ :=
  coopColoringNum_le_of_bound fun V _ ι _ G hcard hℋ hdeg ↦
    hasCoopColoringBound_coopColoringNum ℋ d₂ V ι G hcard hℋ
      (fun i ↦ HasMaxDegreeLe.mono (hdeg i) hle)
lemma coopListColoringNum_mono_degree (ℋ : GraphClass) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    coopListColoringNum ℋ d₁ ≤ coopListColoringNum ℋ d₂ :=
  coopListColoringNum_le_of_bound fun V _ ι _ S G hℋ hdeg hcov ↦
    hasCoopListColoringBound_coopListColoringNum ℋ d₂ V ι S G hℋ
      (fun i ↦ HasMaxDegreeLe.mono (hdeg i) hle) hcov

/-- For any isomorphism-closed graph class `ℋ` and `d`, $m_{\mathcal{H}}(d) \le
\ell_{\mathcal{H}}(d)$. -/
theorem coopColoringNum_le_coopListColoringNum {ℋ : GraphClass} (hℋ : IsGraphClass ℋ) (d : ℕ) :
    coopColoringNum ℋ d ≤ coopListColoringNum ℋ d :=
  coopColoringNum_le_of_bound <|
    hasCoopColoringBound_of_list_univ (hasCoopListColoringBound_coopListColoringNum ℋ d)
      fun _ hG ↦ hℋ { toEquiv := (Equiv.Set.univ _).symm, map_rel_iff' := Iff.rfl } hG

/-- Haxell's upper bound $\ell_{\mathcal{H}}(d) \le 2d$ for every graph class `ℋ` and `d ≥ 1`. -/
theorem coopListColoringNum_le_two_mul (ℋ : GraphClass) {d : ℕ} (hd : 1 ≤ d) :
    coopListColoringNum ℋ d ≤ 2 * d :=
  coopListColoringNum_le_of_bound fun V _ ι _ S G _ hdeg hcov ↦
    hasCoopListColoringBound_all_two_mul hd V ι S G (fun _ ↦ trivial) hdeg hcov

/-- Haxell's upper bound $m_{\mathcal{H}}(d) \le 2d$ for isomorphism-closed `ℋ` and `d ≥ 1`. -/
theorem coopColoringNum_le_two_mul (ℋ : GraphClass) (hℋ : IsGraphClass ℋ) {d : ℕ} (hd : 1 ≤ d) :
    coopColoringNum ℋ d ≤ 2 * d :=
  (coopColoringNum_le_coopListColoringNum hℋ d).trans (coopListColoringNum_le_two_mul ℋ hd)

/-- **Hereditary closure invariance for $\ell_{\mathcal{A}}(d)$**: if `𝒜` is isomorphism-closed,
each `H i` embeds into some finite `G ∈ 𝒜` with `HasMaxDegreeLe G d`, and every `v` lies in
`≥ coopListColoringNum 𝒜 d` sets `S i`, then `(S, H)` admits a cooperative list coloring. -/
theorem hasCooperativeListColoring_of_embedding_le_coopListColoringNum {𝒜 : GraphClass}
    (h𝒜 : IsGraphClass 𝒜) {d : ℕ} {V ι : Type*} [Finite V] [Finite ι]
    {S : ι → Set V} {H : ∀ i, SimpleGraph (S i)}
    (hH : ∀ i, ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      𝒜 G ∧ HasMaxDegreeLe G d ∧ Nonempty (H i ↪g G))
    (hdeg : ∀ v : V, coopListColoringNum 𝒜 d ≤ ({i : ι | v ∈ S i}).ncard) :
    HasCooperativeListColoring S H := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite ι; set ℓ := coopListColoringNum 𝒜 d
  let eV := Fintype.equivFin V; let eι := Fintype.equivFin ι
  let W : Fin (Fintype.card ι) → Type := fun j ↦ (hH (eι.symm j)).choose
  let instW : ∀ j, Fintype (W j) := fun j ↦ (hH (eι.symm j)).choose_spec.choose
  let G : ∀ j, SimpleGraph (W j) := fun j ↦ (hH (eι.symm j)).choose_spec.choose_spec.choose
  have hG𝒜 : ∀ j, 𝒜 (G j) := fun j ↦ (hH (eι.symm j)).choose_spec.choose_spec.choose_spec.1
  have hGd : ∀ j, HasMaxDegreeLe (G j) d :=
    fun j ↦ (hH (eι.symm j)).choose_spec.choose_spec.choose_spec.2.1
  let f : ∀ j, H (eι.symm j) ↪g G j :=
    fun j ↦ (hH (eι.symm j)).choose_spec.choose_spec.choose_spec.2.2.some
  let Vext : Type := Fin (Fintype.card V) ⊕
    (Σ j : Fin (Fintype.card ι), {w : W j // w ∉ Set.range (f j)}) ⊕
    (Σ j : Fin (Fintype.card ι), {k : Fin (Fintype.card V) // eV.symm k ∈ S (eι.symm j)})
  let ιext : Type := Fin (Fintype.card ι) ⊕ (Fin (Fintype.card ι) × Fin ℓ)
  let φ : ∀ (b : Bool) (j : Fin (Fintype.card ι)), W j → Vext := fun b j w ↦
    if hw : w ∈ Set.range (f j) then
      if b then Sum.inl (eV hw.choose.1) else Sum.inr (Sum.inr ⟨j, ⟨eV hw.choose.1, by simp⟩⟩)
    else Sum.inr (Sum.inl ⟨j, ⟨w, hw⟩⟩)
  have hφ_app : ∀ b j (x : S (eι.symm j)), φ b j (f j x) =
      if b then Sum.inl (eV x.1) else Sum.inr (Sum.inr ⟨j, ⟨eV x.1, by simp⟩⟩) := fun b j x ↦ by
    have hx : f j x ∈ Set.range (f j) := ⟨x, rfl⟩; simp only [φ, hx, ↓reduceDIte]
    have hEq := (f j).injective hx.choose_spec
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, hEq]
  have hφ_inj : ∀ b j, Function.Injective (φ b j) := fun b j w₁ w₂ heq ↦ by
    by_cases h₁ : w₁ ∈ Set.range (f j) <;> by_cases h₂ : w₂ ∈ Set.range (f j)
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      have hx : h₁.choose = h₂.choose := by
        cases b
        · exact Subtype.ext (eV.injective (congrArg Subtype.val
            (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).2)))
        · exact Subtype.ext (eV.injective (Sum.inl.inj heq))
      exact h₁.choose_spec.symm.trans (by rw [hx]; exact h₂.choose_spec)
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq; cases b <;> cases heq
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq; cases b <;> cases heq
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj heq))).2)
  let Sext : ιext → Set Vext := fun k ↦ match k with
    | Sum.inl j => Set.range (φ true j) | Sum.inr (j, _) => Set.range (φ false j)
  let eqExt : ∀ k, W (Sum.elim id Prod.fst k) ≃ Sext k := fun k ↦ match k with
    | Sum.inl j => Equiv.ofInjective (φ true j) (hφ_inj true j)
    | Sum.inr (j, _) => Equiv.ofInjective (φ false j) (hφ_inj false j)
  let Gext : ∀ k, SimpleGraph (Sext k) := fun k ↦ (G _).comap (eqExt k).symm
  let isoExt : ∀ k, G (Sum.elim id Prod.fst k) ≃g Gext k := fun k ↦
    RelIso.symm { toEquiv := (eqExt k).symm, map_rel_iff' := Iff.rfl }
  have hcov_fin : ∀ (j : Fin (Fintype.card ι)) (z : Vext),
      (∀ m : Fin ℓ, z ∈ Sext (Sum.inr (j, m))) → ℓ ≤ ({k : ιext | z ∈ Sext k}).ncard := by
    intro j z hz; let g : Fin ℓ → ιext := fun m ↦ Sum.inr (j, m)
    have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
    calc ℓ = (Set.range g).ncard := by
          rw [Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨m, rfl⟩; exact hz m) (Set.toFinite _)
  have hcov : ∀ z : Vext, ℓ ≤ ({k : ιext | z ∈ Sext k}).ncard := by
    rintro (v' | ⟨j, ⟨w, hw⟩⟩ | ⟨j, ⟨v', hv'⟩⟩)
    · have hsub : (Sum.inl ∘ eι) '' {i : ι | eV.symm v' ∈ S i} ⊆
          {k : ιext | Sum.inl v' ∈ Sext k} := by
        rintro _ ⟨i, hi, rfl⟩; refine ⟨f (eι i) ⟨eV.symm v', by simpa using hi⟩, ?_⟩
        simpa [eV.apply_symm_apply] using hφ_app true (eι i) ⟨eV.symm v', by simpa using hi⟩
      calc ℓ ≤ ({i : ι | eV.symm v' ∈ S i}).ncard := hdeg (eV.symm v')
        _ = ((Sum.inl ∘ eι) '' {i : ι | eV.symm v' ∈ S i}).ncard :=
            (Set.ncard_image_of_injective _ (Sum.inl_injective.comp eι.injective)).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · exact hcov_fin j _ fun _ ↦ ⟨w, by simp only [φ, hw, ↓reduceDIte]⟩
    · exact hcov_fin j _ fun _ ↦ ⟨f j ⟨eV.symm v', hv'⟩, by
        simpa [eV.apply_symm_apply] using hφ_app false j ⟨eV.symm v', hv'⟩⟩
  have hlist := hasCoopListColoringBound_coopListColoringNum 𝒜 d Vext ιext Sext Gext
    (fun k ↦ h𝒜 (isoExt k) (hG𝒜 _))
    (fun k ↦ (Iso.hasMaxDegreeLe_iff (isoExt k) d).mp (hGd _)) hcov
  rw [hasCooperativeListColoring_iff_exists_coloring] at hlist ⊢
  obtain ⟨cext, hcextS, hcextAdj⟩ := hlist
  have hcext_inl : ∀ v : V, ∃ j, cext (Sum.inl (eV v)) = Sum.inl j ∧ v ∈ S (eι.symm j) := fun v ↦ by
    have hmem := hcextS (Sum.inl (eV v))
    cases hc : cext (Sum.inl (eV v)) with
    | inl j =>
      rw [hc] at hmem; obtain ⟨w, hw⟩ := hmem
      by_cases hwr : w ∈ Set.range (f j)
      · simp only [φ, hwr, ↓reduceDIte, ↓reduceIte] at hw
        exact ⟨j, rfl, eV.injective (Sum.inl.inj hw) ▸ hwr.choose.2⟩
      · simp only [φ, hwr, ↓reduceDIte] at hw; cases hw
    | inr p =>
      rw [hc] at hmem; obtain ⟨w, hw⟩ := hmem
      by_cases hwr : w ∈ Set.range (f p.1) <;> (simp only [φ, hwr, ↓reduceDIte] at hw; cases hw)
  refine ⟨fun v ↦ eι.symm (hcext_inl v).choose, fun v ↦ (hcext_inl v).choose_spec.2,
    fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
  let j := eι i; have hj : eι.symm j = i := eι.symm_apply_apply i
  have hcu := (hcext_inl u.1).choose_spec.1.trans
    (congrArg Sum.inl (eι.symm.injective (hu.trans hj.symm)))
  have hcv := (hcext_inl v.1).choose_spec.1.trans
    (congrArg Sum.inl (eι.symm.injective (hv.trans hj.symm)))
  let u₀ : S (eι.symm j) := ⟨u.1, hj.symm ▸ u.2⟩; let v₀ : S (eι.symm j) := ⟨v.1, hj.symm ▸ v.2⟩
  have huv₀ : (H (eι.symm j)).Adj u₀ v₀ := by
    have hstep : ∀ {k : ι} (_ : k = i) (u' v' : S k),
        u'.1 = u.1 → v'.1 = v.1 → (H k).Adj u' v' := by
      rintro _ rfl u' v' hu' hv'; exact (Subtype.ext hu').symm ▸ (Subtype.ext hv').symm ▸ huv
    exact hstep hj u₀ v₀ rfl rfl
  have hadj := (isoExt (Sum.inl j)).map_rel_iff.mpr ((f j).map_rel_iff.mpr huv₀)
  have hvu : (isoExt (Sum.inl j) (f j u₀)).1 = Sum.inl (eV u.1) := hφ_app true j u₀
  have hvv : (isoExt (Sum.inl j) (f j v₀)).1 = Sum.inl (eV v.1) := hφ_app true j v₀
  exact hcextAdj (Sum.inl j) _ _ hadj ⟨hvu.symm ▸ hcu, hvv.symm ▸ hcv⟩
/-- Induced-subgraph specialization of hereditary closure invariance for `S i ⊆ T i`. -/
theorem hasCooperativeListColoring_induce_of_le_coopListColoringNum
    {𝒜 : GraphClass} (h𝒜 : IsGraphClass 𝒜) {d : ℕ} {V : Type} [Finite V] {ι : Type*} [Finite ι]
    {T S : ι → Set V} (hsub : ∀ i, S i ⊆ T i) {G : ∀ i, SimpleGraph (T i)}
    (hG : ∀ i, 𝒜 (G i)) (hGd : ∀ i, HasMaxDegreeLe (G i) d)
    (hdeg : ∀ v : V, coopListColoringNum 𝒜 d ≤ ({i : ι | v ∈ S i}).ncard) :
    HasCooperativeListColoring S (fun i ↦ (G i).comap (Set.inclusion (hsub i))) := by
  classical
  have := Fintype.ofFinite V
  exact hasCooperativeListColoring_of_embedding_le_coopListColoringNum h𝒜 (fun i ↦
    ⟨T i, inferInstance, G i, hG i, hGd i,
      ⟨⟨⟨Set.inclusion (hsub i), Set.inclusion_injective (hsub i)⟩, Iff.rfl⟩⟩⟩) hdeg
end Parameters

/-! ### 6. Canonical Graph Classes -/

section CanonicalClasses
variable {V W : Type*}

/-- The class of edgeless simple graphs (`G = ⊥`). -/
def edgelessClass : GraphClass := fun ⦃_⦄ G ↦ G = ⊥
lemma edgelessClass_def : edgelessClass = fun ⦃_⦄ G ↦ G = ⊥ := rfl
@[simp, grind =] lemma edgelessClass_apply {V : Type} (G : SimpleGraph V) :
    edgelessClass G ↔ G = ⊥ := Iff.rfl
theorem isGraphClass_edgelessClass : IsGraphClass edgelessClass := by
  intro _ _ G H e hG; subst hG; ext u v; simp only [bot_adj, iff_false]
  exact fun huv ↦ e.symm.map_rel_iff.mpr huv
/-- For every `d`, $\ell_{\mathrm{edgeless}}(d) = 1$. -/
theorem coopListColoringNum_edgelessClass (d : ℕ) : coopListColoringNum edgelessClass d = 1 := by
  refine le_antisymm ?_ (one_le_coopListColoringNum edgelessClass d)
  refine coopListColoringNum_le_of_bound fun V _ ι _ S G hG _ hcov ↦ ?_
  rw [hasCooperativeListColoring_iff_exists_coloring]
  have hex : ∀ v : V, ∃ i : ι, v ∈ S i := fun v ↦
    (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le Nat.zero_lt_one (hcov v))
  refine ⟨fun v ↦ (hex v).choose, fun v ↦ (hex v).choose_spec, fun i u v huv _ ↦ ?_⟩
  have hbot : G i = ⊥ := hG i; rw [hbot] at huv; exact huv
/-- For every `d`, $m_{\mathrm{edgeless}}(d) = 1$. -/
theorem coopColoringNum_edgelessClass (d : ℕ) : coopColoringNum edgelessClass d = 1 :=
  le_antisymm ((coopColoringNum_le_coopListColoringNum isGraphClass_edgelessClass d).trans
    (coopListColoringNum_edgelessClass d).le) (one_le_coopColoringNum edgelessClass d)
/-- The class $\mathcal{F}$ of forests (acyclic simple graphs). -/
def forestClass : GraphClass := fun ⦃_⦄ G ↦ G.IsAcyclic
lemma forestClass_def : forestClass = fun ⦃_⦄ G ↦ G.IsAcyclic := rfl
@[simp, grind =] lemma forestClass_apply {V : Type} (G : SimpleGraph V) :
    forestClass G ↔ G.IsAcyclic := Iff.rfl
theorem isGraphClass_forestClass : IsGraphClass forestClass :=
  fun _ _ _ _ e hG ↦ e.isAcyclic_iff.mp hG
theorem isHereditaryGraphClass_forestClass : IsHereditaryGraphClass forestClass :=
  ⟨isGraphClass_forestClass, fun _ _ s hG ↦ hG.induce s⟩
/-- A simple graph `G` is a *star forest* if every connected component of `G` induces a star. -/
def IsStarForest (G : SimpleGraph V) : Prop := ∀ c : G.ConnectedComponent, (G.induce c.supp).IsStar
lemma isStarForest_def (G : SimpleGraph V) :
    IsStarForest G = ∀ c : G.ConnectedComponent, (G.induce c.supp).IsStar := rfl
@[simp, grind =] lemma isStarForest_iff (G : SimpleGraph V) :
    IsStarForest G ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).IsStar := Iff.rfl
private lemma iso_isStar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsStar ↔ H.IsStar := by
  rw [isStar_iff_exists_center_adj_iff, isStar_iff_exists_center_adj_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e c, fun u v ↦ by
      rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, e.map_rel_iff, hc]
      simp [e.symm_apply_eq]⟩,
    fun ⟨c, hc⟩ ↦ ⟨e.symm c, fun u v ↦ by rw [← e.map_rel_iff, hc]; simp [e.eq_symm_apply]⟩⟩
private lemma isStar_of_no_edge {G : SimpleGraph V} (c : G.ConnectedComponent)
    (hno : ∀ a b : c.supp, ¬ (G.induce c.supp).Adj a b) : (G.induce c.supp).IsStar := by
  obtain ⟨x, hx⟩ := c.nonempty_supp; rw [isStar_iff_exists_center_adj_iff]
  refine ⟨⟨x, hx⟩, fun u v ↦ ?_⟩
  have huniq : ∀ y : c.supp, y = ⟨x, hx⟩ := fun y ↦ by
    obtain ⟨p⟩ := c.connected_toSimpleGraph.preconnected y ⟨x, hx⟩
    cases p with | nil => rfl | cons hadj _ => exact (hno _ _ hadj).elim
  simp only [huniq u, huniq v, ne_eq, not_true_eq_false, false_and, iff_false]; exact hno _ _
/-- Every star forest is acyclic (a forest). -/
theorem IsStarForest.isAcyclic {G : SimpleGraph V} (hG : IsStarForest G) : G.IsAcyclic := by
  intro v w hw; let c := G.connectedComponentMk v
  have hsupp : ∀ x ∈ w.support, x ∈ c.supp := fun x hx ↦
    ConnectedComponent.sound (w.reachable_of_mem_support w.start_mem_support hx).symm
  let w' := w.induce c.supp hsupp
  have hmap : w'.map (Embedding.induce c.supp).toHom = w := w.map_induce hsupp
  exact (hG c).isTree.isAcyclic w'
    { edges_nodup := List.Nodup.of_map _
        ((show w'.edges.map (Sym2.map (Embedding.induce (G := G) c.supp).toHom) = w.edges by
          rw [← Walk.edges_map, hmap]; rfl).symm ▸ hw.edges_nodup)
      ne_nil := fun hnil ↦ by rw [hnil, Walk.map_nil] at hmap; exact hw.ne_nil hmap.symm
      support_nodup := List.Nodup.of_map _
        ((show w'.support.tail.map (Embedding.induce (G := G) c.supp).toHom = w.support.tail by
          rw [List.map_tail, ← Walk.support_map, hmap]; rfl).symm ▸ hw.support_nodup) }
lemma Iso.isStarForest_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStarForest G ↔ IsStarForest H := by
  have hiso : ∀ c : G.ConnectedComponent,
      G.induce c.supp ≃g H.induce (e.connectedComponentEquiv c).supp := fun c ↦
    { toEquiv := ConnectedComponent.isoEquivSupp e c, map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  exact ⟨fun hG d ↦ let ⟨c, hc⟩ := e.connectedComponentEquiv.surjective d
      hc ▸ (iso_isStar_iff (hiso c)).mp (hG c),
    fun hH c ↦ (iso_isStar_iff (hiso c)).mpr (hH (e.connectedComponentEquiv c))⟩
lemma IsStarForest.induce {G : SimpleGraph V} (hG : IsStarForest G) (s : Set V) :
    IsStarForest (G.induce s) := by
  intro d; obtain ⟨x, hx⟩ := d.nonempty_supp; let c := G.connectedComponentMk x.1
  have hsub : ∀ y ∈ d.supp, y.1 ∈ c.supp := fun y hy ↦
    ConnectedComponent.sound ((d.reachable_of_mem_supp hx hy).map (Embedding.induce s).toHom).symm
  obtain ⟨z₀, hz₀⟩ := isStar_iff_exists_center_adj_iff.mp (hG c)
  by_cases hmem : ∃ z : d.supp, z.1.1 = z₀.1
  · obtain ⟨z, hz⟩ := hmem; rw [isStar_iff_exists_center_adj_iff]; refine ⟨z, fun u v ↦ ?_⟩
    have hiff := hz₀ ⟨u.1.1, hsub u.1 u.2⟩ ⟨v.1.1, hsub v.1 v.2⟩
    change G.Adj u.1.1 v.1.1 ↔ _
    rw [show G.Adj u.1.1 v.1.1 ↔ (G.induce c.supp).Adj ⟨u.1.1, hsub u.1 u.2⟩
      ⟨v.1.1, hsub v.1 v.2⟩ from Iff.rfl, hiff]
    simp only [ne_eq, ← hz, Subtype.ext_iff]
  · push Not at hmem
    exact isStar_of_no_edge d fun a b hab ↦
      ((hz₀ ⟨a.1.1, hsub a.1 a.2⟩ ⟨b.1.1, hsub b.1 b.2⟩).mp hab).2.elim
        (fun ha ↦ hmem a (congrArg Subtype.val ha)) (fun hb ↦ hmem b (congrArg Subtype.val hb))
lemma IsStarForest.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (hG₂ : IsStarForest G₂) :
    IsStarForest G₁ := by
  intro d; obtain ⟨x, hx⟩ := d.nonempty_supp; let c := G₂.connectedComponentMk x
  have hsub : ∀ y ∈ d.supp, y ∈ c.supp := fun y hy ↦
    ConnectedComponent.sound ((d.reachable_of_mem_supp hx hy).mono hle).symm
  obtain ⟨z₀, hz₀⟩ := isStar_iff_exists_center_adj_iff.mp (hG₂ c)
  by_cases hmem : z₀.1 ∈ d.supp
  · rw [isStar_iff_exists_center_adj_iff]
    refine ⟨⟨z₀.1, hmem⟩, fun u v ↦ ⟨fun huv ↦ ?_, fun ⟨hne, hctr⟩ ↦ ?_⟩⟩
    · exact ⟨huv.ne, ((hz₀ ⟨u.1, hsub u.1 u.2⟩ ⟨v.1, hsub v.1 v.2⟩).mp (hle huv)).2.imp
        (fun h ↦ Subtype.ext (congrArg (Subtype.val : c.supp → V) h))
        (fun h ↦ Subtype.ext (congrArg (Subtype.val : c.supp → V) h))⟩
    · have hadj_ctr : ∀ y : d.supp, y ≠ ⟨z₀.1, hmem⟩ → G₁.Adj y.1 z₀.1 := fun y hy ↦ by
        obtain ⟨p⟩ := d.connected_toSimpleGraph.preconnected y ⟨z₀.1, hmem⟩
        cases p with
        | nil => exact (hy rfl).elim
        | @cons _ w _ hadj _ =>
          rcases ((hz₀ ⟨y.1, hsub y.1 y.2⟩ ⟨w.1, hsub w.1 w.2⟩).mp (hle hadj)).2 with hyz | hwz
          · exact (hy (Subtype.ext (congrArg (Subtype.val : c.supp → V) hyz))).elim
          · exact (congrArg (Subtype.val : c.supp → V) hwz) ▸ hadj
      rcases hctr with rfl | rfl
      · exact (hadj_ctr v hne.symm).symm
      · exact hadj_ctr u hne
  · exact isStar_of_no_edge d fun a b hab ↦
      ((hz₀ ⟨a.1, hsub a.1 a.2⟩ ⟨b.1, hsub b.1 b.2⟩).mp (hle hab)).2.elim
        (fun ha ↦ hmem (congrArg (Subtype.val : c.supp → V) ha ▸ a.2))
        (fun hb ↦ hmem (congrArg (Subtype.val : c.supp → V) hb ▸ b.2))
lemma isStarForest_bot : IsStarForest (⊥ : SimpleGraph V) :=
  fun c ↦ isStar_of_no_edge c fun _ _ h ↦ h
lemma IsStar.isStarForest {G : SimpleGraph V} (hG : G.IsStar) : IsStarForest G := fun c ↦ by
  have hsupp : c.supp = Set.univ := by
    ext v; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    obtain ⟨u, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (hG.isTree.connected.preconnected v u)
  exact (iso_isStar_iff (H := G.induce c.supp)
    { toEquiv := { toFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩, invFun := Subtype.val,
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
      map_rel_iff' := Iff.rfl }).mp hG
/-- Every star forest `G` partitions into edgeless sets `A` (leaves) and `Aᶜ` (centers) where
each vertex in `A` has at most one neighbor in `Aᶜ`. -/
theorem IsStarForest.exists_edgeless_partition {G : SimpleGraph V} (hG : IsStarForest G) :
    ∃ A : Set V, G.induce A = ⊥ ∧ G.induce Aᶜ = ⊥ ∧
      ∀ v ∈ A, (G.neighborSet v ∩ Aᶜ).ncard ≤ 1 := by
  let ctr : ∀ c : G.ConnectedComponent, c.supp := fun c ↦
    (isStar_iff_exists_center_adj_iff.mp (hG c)).choose
  have hctr : ∀ (c : G.ConnectedComponent) (u v : c.supp),
      G.Adj u.1 v.1 ↔ u ≠ v ∧ (u = ctr c ∨ v = ctr c) :=
    fun c ↦ (isStar_iff_exists_center_adj_iff.mp (hG c)).choose_spec
  let B : Set V := {v : V | v = (ctr (G.connectedComponentMk v)).1}
  refine ⟨Bᶜ, ?_, ?_, ?_⟩
  · ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, bot_adj, iff_false]; intro huv
    let c := G.connectedComponentMk u
    have hvc : v ∈ c.supp := ConnectedComponent.sound huv.symm.reachable
    rcases ((hctr c ⟨u, rfl⟩ ⟨v, hvc⟩).mp huv).2 with huc | hvc'
    · exact hu (congrArg Subtype.val huc)
    · exact hv (by
        have hce : G.connectedComponentMk v = c := hvc
        change v = (ctr (G.connectedComponentMk v)).1; rw [hce]; exact congrArg Subtype.val hvc')
  · ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, bot_adj, iff_false]; intro huv
    rw [compl_compl] at hu hv; have hce := ConnectedComponent.sound huv.reachable
    exact huv.ne (hu.trans (by rw [hce]; exact hv.symm))
  · intro v _; let c := G.connectedComponentMk v
    have hsub : G.neighborSet v ∩ Bᶜᶜ ⊆ {(ctr c).1} := fun w ⟨hvw, hwB⟩ ↦ by
      rw [compl_compl] at hwB
      have hce : G.connectedComponentMk w = c := ConnectedComponent.sound hvw.symm.reachable
      exact hwB.trans (by rw [hce])
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
/-- The class $\mathcal{S}$ of star forests. -/
def starForestClass : GraphClass := fun ⦃_⦄ G ↦ IsStarForest G
lemma starForestClass_def : starForestClass = fun ⦃_⦄ G ↦ IsStarForest G := rfl
@[simp, grind =] lemma starForestClass_apply {V : Type} (G : SimpleGraph V) :
    starForestClass G ↔ IsStarForest G := Iff.rfl
theorem isGraphClass_starForestClass : IsGraphClass starForestClass :=
  fun _ _ _ _ e hG ↦ (Iso.isStarForest_iff e).mp hG
theorem isHereditaryGraphClass_starForestClass : IsHereditaryGraphClass starForestClass :=
  ⟨isGraphClass_starForestClass, fun _ _ s hG ↦ IsStarForest.induce hG s⟩
theorem starForestClass_subset_forestClass : starForestClass.Subset forestClass :=
  fun _ _ hG ↦ IsStarForest.isAcyclic hG
/-- The class of simple graphs of maximum degree at most `k`. -/
def maxDegreeLeClass (k : ℕ) : GraphClass := fun ⦃_⦄ G ↦ HasMaxDegreeLe G k
lemma maxDegreeLeClass_def (k : ℕ) : maxDegreeLeClass k = fun ⦃_⦄ G ↦ HasMaxDegreeLe G k := rfl
@[simp, grind =] lemma maxDegreeLeClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    maxDegreeLeClass k G ↔ HasMaxDegreeLe G k := Iff.rfl
theorem isGraphClass_maxDegreeLeClass (k : ℕ) : IsGraphClass (maxDegreeLeClass k) :=
  fun _ _ _ _ e hG ↦ (Iso.hasMaxDegreeLe_iff e k).mp hG
theorem coopListColoringNum_maxDegreeLeClass_le (k d : ℕ) :
    coopListColoringNum (maxDegreeLeClass k) d ≤ max 1 (2 * k) :=
  coopListColoringNum_le_of_bound fun V _ ι _ S G hG _ hcov ↦
    hasCoopListColoringBound_all_max_one_two_mul k V ι S G (fun _ ↦ trivial) hG hcov
/-- The class of simple graphs whose connected components each have `Set.encard ≤ t`. -/
def componentCardLeClass (t : ℕ) : GraphClass :=
  fun ⦃_⦄ G ↦ ∀ c : G.ConnectedComponent, c.supp.encard ≤ (t : ℕ∞)
lemma componentCardLeClass_def (t : ℕ) :
    componentCardLeClass t = fun ⦃_⦄ G ↦ ∀ c : G.ConnectedComponent, c.supp.encard ≤ (t : ℕ∞) := rfl
@[simp, grind =] lemma componentCardLeClass_apply (t : ℕ) {V : Type} (G : SimpleGraph V) :
    componentCardLeClass t G ↔ ∀ c : G.ConnectedComponent, c.supp.encard ≤ (t : ℕ∞) := Iff.rfl
lemma componentCardLeClass_iff_forall_ncard_le {V : Type} [Finite V] (t : ℕ) (G : SimpleGraph V) :
    componentCardLeClass t G ↔ ∀ c : G.ConnectedComponent, c.supp.ncard ≤ t :=
  forall_congr' fun c ↦ by rw [← (Set.toFinite c.supp).cast_ncard_eq, Nat.cast_le]
theorem isGraphClass_componentCardLeClass (t : ℕ) : IsGraphClass (componentCardLeClass t) := by
  intro _ _ G H e hG d; obtain ⟨c, rfl⟩ := e.connectedComponentEquiv.surjective d
  have hcard : (e.connectedComponentEquiv c).supp.encard = c.supp.encard := by
    rw [ConnectedComponent.encard_supp, ConnectedComponent.encard_supp]
    exact (ENat.card_congr (ConnectedComponent.isoEquivSupp e c)).symm
  exact hcard ▸ hG c
/-- Every graph with all connected components of size `≤ t` has max degree `≤ t - 1`. -/
theorem componentCardLeClass_subset_maxDegreeLeClass (t : ℕ) :
    (componentCardLeClass t).Subset (maxDegreeLeClass (t - 1)) := by
  intro V G hG v; let c := G.connectedComponentMk v
  have hfin : c.supp.Finite := Set.finite_of_encard_le_coe (hG c)
  have hnc : c.supp.ncard ≤ t := by have h1 := hG c; rwa [← hfin.cast_ncard_eq, Nat.cast_le] at h1
  have hsub : G.neighborSet v ⊆ c.supp \ {v} := fun _ hw ↦
    ⟨ConnectedComponent.sound hw.symm.reachable, fun hweq ↦ hw.ne' hweq⟩
  calc (G.neighborSet v).encard ≤ (c.supp \ {v}).encard := Set.encard_le_encard hsub
    _ = ((c.supp \ {v}).ncard : ℕ∞) := hfin.sdiff.cast_ncard_eq.symm
    _ = ((c.supp.ncard - 1 : ℕ) : ℕ∞) := by
        rw [Set.ncard_sdiff_singleton_of_mem (rfl : v ∈ c.supp)]
    _ ≤ ((t - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.sub_le_sub_right hnc 1)
/-- If `1 ≤ t`, $\ell_{\mathrm{comp}\le t}(d) < 2t$. -/
theorem coopListColoringNum_componentCardLeClass_lt {t : ℕ} (ht : 1 ≤ t) (d : ℕ) :
    coopListColoringNum (componentCardLeClass t) d < 2 * t := by
  have := (coopListColoringNum_mono_class (componentCardLeClass_subset_maxDegreeLeClass t) d).trans
    (coopListColoringNum_maxDegreeLeClass_le (t - 1) d); omega
end CanonicalClasses

/-! ### 7. Adapted Colorings -/

section AdaptedColoring
variable {V E ι : Type*}
/-- `σ : V → ι` is an *adapted coloring* of `(endpoints, φ)` if no edge has the same color as both
endpoints. -/
def IsAdaptedColoring (endpoints : E → Sym2 V) (φ : E → ι) (σ : V → ι) : Prop :=
  ∀ e : E, ∀ u v : V, endpoints e = s(u, v) → ¬ (φ e = σ u ∧ φ e = σ v)
lemma isAdaptedColoring_def (endpoints : E → Sym2 V) (φ : E → ι) (σ : V → ι) :
    IsAdaptedColoring endpoints φ σ =
      ∀ e : E, ∀ u v : V, endpoints e = s(u, v) → ¬ (φ e = σ u ∧ φ e = σ v) := rfl
@[simp, grind =] lemma isAdaptedColoring_iff (endpoints : E → Sym2 V) (φ : E → ι) (σ : V → ι) :
    IsAdaptedColoring endpoints φ σ ↔
      ∀ e : E, ∀ u v : V, endpoints e = s(u, v) → ¬ (φ e = σ u ∧ φ e = σ v) := Iff.rfl
/-- `σ : V → ι` is an *adapted coloring* of an edge-colored simple graph `(G, φ)`. -/
def IsAdaptedSimpleColoring (G : SimpleGraph V) (φ : G.edgeSet → ι) (σ : V → ι) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), ¬ (φ ⟨s(u, v), h⟩ = σ u ∧ φ ⟨s(u, v), h⟩ = σ v)
lemma isAdaptedSimpleColoring_def (G : SimpleGraph V) (φ : G.edgeSet → ι) (σ : V → ι) :
    IsAdaptedSimpleColoring G φ σ =
      ∀ ⦃u v : V⦄ (h : G.Adj u v), ¬ (φ ⟨s(u, v), h⟩ = σ u ∧ φ ⟨s(u, v), h⟩ = σ v) := rfl
@[simp, grind =] lemma isAdaptedSimpleColoring_iff (G : SimpleGraph V) (φ : G.edgeSet → ι)
    (σ : V → ι) : IsAdaptedSimpleColoring G φ σ ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), ¬ (φ ⟨s(u, v), h⟩ = σ u ∧ φ ⟨s(u, v), h⟩ = σ v) := Iff.rfl
/-- The monochromatic spanning subgraph of `(G, φ)` of color `i`. -/
def monoSubgraph (G : SimpleGraph V) (φ : G.edgeSet → ι) (i : ι) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, φ ⟨s(u, v), h⟩ = i
  symm := ⟨fun u v ⟨h, hφ⟩ ↦ ⟨h.symm, by rwa [show (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩
    from Subtype.ext Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩
lemma monoSubgraph_def (G : SimpleGraph V) (φ : G.edgeSet → ι) (i : ι) :
    monoSubgraph G φ i = ⟨fun u v ↦ ∃ h : G.Adj u v, φ ⟨s(u, v), h⟩ = i,
      (monoSubgraph G φ i).symm, (monoSubgraph G φ i).loopless⟩ := rfl
@[simp, grind =] lemma monoSubgraph_adj (G : SimpleGraph V) (φ : G.edgeSet → ι) (i : ι) (u v : V) :
    (monoSubgraph G φ i).Adj u v ↔ ∃ h : G.Adj u v, φ ⟨s(u, v), h⟩ = i := Iff.rfl
/-- The monochromatic simple subgraph of a multigraph `(endpoints, φ)` of color `i`. -/
def monoMultigraphSubgraph (endpoints : E → Sym2 V) (φ : E → ι) (i : ι) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, endpoints e = s(u, v) ∧ φ e = i
  symm := ⟨fun _ _ ⟨hne, e, hend, hφ⟩ ↦ ⟨hne.symm, e, hend.trans Sym2.eq_swap, hφ⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma monoMultigraphSubgraph_def (endpoints : E → Sym2 V) (φ : E → ι) (i : ι) :
    monoMultigraphSubgraph endpoints φ i =
      ⟨fun u v ↦ u ≠ v ∧ ∃ e : E, endpoints e = s(u, v) ∧ φ e = i,
        (monoMultigraphSubgraph endpoints φ i).symm,
        (monoMultigraphSubgraph endpoints φ i).loopless⟩ := rfl
@[simp, grind =] lemma monoMultigraphSubgraph_adj (endpoints : E → Sym2 V) (φ : E → ι) (i : ι)
    (u v : V) : (monoMultigraphSubgraph endpoints φ i).Adj u v ↔
      u ≠ v ∧ ∃ e : E, endpoints e = s(u, v) ∧ φ e = i := Iff.rfl
/-- `(G, φ)` admits an adapted coloring iff its monochromatic subgraphs admit a cooperative
coloring. -/
theorem exists_isAdaptedSimpleColoring_iff_hasCooperativeColoring (G : SimpleGraph V)
    (φ : G.edgeSet → ι) :
    (∃ σ : V → ι, IsAdaptedSimpleColoring G φ σ) ↔ HasCooperativeColoring (monoSubgraph G φ) := by
  rw [hasCooperativeColoring_iff_exists_coloring]
  exact exists_congr fun σ ↦ ⟨fun h _ _ _ ⟨huv, hφ⟩ ⟨hu, hv⟩ ↦
    h huv ⟨hφ.trans hu.symm, hφ.trans hv.symm⟩,
    fun h u v huv ⟨hu, hv⟩ ↦ h (φ ⟨s(u, v), huv⟩) u v ⟨huv, rfl⟩ ⟨hu.symm, hv.symm⟩⟩
/-- A loopless multigraph `(endpoints, φ)` admits an adapted coloring iff its monochromatic
subgraphs admit a cooperative coloring. -/
theorem exists_isAdaptedColoring_iff_hasCooperativeColoring (endpoints : E → Sym2 V)
    (hloopless : ∀ e : E, ¬ (endpoints e).IsDiag) (φ : E → ι) :
    (∃ σ : V → ι, IsAdaptedColoring endpoints φ σ) ↔
      HasCooperativeColoring (monoMultigraphSubgraph endpoints φ) := by
  rw [hasCooperativeColoring_iff_exists_coloring]
  exact exists_congr fun σ ↦ ⟨fun h _ u v ⟨_, e, hend, hφ⟩ ⟨hu, hv⟩ ↦
    h e u v hend ⟨hφ.trans hu.symm, hφ.trans hv.symm⟩, fun h e u v hend ⟨hu, hv⟩ ↦
      h (φ e) u v ⟨fun heq ↦ hloopless e (hend ▸ Sym2.mk_isDiag_iff.mpr heq), e, hend, rfl⟩
        ⟨hu.symm, hv.symm⟩⟩
/-- `G : ι → SimpleGraph V` admits a cooperative coloring iff the disjoint-union multigraph on
`Σ i : ι, (G i).edgeSet` admits an adapted coloring. -/
theorem hasCooperativeColoring_iff_exists_isAdaptedColoring_sigma (G : ι → SimpleGraph V) :
    HasCooperativeColoring G ↔
      ∃ σ : V → ι, IsAdaptedColoring (fun e : Σ i : ι, (G i).edgeSet ↦ e.2.1)
        (fun e ↦ e.1) σ := by
  have hloopless : ∀ e : Σ i : ι, (G i).edgeSet, ¬ e.2.1.IsDiag :=
    fun ⟨i, e⟩ ↦ (G i).not_isDiag_of_mem_edgeSet e.2
  rw [exists_isAdaptedColoring_iff_hasCooperativeColoring _ hloopless]
  have hEq : monoMultigraphSubgraph (fun e : Σ i : ι, (G i).edgeSet ↦ e.2.1) (fun e ↦ e.1) = G := by
    funext i; ext u v; simp only [monoMultigraphSubgraph_adj]
    refine ⟨fun ⟨_, ⟨j, ⟨e, he⟩⟩, hend, hji⟩ ↦ ?_,
      fun huv ↦ ⟨huv.ne, ⟨i, ⟨s(u, v), huv⟩⟩, rfl, rfl⟩⟩
    dsimp only at hend hji; subst hji; exact (hend ▸ he : s(u, v) ∈ (G j).edgeSet)
  rw [hEq]
end AdaptedColoring

/-! ### 8. Concrete Non-Vacuity Witness -/

section SanityWitness
/-- Concrete sanity witness: for star forests of maximum degree at most `1`,
$m_{\mathcal{S}}(1) = 2$. -/
theorem coopColoringNum_starForestClass_one : coopColoringNum starForestClass 1 = 2 := by
  refine le_antisymm
    (coopColoringNum_le_two_mul starForestClass isGraphClass_starForestClass (d := 1) le_rfl) ?_
  refine le_coopColoringNum_of_not_bound fun h1 ↦ ?_
  have hstar : (⊤ : SimpleGraph (Fin 2)).IsStar := by
    rw [isStar_iff_exists_center_adj_iff]
    exact ⟨0, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hdeg : HasMaxDegreeLe (⊤ : SimpleGraph (Fin 2)) 1 := by
    rw [hasMaxDegreeLe_iff_forall_degree_le]; intro v; fin_cases v <;> decide
  have hcc := h1 (Fin 2) (Fin 1) (fun _ ↦ ⊤) (by simp)
    (fun _ ↦ IsStar.isStarForest hstar) (fun _ ↦ hdeg)
  rw [hasCooperativeColoring_iff_exists_coloring] at hcc
  obtain ⟨c, hc⟩ := hcc
  exact hc 0 0 1 (by decide) ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
end SanityWitness

end Papers.arxiv_2204_10968
