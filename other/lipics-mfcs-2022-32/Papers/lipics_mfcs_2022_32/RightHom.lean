module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_32.Adaptive
public import Papers.lipics_mfcs_2022_32.Defs
public import Papers.lipics_mfcs_2022_32.FirstOrder
public import Papers.lipics_mfcs_2022_32.MorphismEquiv
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Combinatorics.SimpleGraph.Mycielskian

/-!
# Right Homomorphism Algorithms (Section 8)

Formalization of Section 8 of Chen, Flum, Liu, and Xun (MFCS 2022):
- **3-colorability contrast**: `C(3-col)` admits a 1-query right `hom` algorithm (via `K₃`),
  contrasting with Theorem 5.2.
- **Definition 8.1**: pairwise equivalence characterization of `HasRightHomAlgorithm`.
- **Equation (10)**: `|V(F)| < χ(G) → hom(G, F) = 0`.
- **Proposition 8.2**: for every `k ≥ 1`, the existentially FO-definable class `K(3)` of graphs
  containing a triangle cannot be decided by any `k`-adaptive right `hom` algorithm (and hence
  not by any non-adaptive right `hom` algorithm), proved via triangle-free graphs of arbitrary
  chromatic number from `PaperLib.Combinatorics.SimpleGraph.Mycielskian`.
- **Remark on FO vertex-count rigidity**: no FO sentence forces `|V(G)| = |V(H)|` on models of
  matching truth value.
- **Theorem 8.3**: every isomorphism-closed graph class with a uniform upper bound on the number
  of edges has a right `hom` algorithm (proved via active/isolated decomposition, `K_m` vs.
  `K_m ⊕g K_1` isolated-vertex separation, independent-set recoloring into `K_{m+1}`, and the
  Chaudhuri–Vardi isomorphism theorem).
- **Isolated-vertex remark**: `C(∀ x ∃ y E x y)` has no right `hom` algorithm.
- **Joint non-vacuity witnesses**: explicit non-degenerate witnesses certifying all main
  predicates and hypothesis classes on concrete finite graphs.
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph FirstOrder FirstOrder.Language

section Definition81AndContrast

/-- Contrast with Theorem 5.2 (Section 8): 3-colorability `C(3-col)` admits a 1-query right `hom`
algorithm using `K₃`. -/
theorem threeColorableClass_hasRightHomAlgorithm :
    HasRightHomAlgorithm threeColorableClass := by
  rw [hasRightHomAlgorithm_iff]
  refine ⟨1, le_refl 1, fun _ ↦ FinGraph.complete 3 (by omega), { v | 0 < v 0 }, fun G ↦ ?_⟩
  simp only [threeColorableClass_iff, Set.mem_ofPred_eq, homCount_pos_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨{ toFun := c, map_rel' := fun h ↦ c.valid h }⟩
  · rintro ⟨f⟩
    exact ⟨{ toFun := f, map_rel' := fun h ↦ f.map_rel h }⟩

end Definition81AndContrast

section Equation10AndProposition82

/-- For any finite graph `G` and `m : ℕ`, `m < χ(G)` iff `hom(G, K_m) = 0`. -/
theorem lt_chromaticNumber_iff_homCount_complete_eq_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (m : ℕ) :
    (m : ℕ∞) < G.chromaticNumber ↔ homCount G (completeGraph (Fin m)) = 0 := by
  rw [homCount_eq_zero_iff]
  have hcol : G.Colorable m ↔ Nonempty (G →g completeGraph (Fin m)) :=
    ⟨fun ⟨c⟩ ↦ ⟨{ toFun := c, map_rel' := fun h ↦ c.valid h }⟩,
     fun ⟨f⟩ ↦ ⟨{ toFun := f, map_rel' := fun h ↦ f.map_rel h }⟩⟩
  rw [← not_nonempty_iff, ← hcol, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  exact not_le.symm

/-- **Equation (10)**: if `|V(F)| < χ(G)`, then `hom(G, F) = 0`. -/
theorem homCount_eq_zero_of_card_lt_chromaticNumber {V W : Type*} [Finite V] [Fintype W]
    {G : SimpleGraph V} {F : SimpleGraph W}
    (hlt : (Fintype.card W : ℕ∞) < G.chromaticNumber) :
    homCount G F = 0 := by
  rw [homCount_eq_zero_iff]
  refine ⟨fun f ↦ ?_⟩
  have hcol : G.Colorable (Fintype.card W) :=
    ⟨{ toFun := Fintype.equivFin W ∘ f
       map_rel' := fun h ↦ (Fintype.equivFin W).injective.ne (f.map_rel h).ne }⟩
  have hle : G.chromaticNumber ≤ Fintype.card W := hcol.chromaticNumber_le
  exact not_le_of_gt hlt hle

/-- Existential FO sentence `∃ x ∃ y ∃ z (E x y ∧ E y z ∧ E x z)` defining the class `K(3)` of
graphs containing a triangle (Proposition 8.2). -/
noncomputable def hasTriangleSentence : Language.graph.Sentence :=
  (adjAtom (0 : Fin 3) 1 ⊓ adjAtom (1 : Fin 3) 2 ⊓ adjAtom (0 : Fin 3) 2).exs

/-- `hasTriangleSentence` is an existential FO sentence. -/
theorem isExistential_hasTriangleSentence : hasTriangleSentence.IsExistential := by
  unfold hasTriangleSentence
  refine BoundedFormula.IsExistential.ex (BoundedFormula.IsExistential.ex
    (BoundedFormula.IsExistential.ex (BoundedFormula.IsExistential.of_isQF ?_)))
  exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
    (BoundedFormula.IsAtomic.rel _ _).isQF).inf (BoundedFormula.IsAtomic.rel _ _).isQF

/-- `hasTriangleSentence` defines `hasTriangleClass`. -/
theorem foClass_hasTriangleSentence : hasTriangleClass = foClass hasTriangleSentence := by
  funext G
  apply propext
  let := G.graph.structure
  rw [hasTriangleClass_iff, foClass_iff]
  unfold hasTriangleSentence
  change ¬ G.graph.CliqueFree 3 ↔
    @BoundedFormula.Realize _ (Fin G.n) G.graph.structure Empty 0
      (adjAtom (0 : Fin 3) 1 ⊓ adjAtom (1 : Fin 3) 2 ⊓ adjAtom (0 : Fin 3) 2).exs default default
  rw [Subsingleton.elim (default : Empty → Fin G.n) Empty.elim,
    Subsingleton.elim (default : Fin 0 → Fin G.n) Fin.elim0]
  change _ ↔
    (adjAtom (0 : Fin 3) 1 ⊓ adjAtom (1 : Fin 3) 2 ⊓ adjAtom (0 : Fin 3) 2).exs.Realize Empty.elim
  rw [BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf]
  have hbody : ∀ xs : Fin 3 → Fin G.n,
      ((adjAtom (0 : Fin 3) 1).Realize Empty.elim xs ∧
          (adjAtom (1 : Fin 3) 2).Realize Empty.elim xs) ∧
        (adjAtom (0 : Fin 3) 2).Realize Empty.elim xs ↔
      G.graph.Adj (xs 0) (xs 1) ∧ G.graph.Adj (xs 1) (xs 2) ∧ G.graph.Adj (xs 0) (xs 2) :=
    fun _ ↦ by rw [and_assoc]; rfl
  simp only [hbody]
  classical
  constructor
  · intro hnot
    rw [SimpleGraph.CliqueFree] at hnot
    push Not at hnot
    obtain ⟨t, ht⟩ := hnot
    obtain ⟨htc, ht3⟩ := G.graph.isNClique_iff.mp ht
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (t.erase x).card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
        0 < ((t.erase x).erase y).card)
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hyt : y ∈ t := (Finset.mem_erase.mp hy).2
    have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
    have hz' := (Finset.mem_erase.mp hz).2
    have hxz : x ≠ z := (Finset.mem_erase.mp hz').1.symm
    have hzt : z ∈ t := (Finset.mem_erase.mp hz').2
    refine ⟨![x, y, z], htc hx hyt hxy, htc hyt hzt hyz, htc hx hzt hxz⟩
  · rintro ⟨xs, h01, h12, h02⟩ hcf
    let t : Finset (Fin G.n) := {xs 0, xs 1, xs 2}
    have hne01 : xs 0 ≠ xs 1 := h01.ne
    have hne12 : xs 1 ≠ xs 2 := h12.ne
    have hne02 : xs 0 ≠ xs 2 := h02.ne
    have hcard : t.card = 3 := by
      simp [t, Finset.card_insert_of_notMem, hne01, hne12, hne02]
    have hclq : G.graph.IsNClique 3 t := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, hcard⟩
      intro a ha b hb hab
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hab rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hab rfl).elim
    exact hcf t hclq

private lemma adaptiveRightHomTrace_eq_zero_of_lt_chromaticNumber (E : GraphEnumeration)
    (G : FinGraph) :
    ∀ (k : ℕ) (g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ),
      (∀ i : Fin k, ((E.enum (g i (fun _ ↦ 0))).n : ℕ∞) < G.graph.chromaticNumber) →
      adaptiveRightHomTrace E g G = fun _ ↦ 0
  | 0, _, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, g, hlt => by
    rw [adaptiveRightHomTrace_succ]
    have ih := adaptiveRightHomTrace_eq_zero_of_lt_chromaticNumber E G k
      (fun i ↦ g i.castSucc) (fun i ↦ hlt i.castSucc)
    have hlast : homCount G.graph
        (E.enum (g (Fin.last k) (adaptiveRightHomTrace E (fun i ↦ g i.castSucc) G))).graph = 0 :=
      homCount_eq_zero_of_card_lt_chromaticNumber (by
        have hF : E.enum (g (Fin.last k) (adaptiveRightHomTrace E (fun i ↦ g i.castSucc) G)) =
            E.enum (g (Fin.last k) (fun _ ↦ 0)) :=
          congrArg (fun (x : Fin k → ℕ) ↦ E.enum (g (Fin.last k) x)) ih
        rw [Fintype.card_fin, hF]
        exact hlt (Fin.last k))
    rw [hlast, ih]
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- **Proposition 8.2**: for every `k : ℕ`, the class `K(3)` of graphs containing a triangle cannot
be decided by any `k`-adaptive right `hom` algorithm. -/
theorem proposition_8_2 (E : GraphEnumeration) (k : ℕ) :
    ¬ HasAdaptiveRightHomAlgorithm E k hasTriangleClass := by
  classical
  rw [hasAdaptiveRightHomAlgorithm_iff]
  rintro ⟨_, g, X, hX⟩
  let s : ℕ := max 4 (1 + Finset.univ.sup fun i : Fin k ↦ (E.enum (g i (fun _ ↦ 0))).n)
  have hs4 : 4 ≤ s := le_max_left 4 _
  obtain ⟨m₀, G₀, hG₀cf, hG₀chi⟩ := SimpleGraph.exists_finite_cliqueFree_three_chromaticNumber_eq s
  have hm₀ : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    subst hm0
    have hcol0 : G₀.Colorable 0 := ⟨{ toFun := Fin.elim0, map_rel' := fun {a} _ ↦ Fin.elim0 a }⟩
    have hle0 : G₀.chromaticNumber ≤ 0 := hcol0.chromaticNumber_le
    rw [hG₀chi] at hle0
    have : s ≤ 0 := by exact_mod_cast hle0
    omega
  let Gfree : FinGraph := ⟨m₀, hm₀, G₀⟩
  let Gclique : FinGraph := FinGraph.complete s (by omega)
  have hchi_clique : Gclique.graph.chromaticNumber = s := by
    change (completeGraph (Fin s)).chromaticNumber = s
    simp
  have hlt_free : ∀ i : Fin k,
      ((E.enum (g i (fun _ ↦ 0))).n : ℕ∞) < Gfree.graph.chromaticNumber := fun i ↦ by
    rw [show Gfree.graph.chromaticNumber = s from hG₀chi]
    have h1 : (E.enum (g i (fun _ ↦ 0))).n < s := by
      have hsup : (E.enum (g i (fun _ ↦ 0))).n ≤
          Finset.univ.sup fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n :=
        Finset.le_sup (f := fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n) (Finset.mem_univ i)
      have : 1 + Finset.univ.sup (fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n) ≤ s :=
        le_max_right 4 _
      omega
    exact_mod_cast h1
  have hlt_clique : ∀ i : Fin k,
      ((E.enum (g i (fun _ ↦ 0))).n : ℕ∞) < Gclique.graph.chromaticNumber := fun i ↦ by
    rw [hchi_clique]
    have h1 : (E.enum (g i (fun _ ↦ 0))).n < s := by
      have hsup : (E.enum (g i (fun _ ↦ 0))).n ≤
          Finset.univ.sup fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n :=
        Finset.le_sup (f := fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n) (Finset.mem_univ i)
      have : 1 + Finset.univ.sup (fun j : Fin k ↦ (E.enum (g j (fun _ ↦ 0))).n) ≤ s :=
        le_max_right 4 _
      omega
    exact_mod_cast h1
  have htr_free := adaptiveRightHomTrace_eq_zero_of_lt_chromaticNumber E Gfree k g hlt_free
  have htr_clique := adaptiveRightHomTrace_eq_zero_of_lt_chromaticNumber E Gclique k g hlt_clique
  have hclq_mem : hasTriangleClass Gclique := by
    rw [hasTriangleClass_iff]
    intro hcf
    let v0 : Fin s := ⟨0, by omega⟩
    let v1 : Fin s := ⟨1, by omega⟩
    let v2 : Fin s := ⟨2, by omega⟩
    let t : Finset (Fin s) := {v0, v1, v2}
    have hne01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hne12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    have hne02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    have hcard : t.card = 3 := by simp [t, Finset.card_insert_of_notMem, hne01, hne12, hne02]
    exact hcf t (Gclique.graph.isNClique_iff.mpr ⟨fun a _ b _ hab ↦ hab, hcard⟩)
  have hfree_not : ¬ hasTriangleClass Gfree := by
    rw [hasTriangleClass_iff, not_not]; exact hG₀cf
  have hX0 : (fun _ : Fin k ↦ 0) ∈ X := by
    rw [← htr_clique, ← hX Gclique]; exact hclq_mem
  have hfree_mem : hasTriangleClass Gfree := by
    rw [hX Gfree, htr_free]; exact hX0
  exact hfree_not hfree_mem

/-- Non-adaptive corollary of Proposition 8.2: `K(3)` has no right `hom` algorithm. -/
theorem not_hasRightHomAlgorithm_hasTriangleClass :
    ¬ HasRightHomAlgorithm hasTriangleClass := by
  classical
  intro hR
  obtain ⟨E⟩ := nonempty_graphEnumeration
  rw [hasRightHomAlgorithm_iff] at hR
  obtain ⟨k, hk, F, X, hX⟩ := hR
  apply proposition_8_2 E k
  rw [hasAdaptiveRightHomAlgorithm_iff]
  let idxOf (K : FinGraph) : ℕ := (E.iso_unique K).exists.choose
  have hidxOf : ∀ K : FinGraph, (E.enum (idxOf K)).Iso K :=
    fun K ↦ (E.iso_unique K).exists.choose_spec
  let g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ := fun i _ ↦ idxOf (F i)
  refine ⟨hk, g, X, fun G ↦ ?_⟩
  rw [hX G]
  have htrace : adaptiveRightHomTrace E g G = fun i ↦ homCount G.graph (F i).graph := by
    suffices ∀ (m : ℕ) (g' : ∀ i : Fin m, (Fin i.val → ℕ) → ℕ) (F' : Fin m → FinGraph),
        (∀ i : Fin m, ∀ prev, (E.enum (g' i prev)).Iso (F' i)) →
        adaptiveRightHomTrace E g' G = fun i ↦ homCount G.graph (F' i).graph from
      this k g F fun i _ ↦ hidxOf (F i)
    intro m
    induction m with
    | zero => intro _ _ _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro g' F' h'
      rw [adaptiveRightHomTrace_succ,
        ih (fun i ↦ g' i.castSucc) (fun i ↦ F' i.castSucc) (fun i ↦ h' i.castSucc)]
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        obtain ⟨e⟩ := FinGraph.iso_iff.mp (h' (Fin.last m) _)
        exact homCount_congr Iso.refl e
      · rw [Fin.snoc_castSucc]
  rw [htrace]

/-- **Section 8 remark (line 444)**: no FO sentence `φ` (indeed no graph predicate) satisfies
`(G ⊨ φ ↔ H ⊨ φ) → |V(G)| = |V(H)|` for all finite nonempty graphs `G, H`. -/
theorem not_exists_foSentence_forces_card_eq :
    ¬ ∃ φ : Language.graph.Sentence,
      ∀ G H : FinGraph, (foClass φ G ↔ foClass φ H) → G.n = H.n := by
  rintro ⟨φ, hφ⟩
  let G₁ := FinGraph.complete 1 Nat.zero_lt_one
  let G₂ := FinGraph.complete 2 (by omega)
  let G₃ := FinGraph.complete 3 (by omega)
  by_cases h1 : foClass φ G₁
  · by_cases h2 : foClass φ G₂
    · have := hφ G₁ G₂ (iff_of_true h1 h2); change 1 = 2 at this; omega
    · by_cases h3 : foClass φ G₃
      · have := hφ G₁ G₃ (iff_of_true h1 h3); change 1 = 3 at this; omega
      · have := hφ G₂ G₃ (iff_of_false h2 h3); change 2 = 3 at this; omega
  · by_cases h2 : foClass φ G₂
    · by_cases h3 : foClass φ G₃
      · have := hφ G₂ G₃ (iff_of_true h2 h3); change 2 = 3 at this; omega
      · have := hφ G₁ G₃ (iff_of_false h1 h3); change 1 = 3 at this; omega
    · have := hφ G₁ G₂ (iff_of_false h1 h2); change 1 = 2 at this; omega

end Equation10AndProposition82

section Theorem83BoundedEdges

/-- Number of isolated vertices in a finite graph `G`. -/
private noncomputable def isoVertCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ G.IsIsolated v).card

/-- Instance-independent bridge between `Fintype.card { a // p a }` and
`(Finset.univ.filter p).card`. -/
private lemma card_subtype_eq_filter_card {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [Fintype { a : α // p a }] :
    Fintype.card { a : α // p a } = (Finset.univ.filter p).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Factoring `homCount G F` into the active (non-isolated) induced subgraph and isolated vertices:
`hom(G, F) = hom(G_act, F) * |V(F)|^{isoVertCount G}`. -/
private lemma homCount_eq_active_mul_pow_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    homCount G F =
      homCount (G.induce { v : V | ¬ G.IsIsolated v }) F *
        (Fintype.card W) ^ isoVertCount G := by
  classical
  let Act := { v : V // ¬ G.IsIsolated v }
  let IsoV := { v : V // G.IsIsolated v }
  have e : (G →g F) ≃ ((G.induce { v : V | ¬ G.IsIsolated v } →g F) × (IsoV → W)) :=
    { toFun := fun f ↦
        ({ toFun := fun v ↦ f v.1, map_rel' := fun h ↦ f.map_rel h }, fun v ↦ f v.1)
      invFun := fun ⟨fA, fI⟩ ↦
        { toFun := fun v ↦ if h : G.IsIsolated v then fI ⟨v, h⟩ else fA ⟨v, h⟩
          map_rel' := by
            intro u v huv
            have hu : ¬ G.IsIsolated u := fun h ↦ h v huv
            have hv : ¬ G.IsIsolated v := fun h ↦ h u huv.symm
            simp only [hu, hv, ↓reduceDIte]
            exact fA.map_rel huv }
      left_inv := fun f ↦ by
        ext v
        change (if _ : G.IsIsolated v then f v else f v) = f v
        split_ifs <;> rfl
      right_inv := fun ⟨fA, fI⟩ ↦ by
        apply Prod.ext
        · ext ⟨v, hv⟩
          have hv' : ¬ G.IsIsolated v := hv
          change (if h : G.IsIsolated v then fI ⟨v, h⟩ else fA ⟨v, h⟩) = fA ⟨v, hv⟩
          simp only [hv', ↓reduceDIte]
        · funext ⟨v, hv⟩
          change (if h : G.IsIsolated v then fI ⟨v, h⟩ else fA ⟨v, h⟩) = fI ⟨v, hv⟩
          simp only [hv, ↓reduceDIte] }
  rw [homCount_eq_card_hom, homCount_eq_card_hom, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := IsoV → W), Fintype.card_fun]
  congr 2
  unfold isoVertCount
  exact card_subtype_eq_filter_card G.IsIsolated

/-- For a graph `G_act` with no isolated vertices, adding an isolated vertex to the target does not
change the homomorphism count: `hom(G_act, F ⊕g K₁) = hom(G_act, F)`. -/
private lemma homCount_sum_unit_eq_of_noIsolated {V W : Type*}
    (G : SimpleGraph V) (hG : ∀ v : V, ¬ G.IsIsolated v) (F : SimpleGraph W) :
    homCount G (F ⊕g (⊥ : SimpleGraph Unit)) = homCount G F := by
  have hnotInr : ∀ (f : G →g (F ⊕g (⊥ : SimpleGraph Unit))) (v : V), ∃ w : W, f v = Sum.inl w :=
    fun f v ↦ by
      cases hfv : f v with
      | inl w => exact ⟨w, rfl⟩
      | inr u =>
        exfalso
        have hex : ∃ v', G.Adj v v' := by
          have h := hG v
          rw [SimpleGraph.IsIsolated] at h
          push Not at h
          exact h
        obtain ⟨v', hvv'⟩ := hex
        have hadj := f.map_rel hvv'
        rw [hfv] at hadj
        cases hfv' : f v' with
        | inl _ => simp [hfv'] at hadj
        | inr _ => simp [hfv'] at hadj
  have e : (G →g (F ⊕g (⊥ : SimpleGraph Unit))) ≃ (G →g F) :=
    { toFun := fun f ↦
        { toFun := fun v ↦ (hnotInr f v).choose
          map_rel' := by
            intro a b hab
            have ha := (hnotInr f a).choose_spec
            have hb := (hnotInr f b).choose_spec
            have hadj := f.map_rel hab
            rw [ha, hb] at hadj
            exact hadj }
      invFun := fun g ↦
        { toFun := fun v ↦ Sum.inl (g v)
          map_rel' := fun h ↦ g.map_rel h }
      left_inv := fun f ↦ by
        ext v
        exact (hnotInr f v).choose_spec.symm
      right_inv := fun g ↦ by
        ext v
        exact (Sum.inl.inj
          (hnotInr ⟨fun v ↦ Sum.inl (g v), fun h ↦ g.map_rel h⟩ v).choose_spec).symm }
  rw [homCount_eq_card_hom, homCount_eq_card_hom, Nat.card_congr e]

/-- Number of non-isolated vertices of `G` is at most `2 * |E(G)|`. -/
private lemma card_nonIsolated_le_twice_edgeCount (G : FinGraph) :
    Nat.card { v : Fin G.n // ¬ G.graph.IsIsolated v } ≤ 2 * G.edgeCount := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hsum : ∑ v : Fin G.n, G.graph.degree v = 2 * G.graph.edgeFinset.card :=
    G.graph.sum_degrees_eq_twice_card_edges
  have hedge : G.graph.edgeFinset.card = G.edgeCount := by
    rw [FinGraph.edgeCount_eq_card_edgeSet, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hedge] at hsum
  have hle : (Finset.univ.filter fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v).card ≤
      ∑ v : Fin G.n, G.graph.degree v := by
    calc (Finset.univ.filter fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v).card
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v),
            G.graph.degree v := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hnot := (Finset.mem_filter.mp hv).2
          rw [SimpleGraph.IsIsolated] at hnot
          push Not at hnot
          obtain ⟨w, hvw⟩ := hnot
          rw [← G.graph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.graph.mem_neighborFinset v w).mpr hvw⟩
      _ ≤ ∑ v : Fin G.n, G.graph.degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard_eq : Fintype.card { v : Fin G.n // ¬ G.graph.IsIsolated v } =
      (Finset.univ.filter fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v).card :=
    card_subtype_eq_filter_card (fun v : Fin G.n ↦ ¬ G.graph.IsIsolated v)
  omega

/-- If `H` is `m`-colorable (`1 ≤ m`), then `|V(H)| ≤ m * hom(H, K_{m+1})`. -/
private lemma card_le_mul_homCount_complete_succ {V : Type*} [Fintype V]
    {H : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hcol : H.Colorable m) :
    Fintype.card V ≤ m * homCount H (completeGraph (Fin (m + 1))) := by
  classical
  obtain ⟨c⟩ := hcol
  -- Pigeonhole: some color class `I = c⁻¹(c₀)` satisfies `|V| ≤ m * |I|`.
  have hsum : ∑ a : Fin m, (Finset.univ.filter fun v : V ↦ c v = a).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hex : ∃ a : Fin m, Fintype.card V ≤ m * (Finset.univ.filter fun v : V ↦ c v = a).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a : Fin m, m * (Finset.univ.filter fun v : V ↦ c v = a).card <
        ∑ _a : Fin m, Fintype.card V :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun a _ ↦ hall a)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨a₀, ha₀⟩ := hex
  let I : Finset V := Finset.univ.filter fun v : V ↦ c v = a₀
  -- Every subset `S ⊆ I` yields a distinct homomorphism `H →g K_{m+1}` by recoloring `S` to `m`.
  let recolor : Finset I → (H →g completeGraph (Fin (m + 1))) := fun S ↦
    { toFun := fun v ↦
        if h : v ∈ I then
          if ⟨v, h⟩ ∈ S then Fin.last m else (c v).castSucc
        else (c v).castSucc
      map_rel' := by
        intro u v huv
        have hcne : c u ≠ c v := c.valid huv
        have hnotboth : ¬ (u ∈ I ∧ v ∈ I) := by
          rintro ⟨hu, hv⟩
          exact hcne ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        split_ifs with hu hSu hv hSv hv hSv
        · exact False.elim (hnotboth ⟨hu, hv⟩)
        · exact (Fin.castSucc_ne_last (c v)).symm
        · exact (Fin.castSucc_ne_last (c v)).symm
        · exact (Fin.castSucc_ne_last (c u))
        · exact Fin.castSucc_injective m |>.ne hcne
        · exact Fin.castSucc_injective m |>.ne hcne
        · exact Fin.castSucc_ne_last (c u)
        · exact Fin.castSucc_injective m |>.ne hcne
        · exact Fin.castSucc_injective m |>.ne hcne }
  have hinj : Function.Injective recolor := by
    intro S₁ S₂ h12
    ext ⟨v, hv⟩
    have hv' := congrFun (congrArg DFunLike.coe h12) v
    change (if h : v ∈ I then if ⟨v, h⟩ ∈ S₁ then Fin.last m else (c v).castSucc
      else (c v).castSucc) = (if h : v ∈ I then if ⟨v, h⟩ ∈ S₂ then Fin.last m else (c v).castSucc
      else (c v).castSucc) at hv'
    simp only [hv, ↓reduceDIte] at hv'
    by_cases h1 : ⟨v, hv⟩ ∈ S₁ <;> by_cases h2 : ⟨v, hv⟩ ∈ S₂
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hv'
      exact False.elim ((Fin.castSucc_ne_last (c v)).symm hv')
    · simp only [h1, h2, ↓reduceIte] at hv'
      exact False.elim ((Fin.castSucc_ne_last (c v)) hv')
    · exact iff_of_false h1 h2
  have hpow : 2 ^ I.card ≤ homCount H (completeGraph (Fin (m + 1))) := by
    rw [homCount_eq_card_hom, Nat.card_eq_fintype_card]
    have h1 := Fintype.card_le_of_injective recolor hinj
    simpa [Fintype.card_finset, Fintype.card_coe] using h1
  have hI_le : I.card ≤ homCount H (completeGraph (Fin (m + 1))) :=
    le_trans (le_of_lt Nat.lt_two_pow_self) hpow
  exact le_trans ha₀ (Nat.mul_le_mul_left m hI_le)

private lemma eq_of_pow_mul_eq_pow_mul {m a b : ℕ} (hm : 1 ≤ m)
    (heq : (m + 1) ^ a * m ^ b = (m + 1) ^ b * m ^ a) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hdiff : b = a + (b - a) := by omega
    rw [hdiff, pow_add, pow_add] at heq
    have hrearr : ((m + 1) ^ a * m ^ a) * m ^ (b - a) =
        ((m + 1) ^ a * m ^ a) * (m + 1) ^ (b - a) := by linarith
    have hpos : 0 < (m + 1) ^ a * m ^ a := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm)
    have hpow := Nat.eq_of_mul_eq_mul_left hpos hrearr
    have hltpow : m ^ (b - a) < (m + 1) ^ (b - a) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    omega
  · rfl
  · exfalso
    have hdiff : a = b + (a - b) := by omega
    rw [hdiff, pow_add, pow_add] at heq
    have hrearr : ((m + 1) ^ b * m ^ b) * (m + 1) ^ (a - b) =
        ((m + 1) ^ b * m ^ b) * m ^ (a - b) := by linarith
    have hpos : 0 < (m + 1) ^ b * m ^ b := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm)
    have hpow := Nat.eq_of_mul_eq_mul_left hpos hrearr
    have hltpow : m ^ (a - b) < (m + 1) ^ (a - b) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    omega

/-- **Theorem 8.3**: every isomorphism-closed graph class `C` whose members have a uniformly
bounded number of edges has a right `hom` algorithm. -/
theorem theorem_8_3 {C : FinGraph → Prop} (hC : IsIsoClosed C)
    (hbd : ∃ M : ℕ, ∀ G : FinGraph, C G → G.edgeCount ≤ M) :
    HasRightHomAlgorithm C := by
  classical
  obtain ⟨M, hM⟩ := hbd
  let m : ℕ := 2 * M + 1
  have hm1 : 1 ≤ m := by omega
  let B : ℕ := max 2 (max (2 * M) (m * (m + 1) ^ (2 * M)))
  have hB2 : 2 ≤ B := le_max_left 2 _
  let Km : FinGraph := FinGraph.complete m hm1
  let KmPlus1 : FinGraph := FinGraph.complete (m + 1) (by omega)
  let KmAndIso : FinGraph := Km.disjUnion (FinGraph.complete 1 Nat.zero_lt_one)
  let Fset : Finset FinGraph := insert Km (insert KmPlus1 (insert KmAndIso (allFinGraphsLe B)))
  have hFne : Fset.Nonempty := ⟨Km, Finset.mem_insert_self _ _⟩
  let eF := Fset.equivFin
  rw [hasRightHomAlgorithm_iff_pairwise]
  refine ⟨Fset.card, Fset.card_pos.mpr hFne, fun i ↦ (eF.symm i).1, fun G H heq ↦ ?_⟩
  have hEqMem : ∀ F ∈ Fset, homCount G.graph F.graph = homCount H.graph F.graph := fun F hF ↦ by
    have h1 := heq (eF ⟨F, hF⟩)
    dsimp only at h1
    rwa [Equiv.symm_apply_apply] at h1
  have hK1mem : FinGraph.complete 1 Nat.zero_lt_one ∈ Fset :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_allFinGraphsLe.mpr (by change 1 ≤ B; omega))))
  have hK2mem : FinGraph.complete 2 (by omega) ∈ Fset :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_allFinGraphsLe.mpr (by change 2 ≤ B; omega))))
  have hKmMem : Km ∈ Fset := Finset.mem_insert_self _ _
  have hKm1Mem : KmPlus1 ∈ Fset := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hKmIsoMem : KmAndIso ∈ Fset :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  -- Symmetry: it suffices to show `C G → G.Iso H` whenever `G, H` agree on `Fset`.
  have hdir : ∀ X Y : FinGraph, C X →
      (∀ F ∈ Fset, homCount X.graph F.graph = homCount Y.graph F.graph) → X.Iso Y := by
    intro X Y hCX hXY
    have hXedge : X.edgeCount ≤ M := hM X hCX
    by_cases hXnoEdge : X.edgeCount = 0
    · -- `X` is edgeless: `hom(X, K₁) = 1 = hom(Y, K₁)` forces `Y` edgeless; `K₂` gives `|X|=|Y|`.
      have hXbot : X.graph = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv
        rw [FinGraph.edgeCount_eq_card_edgeSet] at hXnoEdge
        have hpos : 0 < Nat.card X.graph.edgeSet :=
          Nat.card_pos_iff.mpr ⟨⟨⟨s(u, v), huv⟩⟩, inferInstance⟩
        omega
      have hhomK1 : homCount X.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 1 := by
        rw [hXbot, homCount_congr Iso.refl (FinGraph.isoComplete 1 Nat.zero_lt_one)]
        have e1 : ((⊥ : SimpleGraph (Fin X.n)) →g completeGraph (Fin 1)) ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ { toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim h }
            left_inv := fun f ↦ DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ rfl }
        rw [homCount_eq_card_hom, Nat.card_congr e1, Nat.card_unique]
      have hYpos : 0 < homCount Y.graph (FinGraph.complete 1 Nat.zero_lt_one).graph := by
        rw [← hXY _ hK1mem, hhomK1]; exact Nat.zero_lt_one
      obtain ⟨fY⟩ := homCount_pos_iff.mp hYpos
      have hYbot : Y.graph = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv
        exact (fY.map_rel huv) (Subsingleton.elim _ _)
      have hcardBot : ∀ Z : FinGraph, Z.graph = ⊥ →
          homCount Z.graph (FinGraph.complete 2 (by omega)).graph = 2 ^ Z.n := fun Z hZ ↦ by
        rw [hZ, homCount_congr Iso.refl (FinGraph.isoComplete 2 (by omega))]
        have e2 : ((⊥ : SimpleGraph (Fin Z.n)) →g completeGraph (Fin 2)) ≃ (Fin Z.n → Fin 2) :=
          { toFun := fun f ↦ f
            invFun := fun f ↦ { toFun := f, map_rel' := fun h ↦ False.elim h }
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [homCount_eq_card_hom, Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      have hpowEq : 2 ^ X.n = 2 ^ Y.n := by
        rw [← hcardBot X hXbot, ← hcardBot Y hYbot]
        exact hXY _ hK2mem
      have hXYn : X.n = Y.n := Nat.pow_right_injective (by omega : 2 ≤ 2) hpowEq
      rw [FinGraph.iso_iff]
      refine ⟨{ toEquiv := Fintype.equivFinOfCardEq (by simp [hXYn])
                map_rel_iff' := by intro a b; simp [hXbot, hYbot] }⟩
    · -- `X` has an edge: both `Act(X)` and `Act(Y)` are nonempty.
      have hXposE : 0 < X.edgeCount := Nat.pos_of_ne_zero hXnoEdge
      have hX0K1 : homCount X.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 := by
        rw [homCount_eq_zero_iff]
        refine ⟨fun f ↦ ?_⟩
        rw [FinGraph.edgeCount_eq_card_edgeSet] at hXposE
        obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hXposE).1
        induction e using Sym2.ind with
        | _ u v => exact (f.map_rel he) (Subsingleton.elim _ _)
      have hY0K1 : homCount Y.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 :=
        (hXY _ hK1mem).symm.trans hX0K1
      have hYhasEdge : ∃ u v : Fin Y.n, Y.graph.Adj u v := by
        by_contra hno
        push Not at hno
        have hY1 : 0 < homCount Y.graph (FinGraph.complete 1 Nat.zero_lt_one).graph :=
          homCount_pos_iff.mpr
            ⟨{ toFun := fun _ ↦ ⟨0, (FinGraph.complete 1 Nat.zero_lt_one).hn⟩
               map_rel' := fun {u v} h ↦ False.elim (hno u v h) }⟩
        omega
      let Xact := X.graph.induce { v : Fin X.n | ¬ X.graph.IsIsolated v }
      let Yact := Y.graph.induce { v : Fin Y.n | ¬ Y.graph.IsIsolated v }
      have hXact_ne : Nonempty { v : Fin X.n // ¬ X.graph.IsIsolated v } := by
        rw [FinGraph.edgeCount_eq_card_edgeSet] at hXposE
        obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hXposE).1
        induction e using Sym2.ind with
        | _ u v => exact ⟨⟨u, fun h ↦ h v he⟩⟩
      have hYact_ne : Nonempty { v : Fin Y.n // ¬ Y.graph.IsIsolated v } := by
        obtain ⟨u, v, huv⟩ := hYhasEdge
        exact ⟨⟨u, fun h ↦ h v huv⟩⟩
      have hXact_noIso : ∀ v : { v : Fin X.n // ¬ X.graph.IsIsolated v }, ¬ Xact.IsIsolated v := by
        rintro ⟨v, hv⟩ hiso
        apply hv
        intro w hvw
        have hw : ¬ X.graph.IsIsolated w := fun h ↦ h v hvw.symm
        exact hiso ⟨w, hw⟩ hvw
      have hYact_noIso : ∀ v : { v : Fin Y.n // ¬ Y.graph.IsIsolated v }, ¬ Yact.IsIsolated v := by
        rintro ⟨v, hv⟩ hiso
        apply hv
        intro w hvw
        have hw : ¬ Y.graph.IsIsolated w := fun h ↦ h v hvw.symm
        exact hiso ⟨w, hw⟩ hvw
      have hXact_card : Fintype.card { v : Fin X.n // ¬ X.graph.IsIsolated v } ≤ 2 * M := by
        rw [← Nat.card_eq_fintype_card]
        exact le_trans (card_nonIsolated_le_twice_edgeCount X) (by omega)
      have hXact_Km_pos : 0 < homCount Xact Km.graph := by
        rw [homCount_pos_iff]
        let emb := (Fintype.equivFin _).toEmbedding.trans
          (Fin.castLEEmb (by omega : Fintype.card { v : Fin X.n // ¬ X.graph.IsIsolated v } ≤ m))
        exact ⟨{ toFun := emb, map_rel' := fun h ↦ emb.injective.ne h.ne }⟩
      have hX_Km := homCount_eq_active_mul_pow_iso X.graph Km.graph
      have hY_Km := homCount_eq_active_mul_pow_iso Y.graph Km.graph
      rw [Fintype.card_fin] at hX_Km hY_Km
      have hYact_Km_pos : 0 < homCount Yact Km.graph := by
        have hpos : 0 < homCount Y.graph Km.graph := by
          rw [← hXY _ hKmMem, hX_Km]
          exact Nat.mul_pos hXact_Km_pos (Nat.pow_pos hm1)
        rw [hY_Km] at hpos
        exact Nat.pos_of_mul_pos_right hpos
      -- Compare `Km` and `Km ⊕g K₁` to deduce `isoVertCount X.graph = isoVertCount Y.graph`.
      have hIsoKmAnd : KmAndIso.graph ≃g Km.graph ⊕g (⊥ : SimpleGraph Unit) := by
        refine (FinGraph.isoDisjUnion _ _).trans (Iso.sumCongr Iso.refl ?_)
        refine
          { toEquiv :=
              { toFun := fun _ ↦ ()
                invFun := fun _ ↦ ⟨0, (FinGraph.complete 1 Nat.zero_lt_one).hn⟩
                left_inv := fun x ↦ Fin.ext (by have : x.val < 1 := x.isLt; change 0 = x.val; omega)
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := by
              intro a b
              have ha : a.val < 1 := a.isLt
              have hb : b.val < 1 := b.isLt
              have hab : a = b := Fin.ext (by omega)
              subst hab
              simp }
      have hX_KmIso : homCount X.graph KmAndIso.graph =
          homCount Xact Km.graph * (m + 1) ^ isoVertCount X.graph := by
        rw [homCount_eq_active_mul_pow_iso X.graph KmAndIso.graph,
          homCount_congr Iso.refl hIsoKmAnd,
          homCount_sum_unit_eq_of_noIsolated Xact hXact_noIso Km.graph]
        have hcard : Fintype.card (Fin KmAndIso.n) = m + 1 := by
          rw [Fintype.card_fin]; rfl
        rw [hcard]
      have hY_KmIso : homCount Y.graph KmAndIso.graph =
          homCount Yact Km.graph * (m + 1) ^ isoVertCount Y.graph := by
        rw [homCount_eq_active_mul_pow_iso Y.graph KmAndIso.graph,
          homCount_congr Iso.refl hIsoKmAnd,
          homCount_sum_unit_eq_of_noIsolated Yact hYact_noIso Km.graph]
        have hcard : Fintype.card (Fin KmAndIso.n) = m + 1 := by
          rw [Fintype.card_fin]; rfl
        rw [hcard]
      have hEqKm : homCount Xact Km.graph * m ^ isoVertCount X.graph =
          homCount Yact Km.graph * m ^ isoVertCount Y.graph := by
        change homCount Xact Km.graph * Km.n ^ isoVertCount X.graph =
          homCount Yact Km.graph * Km.n ^ isoVertCount Y.graph
        rw [← hX_Km, ← hY_Km]; exact hXY _ hKmMem
      have hEqKmIso : homCount Xact Km.graph * (m + 1) ^ isoVertCount X.graph =
          homCount Yact Km.graph * (m + 1) ^ isoVertCount Y.graph := by
        rw [← hX_KmIso, ← hY_KmIso]; exact hXY _ hKmIsoMem
      have hIsoEq : isoVertCount X.graph = isoVertCount Y.graph := by
        have hcross : (homCount Xact Km.graph * homCount Yact Km.graph) *
            ((m + 1) ^ isoVertCount X.graph * m ^ isoVertCount Y.graph) =
          (homCount Xact Km.graph * homCount Yact Km.graph) *
            ((m + 1) ^ isoVertCount Y.graph * m ^ isoVertCount X.graph) := by
          calc (homCount Xact Km.graph * homCount Yact Km.graph) *
                ((m + 1) ^ isoVertCount X.graph * m ^ isoVertCount Y.graph)
              = (homCount Xact Km.graph * (m + 1) ^ isoVertCount X.graph) *
                  (homCount Yact Km.graph * m ^ isoVertCount Y.graph) := by ring
            _ = (homCount Yact Km.graph * (m + 1) ^ isoVertCount Y.graph) *
                  (homCount Xact Km.graph * m ^ isoVertCount X.graph) := by
                rw [hEqKmIso, hEqKm]
            _ = (homCount Xact Km.graph * homCount Yact Km.graph) *
                  ((m + 1) ^ isoVertCount Y.graph * m ^ isoVertCount X.graph) := by ring
        have hpow := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hXact_Km_pos hYact_Km_pos) hcross
        exact eq_of_pow_mul_eq_pow_mul hm1 hpow
      -- Bound `|Act(Y)| ≤ B` using `m`-colorability of `Yact` and `hom(·, K_{m+1})`.
      have hYact_col : Yact.Colorable m := by
        obtain ⟨f⟩ := homCount_pos_iff.mp hYact_Km_pos
        exact ⟨{ toFun := f, map_rel' := fun h ↦ f.map_rel h }⟩
      have hEqKm1_act : homCount Xact KmPlus1.graph = homCount Yact KmPlus1.graph := by
        have h1 := hXY _ hKm1Mem
        rw [homCount_eq_active_mul_pow_iso X.graph KmPlus1.graph,
          homCount_eq_active_mul_pow_iso Y.graph KmPlus1.graph, Fintype.card_fin, hIsoEq] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by change 0 < m + 1; omega)) h1
      have hYact_card : Fintype.card { v : Fin Y.n // ¬ Y.graph.IsIsolated v } ≤ B := by
        have h1 := card_le_mul_homCount_complete_succ hm1 hYact_col
        have h2 : homCount Yact KmPlus1.graph ≤ (m + 1) ^ (2 * M) := by
          rw [← hEqKm1_act]
          calc homCount Xact KmPlus1.graph
              ≤ (Fintype.card (Fin KmPlus1.n)) ^
                  Fintype.card { v : Fin X.n // ¬ X.graph.IsIsolated v } :=
                homCount_le_card_pow Xact KmPlus1.graph
            _ = (m + 1) ^ Fintype.card { v : Fin X.n // ¬ X.graph.IsIsolated v } := by
                rw [Fintype.card_fin]; rfl
            _ ≤ (m + 1) ^ (2 * M) := Nat.pow_le_pow_right (by omega) hXact_card
        exact le_trans h1 (le_trans (Nat.mul_le_mul_left m h2)
          (le_trans (le_max_right _ _) (le_max_right 2 _)))
      have hXact_B : Fintype.card { v : Fin X.n // ¬ X.graph.IsIsolated v } ≤ B :=
        le_trans hXact_card (le_trans (le_max_left _ _) (le_max_right 2 _))
      -- Apply Chaudhuri–Vardi to `Xact` and `Yact`.
      have hactIso : Nonempty (Xact ≃g Yact) := by
        have : Nonempty { v : Fin X.n // ¬ X.graph.IsIsolated v } := hXact_ne
        have : Nonempty { v : Fin Y.n // ¬ Y.graph.IsIsolated v } := hYact_ne
        refine chaudhuri_vardi_isomorphism_theorem (G := Xact) (H := Yact) fun F hFn ↦ ?_
        have hFB : F.n ≤ B := le_trans hFn (max_le hXact_B hYact_card)
        have hFmem : F ∈ Fset :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (mem_allFinGraphsLe.mpr hFB)))
        have h1 := hXY F hFmem
        rw [homCount_eq_active_mul_pow_iso X.graph F.graph,
          homCount_eq_active_mul_pow_iso Y.graph F.graph, Fintype.card_fin, hIsoEq] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos F.hn) h1
      obtain ⟨eAct⟩ := hactIso
      -- Combine `eAct : Xact ≃g Yact` with a bijection on the isolated vertices.
      have hIsoCard : Fintype.card { v : Fin X.n // X.graph.IsIsolated v } =
          Fintype.card { v : Fin Y.n // Y.graph.IsIsolated v } := by
        have hcard : ∀ Z : FinGraph, Fintype.card { v : Fin Z.n // Z.graph.IsIsolated v } =
            isoVertCount Z.graph := fun Z ↦ by
          unfold isoVertCount
          exact card_subtype_eq_filter_card Z.graph.IsIsolated
        rw [hcard X, hcard Y, hIsoEq]
      let eIsoV : { v : Fin X.n // X.graph.IsIsolated v } ≃
          { v : Fin Y.n // Y.graph.IsIsolated v } := Fintype.equivOfCardEq hIsoCard
      let splitZ (Z : FinGraph) : Fin Z.n ≃
          { v : Fin Z.n // ¬ Z.graph.IsIsolated v } ⊕ { v : Fin Z.n // Z.graph.IsIsolated v } :=
        { toFun := fun v ↦ if h : Z.graph.IsIsolated v then Sum.inr ⟨v, h⟩ else Sum.inl ⟨v, h⟩
          invFun := fun s ↦ match s with | Sum.inl a => a.1 | Sum.inr b => b.1
          left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
          right_inv := fun s ↦ by
            cases s with
            | inl a => dsimp only; simp only [a.2, ↓reduceDIte]
            | inr b => dsimp only; simp only [b.2, ↓reduceDIte] }
      let splitX := splitZ X
      let splitY := splitZ Y
      let eqv : Fin X.n ≃ Fin Y.n :=
        splitX.trans ((Equiv.sumCongr eAct.toEquiv eIsoV).trans splitY.symm)
      rw [FinGraph.iso_iff]
      refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
      intro u v
      have hsplitX_val : ∀ x : Fin X.n,
          match splitX x with
          | Sum.inl a => a.1 = x
          | Sum.inr b => b.1 = x := fun x ↦ by
        have h := splitX.symm_apply_apply x
        cases hs : splitX x with
        | inl a => rw [hs] at h; exact h
        | inr b => rw [hs] at h; exact h
      have hsplitY_inl : ∀ a : { w : Fin Y.n // ¬ Y.graph.IsIsolated w },
          splitY.symm (Sum.inl a) = a.1 := fun _ ↦ rfl
      have hsplitY_inr : ∀ b : { w : Fin Y.n // Y.graph.IsIsolated w },
          splitY.symm (Sum.inr b) = b.1 := fun _ ↦ rfl
      change Y.graph.Adj (eqv u) (eqv v) ↔ X.graph.Adj u v
      simp only [eqv, Equiv.trans_apply, Equiv.sumCongr_apply]
      cases hu : splitX u with
      | inl au =>
        have hau : au.1 = u := by have := hsplitX_val u; rw [hu] at this; exact this
        cases hv : splitX v with
        | inl av =>
          have hav : av.1 = v := by have := hsplitX_val v; rw [hv] at this; exact this
          simp only [Sum.map_inl, hsplitY_inl]
          have hrel := eAct.map_rel_iff (a := au) (b := av)
          simpa [Xact, Yact, hau, hav] using hrel
        | inr bv =>
          have hbv : bv.1 = v := by have := hsplitX_val v; rw [hv] at this; exact this
          simp only [Sum.map_inl, Sum.map_inr, hsplitY_inl, hsplitY_inr]
          exact iff_of_false (fun h ↦ (eIsoV bv).2 _ h.symm) (fun h ↦ bv.2 u (hbv.symm ▸ h.symm))
      | inr bu =>
        have hbu : bu.1 = u := by have := hsplitX_val u; rw [hu] at this; exact this
        cases hv : splitX v with
        | inl av =>
          simp only [Sum.map_inr, Sum.map_inl, hsplitY_inl, hsplitY_inr]
          exact iff_of_false (fun h ↦ (eIsoV bu).2 _ h) (fun h ↦ bu.2 v (hbu.symm ▸ h))
        | inr bv =>
          simp only [Sum.map_inr, hsplitY_inr]
          exact iff_of_false (fun h ↦ (eIsoV bu).2 _ h) (fun h ↦ bu.2 v (hbu.symm ▸ h))
  constructor
  · intro hCG; exact (hC.iff_of_iso (hdir G H hCG hEqMem)).mp hCG
  · intro hCH; exact (hC.iff_of_iso (hdir H G hCH (fun F hF ↦ (hEqMem F hF).symm))).mp hCH

/-- **Section 8 final remark (lines 450–452)**: `C(∀ x ∃ y E x y)` has no right `hom` algorithm. -/
theorem noIsolatedClass_not_hasRightHomAlgorithm :
    ¬ HasRightHomAlgorithm noIsolatedClass := by
  classical
  rw [hasRightHomAlgorithm_iff_pairwise]
  rintro ⟨k, hk, F, hpair⟩
  let m : ℕ := max 2 (1 + Finset.univ.sup fun i : Fin k ↦ (F i).n)
  have hm2 : 2 ≤ m := le_max_left 2 _
  let G := FinGraph.complete m (by omega)
  let H := G.disjUnion (FinGraph.complete 1 Nat.zero_lt_one)
  have hG : noIsolatedClass G := by
    rw [noIsolatedClass_iff]
    intro v hiso
    let w : Fin m := ⟨(v.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hvw : v ≠ w := by
      intro h
      have hv : v.val = (v.val + 1) % m := congrArg Fin.val h
      have hlt : v.val < m := v.isLt
      by_cases h1 : v.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have h2 : v.val + 1 = m := by omega
        rw [h2, Nat.mod_self] at hv; omega
    exact hiso w hvw
  have hH : ¬ noIsolatedClass H := by
    rw [noIsolatedClass_iff]
    intro hall
    let iso := FinGraph.isoDisjUnion G (FinGraph.complete 1 Nat.zero_lt_one)
    let u := iso.symm (Sum.inr ⟨0, (FinGraph.complete 1 Nat.zero_lt_one).hn⟩)
    apply hall u
    intro w hadj
    have hadj' := iso.map_rel_iff.mpr hadj
    simp only [u, iso.apply_symm_apply] at hadj'
    cases h : iso w with
    | inl _ => simp [h] at hadj'
    | inr b =>
      rw [h] at hadj'
      exact hadj' (Subsingleton.elim _ _)
  have heq : ∀ i : Fin k, homCount G.graph (F i).graph = homCount H.graph (F i).graph := by
    intro i
    have hlt : (F i).n < m := by
      have hsup : (F i).n ≤ Finset.univ.sup fun j : Fin k ↦ (F j).n :=
        Finset.le_sup (f := fun j : Fin k ↦ (F j).n) (Finset.mem_univ i)
      have : 1 + Finset.univ.sup (fun j : Fin k ↦ (F j).n) ≤ m := le_max_right 2 _
      omega
    have hG0 : homCount G.graph (F i).graph = 0 := by
      rw [homCount_eq_zero_iff]
      refine ⟨fun f ↦ ?_⟩
      have hinj : Function.Injective f := fun a b hab ↦ by
        by_contra hne
        exact (f.map_rel hne).ne hab
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      change m ≤ (F i).n at hle
      omega
    have hH0 : homCount H.graph (F i).graph = 0 := by
      rw [homCount_eq_zero_iff]
      refine ⟨fun f ↦ ?_⟩
      let iso := FinGraph.isoDisjUnion G (FinGraph.complete 1 Nat.zero_lt_one)
      let g : G.graph →g (F i).graph :=
        { toFun := fun v ↦ f (iso.symm (Sum.inl v))
          map_rel' := fun {a b} hab ↦ f.map_rel (by
            rw [← iso.map_rel_iff, iso.apply_symm_apply, iso.apply_symm_apply]
            exact hab) }
      exact (homCount_eq_zero_iff.mp hG0).false g
    rw [hG0, hH0]
  exact hH ((hpair G H heq).mp hG)

end Theorem83BoundedEdges

section NonVacuityWitnesses

private lemma cycle4_no_triangle {a b c : Fin 4}
    (h1 : (SimpleGraph.cycleGraph 4).Adj a b)
    (h2 : (SimpleGraph.cycleGraph 4).Adj b c)
    (h3 : (SimpleGraph.cycleGraph 4).Adj a c) : False := by
  revert a b c h1 h2 h3
  decide

/-- Joint non-degenerate witness for Theorem 4.4 and Lemma 4.3: triangle-freeness is defined by a
universal FO sentence (`IsUniversalFO`), admits `K₄` as a non-member and `C₄` as a non-trivial
member, and has a `hom` query algorithm. -/
theorem witness_universal_forbClass :
    let F : Finset FinGraph := {FinGraph.complete 3 (by omega)}
    let C4 := FinGraph.cycle 4 (by omega)
    let K4 := FinGraph.complete 4 (by omega)
    IsUniversalFO (forbSentence F) ∧
      foClass (forbSentence F) C4 ∧ ¬ foClass (forbSentence F) K4 ∧
      HasHomAlgorithm (foClass (forbSentence F)) := by
  intro F C4 K4
  have hU := isUniversalFO_forbSentence F
  refine ⟨hU, ?_, ?_, theorem_4_4 (IsBoolCombOfUniversal.of_universal hU)⟩
  · rw [foClass_forbSentence, forbClass_iff]
    intro H hH
    rw [Finset.mem_singleton.mp hH]
    refine ⟨fun emb ↦ ?_⟩
    have h01 : C4.graph.Adj (emb ⟨0, by decide⟩) (emb ⟨1, by decide⟩) :=
      emb.map_rel_iff.mpr ((FinGraph.complete_adj 3 _).mpr (by decide))
    have h12 : C4.graph.Adj (emb ⟨1, by decide⟩) (emb ⟨2, by decide⟩) :=
      emb.map_rel_iff.mpr ((FinGraph.complete_adj 3 _).mpr (by decide))
    have h02 : C4.graph.Adj (emb ⟨0, by decide⟩) (emb ⟨2, by decide⟩) :=
      emb.map_rel_iff.mpr ((FinGraph.complete_adj 3 _).mpr (by decide))
    exact cycle4_no_triangle h01 h12 h02
  · rw [foClass_forbSentence, forbClass_iff]
    intro hall
    have hemp := hall (FinGraph.complete 3 (by omega)) (Finset.mem_singleton_self _)
    exact hemp.false
      { toFun := fun i ↦
          ⟨i.val, by have hi : i.val < 3 := i.isLt; change i.val < 4; omega⟩
        inj' := fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        map_rel_iff' := by
          intro a b
          change (⟨a.val, _⟩ : Fin 4) ≠ ⟨b.val, _⟩ ↔ a ≠ b
          simp [Fin.ext_iff] }

/-- Joint non-degenerate witness for Theorem 8.3: the isomorphism-closed class of graphs with at
most 3 edges contains `K₃` (3 edges), excludes `K₄` (6 edges), and admits a right `hom`
algorithm. -/
theorem witness_boundedEdges_rightHom :
    let C : FinGraph → Prop := fun G ↦ G.edgeCount ≤ 3
    IsIsoClosed C ∧ C (FinGraph.complete 3 (by omega)) ∧ ¬ C (FinGraph.complete 4 (by omega)) ∧
      HasRightHomAlgorithm C := by
  intro C
  have hiso : IsIsoClosed C := isIsoClosed_iff.mpr fun _ _ h ↦ by simp [C, h.edgeCount_eq]
  have hK3 : C (FinGraph.complete 3 (by omega)) := by
    change (FinGraph.complete 3 (by omega)).edgeCount ≤ 3
    rw [FinGraph.complete_edgeCount, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  have hK4 : ¬ C (FinGraph.complete 4 (by omega)) := by
    change ¬ (FinGraph.complete 4 (by omega)).edgeCount ≤ 3
    rw [FinGraph.complete_edgeCount, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  exact ⟨hiso, hK3, hK4, theorem_8_3 hiso ⟨3, fun _ h ↦ h⟩⟩

/-- Joint non-degenerate witness for Theorem 7.3 and Proposition 7.1: there exists a
`GraphEnumeration` witnessing the 2-adaptive `hom` algorithm for `noIsolatedClass` and the
3-adaptive `hom` algorithm for `planarClass`. -/
theorem witness_adaptive_algorithms :
    ∃ E : GraphEnumeration,
      HasAdaptiveHomAlgorithm E 2 noIsolatedClass ∧
      HasAdaptiveHomAlgorithm E 3 planarClass := by
  obtain ⟨E⟩ := nonempty_graphEnumeration
  exact ⟨E, noIsolatedClass_hasTwoAdaptiveHomAlgorithm E,
    theorem_7_3 E (isIsoClosed_iff.mpr fun _ _ h ↦ by
      obtain ⟨e⟩ := FinGraph.iso_iff.mp h
      simp only [planarClass_iff]
      exact e.isTopologicallyPlanar_iff)⟩

end NonVacuityWitnesses

end Papers.lipics_mfcs_2022_32
