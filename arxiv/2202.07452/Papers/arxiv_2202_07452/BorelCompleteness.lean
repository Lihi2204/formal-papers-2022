module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07452.CodingSpaces
public import Papers.arxiv_2202_07452.Herring
public import Papers.arxiv_2202_07452.LiftEngine

/-!
# Borel Completeness of Tagged Abelian Groups (`arXiv:2202.07452`, §3, Theorem 3.1 )

This module formalizes the proof of **Theorem 3.1 (, `main.tex:318-320, 676-707`)**
of Michael C. Laskowski and Douglas S. Ulrich, *A proof of the Borel completeness of torsion free
abelian groups* (`arXiv:2202.07452v1`):

Given the doubling tagged abelian group $N = H.\mathrm{liftEngineGroup}$ on universe
$\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$ from Proposition 3.4 and a
fixed bijection $\omega \simeq X_0 / E_0$, we define for every countable
simple graph $G \in \mathrm{SimpleGraph.CountableGraphSpace}$:

- $Z_G := \{z \in X_1 : z / E_1 = k^*(\{x, y\}) \text{ for some } \{x, y\} \in [X_0]^2 \text{ with }
  G \models R(x / E_0, y / E_0)\}$ (`main.tex:686`),
- $U_+(G) := \langle Z_G \rangle \le N$ (`main.tex:687`),
- $N(G) := (N, U_+(G))$ construed as a tagged abelian group via Remark 1.2 (,
  `main.tex:681, 687`),

and prove:
1. **Forward isomorphism preservation (`graphIso_to_codedTaggedGroupIso`, `main.tex:690-696`)**:
   Any graph isomorphism $h : G \simeq_g H$ lifts to $\sigma \in \mathrm{Aut}_L(N)$ satisfying
   $\sigma[Z_G] = Z_H$ and hence giving an isomorphism $N(G) \simeq N(H)$.
2. **Backward isomorphism preservation (`codedTaggedGroupIso_to_graphIso`, `main.tex:698-706`)**:
   Any isomorphism $f : N(G) \simeq N(H)$ lies in $\mathrm{Aut}_L(N)$, satisfies $f[Z_G] = Z_H$ by
   linear independence of $X_1$, and induces a graph isomorphism $h : G \simeq_g H$ on $X_0 / E_0$.
3. **Continuity and Borel completeness (`borelReducible_countableGraphIsoSetoid_f2Tagged`,
   `isBorelCompleteClass_countableF2TaggedAbelianGroupSet_of_herringDatum`,
   `isBorelCompleteClass_countableTaggedAbelianGroupSet_of_herringDatum`)**: The mapping
   $G \mapsto N(G)$ into `StructureCode taggedLanguage ℕ` is continuous, lands in
   `countableF2TaggedAbelianGroupSet`, and proves Theorem 3.1.
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Function MeasureTheory Set
  SimpleGraph PaperLib.SimpleGraph TopologicalSpace

namespace HerringDatum

variable (H : HerringDatum)

/-- Fixed bijection $\omega \leftrightarrow X_0 / E_0$ (`main.tex:682`). -/
noncomputable def natEquivQuotE0 : ℕ ≃ Quotient H.E0Setoid :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := Quotient H.E0Setoid))

/-- Fixed enumeration of the universe $\bigoplus_\omega \mathbb{F}_2 \oplus
\bigoplus_\omega \mathbb{F}_2$ (`EngineCarrier ≃ ℕ`). -/
noncomputable def engineEquivNat : EngineCarrier ≃ ℕ :=
  Classical.choice (nonempty_equiv_of_countable (α := EngineCarrier) (β := ℕ))

/-- For a graph $G \in \mathrm{CountableGraphSpace}$, the subset $Z_G \subseteq X_1$
(`main.tex:686`):
$$Z_G := \{z \in X_1 : z / E_1 = k^*(\{x, y\}) \text{ for some } \{x, y\} \in [X_0]^2
\text{ with } G \models R(x / E_0, y / E_0)\}.$$ -/
def ZGraphSubSet (G : CountableGraphSpace) : Set H.X1Set :=
  {z | ∃ (x y : H.X0Set) (hxy : x ≠ y),
    G.toSimpleGraph.Adj
      (H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid x))
      (H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid y)) ∧
    Quotient.mk H.E1Setoid z = H.kStarEquiv (UnorderedPair.mkOfNe hxy)}

/-- Because $k^* : [X_0]^2 \to X_1 / E_1$ is a bijection and $G$ is symmetric, for any
$\{x, y\} \in [X_0]^2$ and $z \in X_1$ with $z / E_1 = k^*(\{x, y\})$, we have
$z \in Z_G \iff G \models R(x / E_0, y / E_0)$ (`main.tex:705-706`). -/
theorem mem_ZGraphSubSet_iff_of_kStarEquiv (G : CountableGraphSpace) {x y : H.X0Set}
    (hxy : x ≠ y) {z : H.X1Set}
    (hz : Quotient.mk H.E1Setoid z = H.kStarEquiv (UnorderedPair.mkOfNe hxy)) :
    z ∈ H.ZGraphSubSet G ↔
      G.toSimpleGraph.Adj
        (H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid x))
        (H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid y)) := by
  refine ⟨fun ⟨x', y', hxy', hadj', hz'⟩ ↦ ?_, fun hadj ↦ ⟨x, y, hxy, hadj, hz⟩⟩
  have hpair : UnorderedPair.mkOfNe hxy = UnorderedPair.mkOfNe hxy' :=
    H.kStarEquiv.injective (hz.symm.trans hz')
  have hsym : (s(x, y) : Sym2 H.X0Set) = s(x', y') := congrArg Subtype.val hpair
  rcases Sym2.eq_iff.1 hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj'
  · exact hadj'.symm

/-- The subset $Z_G \subseteq X_1 \subseteq N$ viewed as a subset of $N$ (`main.tex:686`). -/
def ZGraphSet (G : CountableGraphSpace) : Set EngineCarrier :=
  Subtype.val '' H.ZGraphSubSet G

/-- The subgroup $U_+(G) := \langle Z_G \rangle \le N$ (`main.tex:687`). -/
noncomputable def UPlusSubgroup (G : CountableGraphSpace) : AddSubgroup EngineCarrier :=
  AddSubgroup.closure (H.ZGraphSet G)

/-- The expanded tagged abelian group $N(G) := (N, U_+(G))$ (`main.tex:687`). -/
noncomputable def codedTaggedGroup (G : CountableGraphSpace) :
    TaggedAbelianGroup EngineCarrier :=
  H.liftEngineGroup.expandOne (H.UPlusSubgroup G)

/-- **Proof of Theorem 3.1, forward direction (`main.tex:690-696`)**: If
$h : G \simeq_g G'$ is a graph isomorphism, then $h$ lifts to an isomorphism
$N(G) \simeq N(G')$ of tagged abelian groups. -/
theorem graphIso_to_codedTaggedGroupIso {G G' : CountableGraphSpace}
    (φ : G.toSimpleGraph ≃g G'.toSimpleGraph) :
    Nonempty ((H.codedTaggedGroup G).Iso (H.codedTaggedGroup G')) := by
  let h : Equiv.Perm (Quotient H.E0Setoid) :=
    H.natEquivQuotE0.symm.trans (φ.toEquiv.trans H.natEquivQuotE0)
  obtain ⟨σ, hσX0, hσQ⟩ := TaggedAbelianGroup.liftsToAut_iff.1 (H.lift_liftsToAut h)
  have hσ_autOnX0 (x : H.X0Set) :
      Quotient.mk H.E0Setoid (H.autOnX0 σ x) = h (Quotient.mk H.E0Setoid x) := by
    have hx : H.autOnX0 σ x = ⟨σ x.1, (hσX0 x.1).2 x.2⟩ := Subtype.ext (H.coe_autOnX0 σ x)
    rw [hx, hσQ x]
  have hZ_imp : ∀ {A B : CountableGraphSpace} (ψ : A.toSimpleGraph ≃g B.toSimpleGraph)
      (τ : H.liftEngineGroup.Aut)
      (hτ : ∀ x : H.X0Set,
        Quotient.mk H.E0Setoid (H.autOnX0 τ x) =
          (H.natEquivQuotE0.symm.trans (ψ.toEquiv.trans H.natEquivQuotE0))
            (Quotient.mk H.E0Setoid x)),
      ∀ z ∈ H.ZGraphSubSet A, H.autOnX1 τ z ∈ H.ZGraphSubSet B := by
    intro A B ψ τ hτ z ⟨x, y, hxy, hadj, hz⟩
    have hσz : Quotient.mk H.E1Setoid (H.autOnX1 τ z) =
        H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 τ).injective.ne hxy)) :=
      H.lift_claim2_i_kStar_map τ hxy hz
    refine ⟨H.autOnX0 τ x, H.autOnX0 τ y, (H.autOnX0 τ).injective.ne hxy, ?_, hσz⟩
    rw [hτ x, hτ y]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ψ.map_rel_iff.2 hadj
  have hZ_iff (z : H.X1Set) : H.autOnX1 σ z ∈ H.ZGraphSubSet G' ↔ z ∈ H.ZGraphSubSet G := by
    refine ⟨fun hz' ↦ ?_, fun hz ↦ hZ_imp φ σ hσ_autOnX0 z hz⟩
    have hsymm_quot (x : H.X0Set) :
        Quotient.mk H.E0Setoid (H.autOnX0 σ.symm x) =
          (H.natEquivQuotE0.symm.trans (φ.symm.toEquiv.trans H.natEquivQuotE0))
            (Quotient.mk H.E0Setoid x) := by
      apply h.injective
      have hx : H.autOnX0 σ (H.autOnX0 σ.symm x) = x := Subtype.ext (by simp)
      rw [← hσ_autOnX0 (H.autOnX0 σ.symm x), hx]
      dsimp [h]
      simp
    have hback := hZ_imp φ.symm σ.symm hsymm_quot (H.autOnX1 σ z) hz'
    have hzz : H.autOnX1 σ.symm (H.autOnX1 σ z) = z := Subtype.ext (by simp)
    rwa [hzz] at hback
  have hZSet_img : (σ : EngineCarrier → EngineCarrier) '' H.ZGraphSet G = H.ZGraphSet G' := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨H.autOnX1 σ z, (hZ_iff z).2 hz, H.coe_autOnX1 σ z⟩
    · rintro ⟨z', hz', rfl⟩
      let z : H.X1Set := H.autOnX1 σ.symm z'
      have hσz : H.autOnX1 σ z = z' := Subtype.ext (by simp [z])
      exact ⟨z.1, ⟨z, (hZ_iff z).1 (hσz.symm ▸ hz'), rfl⟩,
        (H.coe_autOnX1 σ z).symm.trans (congrArg Subtype.val hσz)⟩
  have hUPlus_iff (w : EngineCarrier) :
      σ w ∈ H.UPlusSubgroup G' ↔ w ∈ H.UPlusSubgroup G := by
    constructor
    · intro hw'
      have hback : ∀ u ∈ H.UPlusSubgroup G', σ.symm u ∈ H.UPlusSubgroup G := fun u hu ↦
        AddSubgroup.closure_induction
          (p := fun u _ ↦ σ.symm u ∈ H.UPlusSubgroup G)
          (fun v hv ↦ by
            rw [← hZSet_img] at hv
            rcases hv with ⟨y, hy, rfl⟩
            have hy' : y ∈ H.UPlusSubgroup G := AddSubgroup.subset_closure hy
            simpa using hy')
          (by rw [σ.symm.map_zero]; exact AddSubgroup.zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [σ.symm.map_add]; exact AddSubgroup.add_mem _ ha hb)
          (fun a _ ha ↦ by rw [σ.symm.map_neg]; exact AddSubgroup.neg_mem _ ha) hu
      simpa using hback (σ w) hw'
    · intro hw
      exact AddSubgroup.closure_induction
        (p := fun u _ ↦ σ u ∈ H.UPlusSubgroup G')
        (fun v hv ↦ AddSubgroup.subset_closure (by rw [← hZSet_img]; exact ⟨v, hv, rfl⟩))
        (by rw [σ.map_zero]; exact AddSubgroup.zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [σ.map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha ↦ by rw [σ.map_neg]; exact AddSubgroup.neg_mem _ ha) hw
  exact ⟨{
    toAddEquiv := σ.toAddEquiv
    map_mem_iff' := (TaggedAbelianGroup.expandOne_iso_iff σ.toAddEquiv).2
      ⟨hUPlus_iff, fun n x ↦ σ.map_mem_iff n x⟩ }⟩

/-- **Proof of Theorem 3.1, backward direction (`main.tex:698-706`)**: If
$f : N(G) \simeq N(G')$ is an isomorphism of expanded tagged abelian groups, then $f$ induces
a graph isomorphism $G \simeq_g G'$. -/
theorem codedTaggedGroupIso_to_graphIso {G G' : CountableGraphSpace}
    (f : (H.codedTaggedGroup G).Iso (H.codedTaggedGroup G')) :
    Nonempty (G.toSimpleGraph ≃g G'.toSimpleGraph) := by
  obtain ⟨hUPlus, hN⟩ := (TaggedAbelianGroup.expandOne_iso_iff f.toAddEquiv).1 f.map_mem_iff
  let σ : H.liftEngineGroup.Aut := { toAddEquiv := f.toAddEquiv, map_mem_iff' := hN }
  have hZ_iff (z : H.X1Set) : H.autOnX1 σ z ∈ H.ZGraphSubSet G' ↔ z ∈ H.ZGraphSubSet G := by
    rw [← H.closure_inter_X1Set_eq (H.ZGraphSubSet G') (H.autOnX1 σ z),
      ← H.closure_inter_X1Set_eq (H.ZGraphSubSet G) z, H.coe_autOnX1]
    exact hUPlus z.1
  have hE0_inv :=
    TaggedAbelianGroup.isAutInvariantSetoid_iff.1 H.lift_claim2_iv_isAutInvariantSetoid_E0
  have hrestrict (τ : H.liftEngineGroup.Aut) (x : H.X0Set) :
      H.autOnX0 τ x = τ.restrictToInvariantSet H.isAutInvariantSet_X0Set x :=
    Subtype.ext (by simp)
  let hQuot : Equiv.Perm (Quotient H.E0Setoid) :=
    { toFun := Quotient.lift (fun x ↦ Quotient.mk H.E0Setoid (H.autOnX0 σ x))
        (fun x y hxy ↦ (Quotient.eq (r := H.E0Setoid)).2 (by
          rw [hrestrict, hrestrict]
          exact (hE0_inv σ x y).2 hxy))
      invFun := Quotient.lift (fun x ↦ Quotient.mk H.E0Setoid (H.autOnX0 σ.symm x))
        (fun x y hxy ↦ (Quotient.eq (r := H.E0Setoid)).2 (by
          rw [hrestrict, hrestrict]
          exact (hE0_inv σ.symm x y).2 hxy))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg (Quotient.mk H.E0Setoid) (Subtype.ext (by simp))
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg (Quotient.mk H.E0Setoid) (Subtype.ext (by simp)) }
  let φEquiv : ℕ ≃ ℕ := H.natEquivQuotE0.trans (hQuot.trans H.natEquivQuotE0.symm)
  refine ⟨{
    toEquiv := φEquiv
    map_rel_iff' := fun {u v} ↦ by
      by_cases huv : u = v
      · subst huv
        simp only [SimpleGraph.irrefl]
      · obtain ⟨x, hx⟩ := Quotient.exists_rep (H.natEquivQuotE0 u)
        obtain ⟨y, hy⟩ := Quotient.exists_rep (H.natEquivQuotE0 v)
        have hxy : x ≠ y := by
          intro h
          apply huv
          apply H.natEquivQuotE0.injective
          rw [← hx, ← hy, h]
        obtain ⟨z, hz⟩ := Quotient.exists_rep (H.kStarEquiv (UnorderedPair.mkOfNe hxy))
        have hσz : Quotient.mk H.E1Setoid (H.autOnX1 σ z) =
            H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy)) :=
          H.lift_claim2_i_kStar_map σ hxy hz
        have h1 := H.mem_ZGraphSubSet_iff_of_kStarEquiv G hxy hz
        have h2 := H.mem_ZGraphSubSet_iff_of_kStarEquiv G' ((H.autOnX0 σ).injective.ne hxy) hσz
        have hφu : φEquiv u =
            H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid (H.autOnX0 σ x)) := by
          dsimp [φEquiv, hQuot]
          rw [← hx]
          rfl
        have hφv : φEquiv v =
            H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid (H.autOnX0 σ y)) := by
          dsimp [φEquiv, hQuot]
          rw [← hy]
          rfl
        have hu_eq : H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid x) = u := by
          rw [hx, Equiv.symm_apply_apply]
        have hv_eq : H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid y) = v := by
          rw [hy, Equiv.symm_apply_apply]
        rw [hφu, hφv, ← h2, hZ_iff, h1, hu_eq, hv_eq] }⟩

/-- Encoded structure code in `StructureCode taggedLanguage ℕ` associated to a graph
$G \in \mathrm{CountableGraphSpace}$ (`main.tex:687`). -/
noncomputable def graphToStructureCode (G : CountableGraphSpace) :
    StructureCode taggedLanguage ℕ :=
  (H.codedTaggedGroup G).encodeCode engineEquivNat

theorem graphToStructureCode_mem_countableF2TaggedAbelianGroupSet (G : CountableGraphSpace) :
    H.graphToStructureCode G ∈ countableF2TaggedAbelianGroupSet :=
  (H.codedTaggedGroup G).encodeCode_mem_countableF2TaggedAbelianGroupSet
    engineEquivNat engineCarrier_add_self

theorem graphToStructureCode_mem_countableTaggedAbelianGroupSet (G : CountableGraphSpace) :
    H.graphToStructureCode G ∈ countableTaggedAbelianGroupSet :=
  (H.codedTaggedGroup G).encodeCode_mem_countableTaggedAbelianGroupSet engineEquivNat

/-- For any single basis element $z \in X_1$, whether $z \in Z_G$ is a continuous function of
$G \in \mathrm{CountableGraphSpace}$. -/
private theorem continuous_decide_mem_ZGraphSubSet (z : H.X1Set) :
    Continuous fun G : CountableGraphSpace ↦
      @decide (z ∈ H.ZGraphSubSet G) (Classical.propDecidable _) := by
  obtain ⟨p, hp⟩ := H.kStarEquiv.surjective (Quotient.mk H.E1Setoid z)
  obtain ⟨x, y, hxy, rfl⟩ := UnorderedPair.exists_rep p
  let u : ℕ := H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid x)
  let v : ℕ := H.natEquivQuotE0.symm (Quotient.mk H.E0Setoid y)
  have heq : (fun G : CountableGraphSpace ↦
      @decide (z ∈ H.ZGraphSubSet G) (Classical.propDecidable _)) =
      fun G : CountableGraphSpace ↦ G.1 (u, v) := by
    funext G
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _),
      H.mem_ZGraphSubSet_iff_of_kStarEquiv G hxy hp.symm,
      CountableGraphSpace.toSimpleGraph_adj]
  rw [heq]
  exact (continuous_apply (u, v)).comp continuous_subtype_val

/-- The map $G \mapsto H.\mathrm{graphToStructureCode}\; G$ from `CountableGraphSpace` to
`StructureCode taggedLanguage ℕ` is continuous (and hence Borel measurable, `main.tex:687`). -/
@[fun_prop]
theorem continuous_graphToStructureCode : Continuous H.graphToStructureCode := by
  refine StructureCode.continuous_iff.2 ⟨fun n f a ↦ ?_, fun n R a ↦ ?_⟩
  · cases f with
    | zero =>
      change Continuous fun G : CountableGraphSpace ↦
        ((H.codedTaggedGroup G).encodeCode engineEquivNat).funCode 0 taggedZeroSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_zero]
      exact continuous_const
    | add =>
      change Continuous fun G : CountableGraphSpace ↦
        ((H.codedTaggedGroup G).encodeCode engineEquivNat).funCode 2 taggedAddSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_add]
      exact continuous_const
  · cases R with
    | pred m =>
      cases m with
      | zero =>
        let w : EngineCarrier := engineEquivNat.symm (a 0)
        have hrel (G : CountableGraphSpace) :
            (H.graphToStructureCode G).relCode 1 (taggedPredSym 0) a =
              (@decide (w.1 = 0) (Classical.propDecidable _) &&
                @decide (∀ u ∈ (H.basis.repr w.2).support,
                  H.x1Equiv.symm u ∈ H.ZGraphSubSet G)
                  (Classical.propDecidable _)) := by
          rw [Bool.eq_iff_iff, graphToStructureCode,
            TaggedAbelianGroup.encodeCode_relCode_pred_eq_true,
            codedTaggedGroup, TaggedAbelianGroup.expandOne_subgroups_zero]
          change w ∈ H.UPlusSubgroup G ↔ _
          dsimp [UPlusSubgroup, ZGraphSet]
          rw [H.mem_closure_X1Set_iff (H.ZGraphSubSet G) w, Bool.and_eq_true,
            @decide_eq_true_iff _ (Classical.propDecidable _),
            @decide_eq_true_iff _ (Classical.propDecidable _)]
        change Continuous fun G : CountableGraphSpace ↦
          (H.graphToStructureCode G).relCode 1 (taggedPredSym 0) a
        simp_rw [hrel]
        have hfin : ∀ s : Finset H.M.complementUnion,
            Continuous fun G : CountableGraphSpace ↦
              @decide (∀ u ∈ s, H.x1Equiv.symm u ∈ H.ZGraphSubSet G)
                (Classical.propDecidable _) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty =>
            have hemp (G : CountableGraphSpace) :
                @decide (∀ u ∈ (∅ : Finset H.M.complementUnion),
                  H.x1Equiv.symm u ∈ H.ZGraphSubSet G) (Classical.propDecidable _) = true := by
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
              intro u hu
              exact (Finset.notMem_empty u hu).elim
            simp_rw [hemp]
            exact continuous_const
          | @insert u s _ ih =>
            have hins (G : CountableGraphSpace) :
                @decide (∀ v ∈ insert u s, H.x1Equiv.symm v ∈ H.ZGraphSubSet G)
                  (Classical.propDecidable _) =
                (@decide (H.x1Equiv.symm u ∈ H.ZGraphSubSet G) (Classical.propDecidable _) &&
                  @decide (∀ v ∈ s, H.x1Equiv.symm v ∈ H.ZGraphSubSet G)
                    (Classical.propDecidable _)) := by
              rw [Bool.eq_iff_iff, Bool.and_eq_true,
                @decide_eq_true_iff _ (Classical.propDecidable _),
                @decide_eq_true_iff _ (Classical.propDecidable _),
                @decide_eq_true_iff _ (Classical.propDecidable _),
                Finset.forall_mem_insert]
            simp_rw [hins]
            exact (continuous_of_discreteTopology
              (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp
              ((H.continuous_decide_mem_ZGraphSubSet (H.x1Equiv.symm u)).prodMk ih)
        exact (continuous_of_discreteTopology
          (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp
          (continuous_const.prodMk (hfin (H.basis.repr w.2).support))
      | succ m =>
        have hconst (G : CountableGraphSpace) :
            (H.graphToStructureCode G).relCode 1 (taggedPredSym (m + 1)) a =
              @decide (engineEquivNat.symm (a 0) ∈ H.liftEngineGroup.subgroups m)
                (Classical.propDecidable _) := by
          rw [Bool.eq_iff_iff, graphToStructureCode,
            TaggedAbelianGroup.encodeCode_relCode_pred_eq_true,
            @decide_eq_true_iff _ (Classical.propDecidable _),
            codedTaggedGroup, TaggedAbelianGroup.expandOne_subgroups_succ]
        change Continuous fun G : CountableGraphSpace ↦
          (H.graphToStructureCode G).relCode 1 (taggedPredSym (m + 1)) a
        simp_rw [hconst]
        exact continuous_const

/-- `countableGraphIsoSetoid` is Borel reducible to
`classIsoSetoid countableF2TaggedAbelianGroupSet` (`main.tex:683-707`). -/
theorem borelReducible_countableGraphIsoSetoid_f2Tagged (H : HerringDatum) :
    countableGraphIsoSetoid.BorelReducible
      (classIsoSetoid countableF2TaggedAbelianGroupSet) := by
  refine Setoid.borelReducible_iff.2
    ⟨fun G ↦ ⟨H.graphToStructureCode G,
      H.graphToStructureCode_mem_countableF2TaggedAbelianGroupSet G⟩,
      H.continuous_graphToStructureCode.measurable.subtype_mk, fun G G' ↦ ?_⟩
  rw [countableGraphIsoSetoid_rel_iff, classIsoSetoid_rel_iff]
  dsimp [graphToStructureCode]
  rw [TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff]
  exact ⟨fun ⟨φ⟩ ↦ H.graphIso_to_codedTaggedGroupIso φ,
    fun ⟨f⟩ ↦ H.codedTaggedGroupIso_to_graphIso f⟩

/-- **Theorem 3.1 (, `main.tex:318-320`)**: Given `H : HerringDatum`, the class
`countableF2TaggedAbelianGroupSet` of tagged abelian groups whose universe is
$\bigoplus_\omega \mathbb{F}_2$ is Borel complete. -/
theorem isBorelCompleteClass_countableF2TaggedAbelianGroupSet_of_herringDatum
    (H : HerringDatum) :
    IsBorelCompleteClass countableF2TaggedAbelianGroupSet :=
  isBorelCompleteClass_iff.2
    ⟨measurableSet_countableF2TaggedAbelianGroupSet,
      isIsoInvariantSet_countableF2TaggedAbelianGroupSet,
      isBorelCompleteForStructures_countableGraphIsoSetoid.of_borelReducible
        H.borelReducible_countableGraphIsoSetoid_f2Tagged⟩

/-- **Theorem 3.1 (, `main.tex:318-320`)**: Given `H : HerringDatum`, the class
`countableTaggedAbelianGroupSet` ($\Omega_{\omega,\emptyset}^-$) of countable tagged abelian
groups is Borel complete. -/
theorem isBorelCompleteClass_countableTaggedAbelianGroupSet_of_herringDatum
    (H : HerringDatum) :
    IsBorelCompleteClass countableTaggedAbelianGroupSet := by
  have hsub : (classIsoSetoid countableF2TaggedAbelianGroupSet).BorelReducible
      (classIsoSetoid countableTaggedAbelianGroupSet) :=
    Setoid.borelReducible_iff.2
      ⟨Set.inclusion countableF2TaggedAbelianGroupSet_subset_countableTaggedAbelianGroupSet,
        (measurable_subtype_coe.subtype_mk :
          Measurable (Set.inclusion
            countableF2TaggedAbelianGroupSet_subset_countableTaggedAbelianGroupSet)),
        fun _ _ ↦ by simp only [classIsoSetoid_rel_iff]⟩
  exact (H.isBorelCompleteClass_countableF2TaggedAbelianGroupSet_of_herringDatum).of_borelReducible
    measurableSet_countableTaggedAbelianGroupSet
    isIsoInvariantSet_countableTaggedAbelianGroupSet hsub

end HerringDatum

/-! ### Unconditional Instantiation from Proposition 3.3 (`Herring.lean`) -/

/-- Canonical `HerringDatum` packaged from the $K$-limit `herringGroup`, `herringBasis`, and
`herringSetoid` constructed in Proposition 3.3 (, `main.tex:348-353`). -/
noncomputable def canonicalHerringDatum : HerringDatum where
  M := herringGroup
  basis := herringBasis
  basis_apply := herringBasis_apply
  E := herringSetoid
  infinite_quotient := herring_claim1_quotient_infinite
  liftsToAut := herring_claim2_liftsToAut

/-- **Proposition 3.4 (, `main.tex:546-557`)**: Unconditional construction and
verification of the doubling tagged abelian group
$N = \mathrm{canonicalHerringDatum}.\mathrm{liftEngineGroup}$ on universe
$\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$. -/
theorem proposition_3_4_lift :
    canonicalHerringDatum.liftEngineGroup.IsAutInvariantSet canonicalHerringDatum.X0Set ∧
    canonicalHerringDatum.liftEngineGroup.IsAutInvariantSet canonicalHerringDatum.X1Set ∧
    canonicalHerringDatum.liftEngineGroup.IsAutInvariantSetoid
      canonicalHerringDatum.isAutInvariantSet_X0Set canonicalHerringDatum.E0Setoid ∧
    canonicalHerringDatum.liftEngineGroup.IsAutInvariantSetoid
      canonicalHerringDatum.isAutInvariantSet_X1Set canonicalHerringDatum.E1Setoid ∧
    LinearIndependent (ZMod 2)
      (Subtype.val :
        ↥(canonicalHerringDatum.X0Set ∪ canonicalHerringDatum.X1Set) → EngineCarrier) ∧
    Infinite (Quotient canonicalHerringDatum.E0Setoid) ∧
    Infinite (Quotient canonicalHerringDatum.E1Setoid) ∧
    (∀ h : Equiv.Perm (Quotient canonicalHerringDatum.E0Setoid),
      canonicalHerringDatum.liftEngineGroup.LiftsToAut canonicalHerringDatum.E0Setoid h) ∧
    (∀ (σ : canonicalHerringDatum.liftEngineGroup.Aut) {x y : canonicalHerringDatum.X0Set}
      (hxy : x ≠ y) (z : canonicalHerringDatum.X1Set),
      canonicalHerringDatum.kStarEquiv (UnorderedPair.mkOfNe hxy) =
        Quotient.mk canonicalHerringDatum.E1Setoid z ↔
        canonicalHerringDatum.kStarEquiv
          (UnorderedPair.mkOfNe ((canonicalHerringDatum.autOnX0 σ).injective.ne hxy)) =
          Quotient.mk canonicalHerringDatum.E1Setoid (canonicalHerringDatum.autOnX1 σ z)) :=
  canonicalHerringDatum.proposition_3_4_of_herringDatum

/-- **Theorem 3.1 (, `main.tex:318-320`)**: The class
`countableF2TaggedAbelianGroupSet` of countable tagged abelian groups whose universe is
$\bigoplus_\omega \mathbb{F}_2$ is Borel complete. -/
theorem isBorelCompleteClass_countableF2TaggedAbelianGroupSet :
    IsBorelCompleteClass countableF2TaggedAbelianGroupSet :=
  canonicalHerringDatum.isBorelCompleteClass_countableF2TaggedAbelianGroupSet_of_herringDatum

/-- **Theorem 3.1 (, `main.tex:318-320`)**: The class
`countableTaggedAbelianGroupSet` ($\Omega_{\omega,\emptyset}^-$) of countable tagged abelian
groups is Borel complete. -/
theorem isBorelCompleteClass_countableTaggedAbelianGroupSet :
    IsBorelCompleteClass countableTaggedAbelianGroupSet :=
  canonicalHerringDatum.isBorelCompleteClass_countableTaggedAbelianGroupSet_of_herringDatum

/-- **Theorem 3.1 (, `main.tex:318-320`)**: Both the class of countable tagged
abelian groups and the class of countable tagged abelian groups with universe
$\bigoplus_\omega \mathbb{F}_2$ are Borel complete. -/
theorem theorem_3_1_taggedAbelianGroups_borelComplete :
    IsBorelCompleteClass countableTaggedAbelianGroupSet ∧
      IsBorelCompleteClass countableF2TaggedAbelianGroupSet :=
  ⟨isBorelCompleteClass_countableTaggedAbelianGroupSet,
    isBorelCompleteClass_countableF2TaggedAbelianGroupSet⟩

end Papers.arxiv_2202_07452
