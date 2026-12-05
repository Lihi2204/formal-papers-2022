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

public import Papers.lipics_mfcs_2022_32.Defs
import Mathlib.Basic.Finite.Sum
import Papers.lipics_mfcs_2022_32.LovaszCancellation
import Papers.lipics_mfcs_2022_32.NegativeLeft

/-!
# Lower Bound for 2-Adaptive Left Homomorphism Queries (Theorem 7.6)

Formalization of Theorem 7.6 of Chen, Flum, Liu, and Xun (MFCS 2022): two adaptive `hom` queries
cannot determine finite nonempty graphs up to isomorphism (showing optimality of the 3-adaptive
upper bound in Theorems 7.3–7.5).
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph

/-- Disjoint union of `(a j).val + 1` copies of the star `S_{j + 7}` for `j : Fin (k + 1)`. -/
private def starBagGraph {k R : ℕ} (a : Fin (k + 1) → Fin R) :
    SimpleGraph (Σ j : Fin (k + 1), Fin ((a j).val + 1) × Fin (j.val + 7)) where
  Adj x y :=
    x.1 = y.1 ∧ x.2.1.val = y.2.1.val ∧
      (x.2.2.val = 0 ∧ y.2.2.val ≠ 0 ∨ y.2.2.val = 0 ∧ x.2.2.val ≠ 0)
  symm := ⟨fun _ _ ⟨hj, hi, hadj⟩ ↦ ⟨hj.symm, hi.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with h | h <;> exact h.2 h.1⟩

private lemma starBagGraph_isBipartite {k R : ℕ} (a : Fin (k + 1) → Fin R) :
    (starBagGraph a).IsBipartite := by
  refine ⟨{ toFun := fun x ↦ if x.2.2.val = 0 then 0 else 1, map_rel' := ?_ }⟩
  intro x y ⟨_, _, h⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

private lemma starBagGraph_card_le {k R : ℕ} (a : Fin (k + 1) → Fin R) :
    Fintype.card (Σ j : Fin (k + 1), Fin ((a j).val + 1) × Fin (j.val + 7)) ≤
      R * ((k + 1) * (k + 7)) := by
  rw [Fintype.card_sigma]
  calc ∑ j : Fin (k + 1), Fintype.card (Fin ((a j).val + 1) × Fin (j.val + 7))
      = ∑ j : Fin (k + 1), ((a j).val + 1) * (j.val + 7) := by simp
    _ ≤ ∑ _j : Fin (k + 1), R * (k + 7) := by
      refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (a j).isLt (by have := j.isLt; omega)
    _ = (k + 1) * (R * (k + 7)) := by simp
    _ = R * ((k + 1) * (k + 7)) := by ring

/-- Counting connected components of a given cardinality `m` is an isomorphism invariant. -/
private lemma card_connectedComponent_size_eq_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    Nat.card { c : G.ConnectedComponent //
      Nat.card { v : V // G.connectedComponentMk v = c } = m } =
    Nat.card { c : H.ConnectedComponent //
      Nat.card { w : W // H.connectedComponentMk w = c } = m } := by
  let eCC : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        obtain ⟨v, rfl⟩ := Quot.exists_rep c
        change ConnectedComponent.map e.symm.toHom (ConnectedComponent.map e.toHom
          (G.connectedComponentMk v)) = G.connectedComponentMk v
        simp [ConnectedComponent.map_mk]
      right_inv := fun c ↦ by
        obtain ⟨w, rfl⟩ := Quot.exists_rep c
        change ConnectedComponent.map e.toHom (ConnectedComponent.map e.symm.toHom
          (H.connectedComponentMk w)) = H.connectedComponentMk w
        simp [ConnectedComponent.map_mk] }
  have hcomp_card : ∀ c : G.ConnectedComponent,
      Nat.card { v : V // G.connectedComponentMk v = c } =
      Nat.card { w : W // H.connectedComponentMk w = eCC c } := fun c ↦ by
    have hrep : ∃ v₀ : V, G.connectedComponentMk v₀ = c := Quot.exists_rep c
    obtain ⟨v₀, rfl⟩ := hrep
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
          change H.connectedComponentMk (e v) = H.connectedComponentMk (e v₀)
          rw [ConnectedComponent.eq] at hv ⊢
          exact hv.map e.toHom⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          change H.connectedComponentMk w = H.connectedComponentMk (e v₀) at hw
          rw [ConnectedComponent.eq] at hw ⊢
          simpa using hw.map e.symm.toHom⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨eCC c, (hcomp_card c).symm.trans hc⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨eCC.symm d, by rw [hcomp_card, eCC.apply_symm_apply]; exact hd⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eCC.symm_apply_apply c)
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (eCC.apply_symm_apply d) }

/-- In `starBagGraph a ⊕g C₆`, the connected components of size `j + 7` are in bijection with
`Fin ((a j).val + 1)`, so `starBagGraph a ⊕g C₆ ≃g starBagGraph a' ⊕g C₆` implies `a = a'`. -/
private lemma eq_of_iso_starBagGraph_sum_cycleSix {k R : ℕ}
    {a a' : Fin (k + 1) → Fin R}
    (e : (starBagGraph a ⊕g SimpleGraph.cycleGraph 6) ≃g
      (starBagGraph a' ⊕g SimpleGraph.cycleGraph 6)) :
    a = a' := by
  classical
  have hcount : ∀ (b : Fin (k + 1) → Fin R) (j₀ : Fin (k + 1)),
      Nat.card { c : (starBagGraph b ⊕g SimpleGraph.cycleGraph 6).ConnectedComponent //
        Nat.card { v // (starBagGraph b ⊕g SimpleGraph.cycleGraph 6).connectedComponentMk v = c } =
          j₀.val + 7 } = (b j₀).val + 1 := by
    intro b j₀
    let G := starBagGraph b ⊕g SimpleGraph.cycleGraph 6
    let V := (Σ j : Fin (k + 1), Fin ((b j).val + 1) × Fin (j.val + 7)) ⊕ Fin 6
    have hreach_inl : ∀ (j : Fin (k + 1)) (i : Fin ((b j).val + 1)) (r : Fin (j.val + 7)) (v : V),
        G.Reachable (Sum.inl ⟨j, i, r⟩) v ↔ ∃ r' : Fin (j.val + 7), v = Sum.inl ⟨j, i, r'⟩ := by
      intro j i r v
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        suffices ∀ (x y : V), G.Walk x y →
            (∃ r₁, x = Sum.inl ⟨j, i, r₁⟩) → ∃ r₂, y = Sum.inl ⟨j, i, r₂⟩ from
          this _ _ p ⟨r, rfl⟩
        intro x y p
        induction p with
        | nil => exact id
        | @cons u w z huw _ ih =>
          rintro ⟨r₁, rfl⟩
          cases w with
          | inr _ => exact False.elim (by simp [G] at huw)
          | inl w' =>
            rcases huw with ⟨hj, hi, _⟩
            rcases w' with ⟨jw, iw, rw'⟩
            dsimp only at hj hi
            subst hj
            have hi' : i = iw := Fin.ext hi
            subst hi'
            exact ih ⟨rw', rfl⟩
      · rintro ⟨r', rfl⟩
        let z : Fin (j.val + 7) := ⟨0, by omega⟩
        have hto0 : ∀ s : Fin (j.val + 7),
            G.Reachable (Sum.inl ⟨j, i, s⟩) (Sum.inl ⟨j, i, z⟩) := by
          intro s
          by_cases hs : s.val = 0
          · have : s = z := Fin.ext hs; rw [this]
          · exact Adj.reachable ⟨rfl, rfl, Or.inr ⟨rfl, hs⟩⟩
        exact (hto0 r).trans (hto0 r').symm
    have hreach_inr : ∀ (u : Fin 6) (v : V),
        G.Reachable (Sum.inr u) v → ∃ u' : Fin 6, v = Sum.inr u' := by
      intro u v ⟨p⟩
      suffices ∀ (x y : V), G.Walk x y → (∃ u₁, x = Sum.inr u₁) → ∃ u₂, y = Sum.inr u₂ from
        this _ _ p ⟨u, rfl⟩
      intro x y p
      induction p with
      | nil => exact id
      | @cons x₁ x₂ _ h12 _ ih =>
        rintro ⟨u₁, rfl⟩
        cases x₂ with
        | inl _ => exact False.elim (by simp [G] at h12)
        | inr u₂ => exact ih ⟨u₂, rfl⟩
    have hcard_inl : ∀ (j : Fin (k + 1)) (i : Fin ((b j).val + 1)) (r : Fin (j.val + 7)),
        Nat.card { v : V //
          G.connectedComponentMk v = G.connectedComponentMk (Sum.inl ⟨j, i, r⟩) } =
          j.val + 7 := by
      intro j i r
      have eqv : { v : V //
          G.connectedComponentMk v = G.connectedComponentMk (Sum.inl ⟨j, i, r⟩) } ≃
          Fin (j.val + 7) :=
        { toFun := fun ⟨v, hv⟩ ↦
            have h1 : G.Reachable (Sum.inl ⟨j, i, r⟩) v := (ConnectedComponent.eq.mp hv).symm
            ((hreach_inl j i r v).mp h1).choose
          invFun := fun r' ↦ ⟨Sum.inl ⟨j, i, r'⟩,
            ConnectedComponent.eq.mpr ((hreach_inl j i r _).mpr ⟨r', rfl⟩).symm⟩
          left_inv := fun ⟨v, hv⟩ ↦ by
            apply Subtype.ext
            exact (((hreach_inl j i r v).mp (ConnectedComponent.eq.mp hv).symm).choose_spec).symm
          right_inv := fun r' ↦ by
            dsimp only
            have hspec := ((hreach_inl j i r (Sum.inl ⟨j, i, r'⟩)).mp
              ((hreach_inl j i r _).mpr ⟨r', rfl⟩)).choose_spec
            exact (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj hspec)).2)).symm }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_inr : ∀ u : Fin 6,
        Nat.card { v : V //
          G.connectedComponentMk v = G.connectedComponentMk (Sum.inr u) } ≤ 6 := by
      intro u
      have hinj : Function.Injective (fun x : { v : V // G.connectedComponentMk v =
          G.connectedComponentMk (Sum.inr u) } ↦
          (hreach_inr u x.1 (ConnectedComponent.eq.mp x.2).symm).choose) := by
        intro x₁ x₂ h12
        dsimp only at h12
        apply Subtype.ext
        have h1 := (hreach_inr u x₁.1 (ConnectedComponent.eq.mp x₁.2).symm).choose_spec
        have h2 := (hreach_inr u x₂.1 (ConnectedComponent.eq.mp x₂.2).symm).choose_spec
        rw [h1, h2, h12]
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective _ hinj
    let z₀ : Fin (j₀.val + 7) := ⟨0, by omega⟩
    let φ : Fin ((b j₀).val + 1) →
        { c : G.ConnectedComponent //
          Nat.card { v : V // G.connectedComponentMk v = c } = j₀.val + 7 } :=
      fun i ↦ ⟨G.connectedComponentMk (Sum.inl ⟨j₀, i, z₀⟩), hcard_inl j₀ i z₀⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun i₁ i₂ h12 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · have hr : G.Reachable (Sum.inl ⟨j₀, i₁, z₀⟩) (Sum.inl ⟨j₀, i₂, z₀⟩) :=
          ConnectedComponent.eq.mp (congrArg Subtype.val h12)
        obtain ⟨r', hr'⟩ := (hreach_inl j₀ i₁ z₀ _).mp hr
        exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (Sum.inl.inj hr'.symm)).2)
      · have hrep : ∃ v, G.connectedComponentMk v = c := Quot.exists_rep c
        obtain ⟨v, rfl⟩ := hrep
        cases v with
        | inr u =>
          have := hcard_inr u
          omega
        | inl x =>
          rcases x with ⟨j, i, r⟩
          have hsz := hcard_inl j i r
          rw [hsz] at hc
          have hjj : j = j₀ := Fin.ext (by omega)
          subst hjj
          refine ⟨i, Subtype.ext ?_⟩
          exact ConnectedComponent.eq.mpr ((hreach_inl j i z₀ _).mpr ⟨r, rfl⟩)
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  funext j₀
  have h1 := card_connectedComponent_size_eq_of_iso e (j₀.val + 7)
  rw [hcount a j₀, hcount a' j₀] at h1
  exact Fin.ext (by omega)

/-- For any bipartite graph `F` and any finite graph `B`, `hom(F, B ⊕g C₆) = hom(F, B ⊕g 2 K₃)`. -/
private lemma homCount_sum_cycleSix_eq_sum_twoK3 {V W : Type*} [Finite V] [Finite W]
    {F : SimpleGraph V} (hFbip : F.IsBipartite) (B : SimpleGraph W) :
    homCount F (B ⊕g SimpleGraph.cycleGraph 6) =
      homCount F (B ⊕g (completeGraph (Fin 3) ⊕g completeGraph (Fin 3))) := by
  classical
  rw [homCount_eq_prod_connectedComponent F _, homCount_eq_prod_connectedComponent F _]
  refine finprod_congr fun c ↦ ?_
  have hconn := connected_induce_connectedComponent F c
  rw [homCount_sum_right_of_connected hconn, homCount_sum_right_of_connected hconn]
  congr 1
  have hFcBip : (F.induce { v : V | F.connectedComponentMk v = c }).IsBipartite :=
    ⟨hFbip.some.comp (SimpleGraph.Embedding.induce _).toHom⟩
  have hK2bip : (completeGraph (Fin 2)).IsBipartite := ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩
  have hpos : 0 < homCount (F.induce { v : V | F.connectedComponentMk v = c })
      (completeGraph (Fin 2)) :=
    Nat.pos_of_ne_zero ((lemma_7_8_a_complete _).mp hFcBip)
  have hprod : homCount (F.induce { v : V | F.connectedComponentMk v = c })
      (tensorProd (SimpleGraph.cycleGraph 6) (completeGraph (Fin 2))) =
    homCount (F.induce { v : V | F.connectedComponentMk v = c })
      (tensorProd (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) (completeGraph (Fin 2))) :=
    homCount_congr Iso.refl (cycleSixTensorProdIsoOfBipartite hK2bip)
  rw [homCount_tensorProd_right, homCount_tensorProd_right] at hprod
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

/-- **Theorem 7.6**: two adaptive `hom` queries cannot determine isomorphism — there are no
`s₀ : ℕ` and `g : ℕ → ℕ` such that `n₀ := hom(F_{s₀}, G) = hom(F_{s₀}, H)` and
`hom(F_{g(n₀)}, G) = hom(F_{g(n₀)}, H)` imply `G ≅ H` for all finite nonempty graphs `G, H`. -/
theorem theorem_7_6 (E : GraphEnumeration) :
    ¬ ∃ (s₀ : ℕ) (g : ℕ → ℕ), ∀ G H : FinGraph,
      let n₀ := homCount (E.enum s₀).graph G.graph
      n₀ = homCount (E.enum s₀).graph H.graph →
      homCount (E.enum (g n₀)).graph G.graph = homCount (E.enum (g n₀)).graph H.graph →
      G.Iso H := by
  classical
  rintro ⟨s₀, g, hdet⟩
  let F := E.enum s₀
  by_cases hFbip : F.graph.IsBipartite
  · -- Case 1: `F` is bipartite. Pigeonhole over star banks `B(a) ⊕g C₆`, then branch on `F'`.
    let k := F.n
    let M := (k + 1) * (k + 7) + 6
    let R := M ^ k + 2
    have hRpos : 0 < R := by dsimp [R]; omega
    let mkG (a : Fin (k + 1) → Fin R) : FinGraph :=
      have : Nonempty ((Σ j : Fin (k + 1), Fin ((a j).val + 1) × Fin (j.val + 7)) ⊕ Fin 6) :=
        ⟨Sum.inr 0⟩
      FinGraph.ofSimpleGraph (starBagGraph a ⊕g SimpleGraph.cycleGraph 6)
    have hmkG_n : ∀ a : Fin (k + 1) → Fin R, (mkG a).n ≤ R * M := fun a ↦ by
      rw [FinGraph.ofSimpleGraph_n, Fintype.card_sum, Fintype.card_fin]
      have h1 := starBagGraph_card_le a
      have hM : R * ((k + 1) * (k + 7)) + 6 ≤ R * ((k + 1) * (k + 7) + 6) := by
        rw [Nat.mul_add R ((k + 1) * (k + 7)) 6]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 6 hRpos) _
      exact le_trans (Nat.add_le_add_right h1 6) hM
    have hhom_lt : ∀ a : Fin (k + 1) → Fin R,
        homCount F.graph (mkG a).graph < (R * M) ^ k + 1 := fun a ↦ by
      have h1 : homCount F.graph (mkG a).graph ≤ (mkG a).n ^ k := by
        simpa [k] using homCount_le_card_pow F.graph (mkG a).graph
      exact Nat.lt_succ_of_le (le_trans h1 (Nat.pow_le_pow_left (hmkG_n a) k))
    have hcard_lt : Fintype.card (Fin ((R * M) ^ k + 1)) <
        Fintype.card (Fin (k + 1) → Fin R) := by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ]
      have hRM : (R * M) ^ k = R ^ k * M ^ k := mul_pow R M k
      have hRk : 1 ≤ R ^ k := Nat.one_le_pow k R hRpos
      have hmul : R ^ k * R = R ^ k * M ^ k + 2 * R ^ k := by
        conv_lhs => rw [show R = M ^ k + 2 from rfl]
        ring
      rw [hRM, hmul]
      omega
    obtain ⟨a₁, a₂, ha_ne, hhom_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun a : Fin (k + 1) → Fin R ↦ (⟨homCount F.graph (mkG a).graph, hhom_lt a⟩ :
        Fin ((R * M) ^ k + 1))) hcard_lt
    have hhomF : homCount F.graph (mkG a₁).graph = homCount F.graph (mkG a₂).graph :=
      congrArg Fin.val hhom_eq
    let n₀ := homCount F.graph (mkG a₁).graph
    let F' := E.enum (g n₀)
    by_cases hF'bip : F'.graph.IsBipartite
    · -- `F'` is bipartite: distinguish `mkG a₁` (`B(a₁) ⊕g C₆`, bipartite) from `B(a₁) ⊕g 2 K₃`.
      have : Nonempty ((Σ j : Fin (k + 1), Fin ((a₁ j).val + 1) × Fin (j.val + 7)) ⊕
          (Fin 3 ⊕ Fin 3)) := ⟨Sum.inr (Sum.inl 0)⟩
      let G' := FinGraph.ofSimpleGraph
        (starBagGraph a₁ ⊕g (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)))
      have e1 := FinGraph.isoOfSimpleGraph (starBagGraph a₁ ⊕g SimpleGraph.cycleGraph 6)
      have e2 := FinGraph.isoOfSimpleGraph
        (starBagGraph a₁ ⊕g (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)))
      have hF_eq : homCount F.graph (mkG a₁).graph = homCount F.graph G'.graph := by
        rw [homCount_congr Iso.refl e1, homCount_congr Iso.refl e2]
        exact homCount_sum_cycleSix_eq_sum_twoK3 hFbip (starBagGraph a₁)
      have hF'_eq : homCount F'.graph (mkG a₁).graph = homCount F'.graph G'.graph := by
        rw [homCount_congr Iso.refl e1, homCount_congr Iso.refl e2]
        exact homCount_sum_cycleSix_eq_sum_twoK3 hF'bip (starBagGraph a₁)
      obtain ⟨eIso⟩ := FinGraph.iso_iff.mp (hdet (mkG a₁) G' hF_eq hF'_eq)
      have hGbip : (mkG a₁).graph.IsBipartite := by
        obtain ⟨cB⟩ := starBagGraph_isBipartite a₁
        obtain ⟨cC⟩ := isBipartite_cycleSix
        let cSum : (starBagGraph a₁ ⊕g SimpleGraph.cycleGraph 6).Coloring (Fin 2) :=
          { toFun := Sum.elim cB cC
            map_rel' := by
              rintro (x | x) (y | y) h
              · exact cB.valid h
              · exact False.elim (by simp at h)
              · exact False.elim (by simp at h)
              · exact cC.valid h }
        exact ⟨cSum.comp e1.toHom⟩
      have hG'bip : G'.graph.IsBipartite := ⟨hGbip.some.comp eIso.symm.toHom⟩
      have h2K3bip : (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).IsBipartite :=
        ⟨(hG'bip.some.comp e2.symm.toHom).comp
          { toFun := Sum.inr, map_rel' := fun h ↦ h }⟩
      exact not_isBipartite_twoK3 h2K3bip
    · -- `F'` is non-bipartite: `mkG a₁` and `mkG a₂` are both bipartite, so `hom(F', ·) = 0`.
      have hbip_mkG : ∀ a : Fin (k + 1) → Fin R, (mkG a).graph.IsBipartite := fun a ↦ by
        obtain ⟨cB⟩ := starBagGraph_isBipartite a
        obtain ⟨cC⟩ := isBipartite_cycleSix
        let cSum : (starBagGraph a ⊕g SimpleGraph.cycleGraph 6).Coloring (Fin 2) :=
          { toFun := Sum.elim cB cC
            map_rel' := by
              rintro (x | x) (y | y) h
              · exact cB.valid h
              · exact False.elim (by simp at h)
              · exact False.elim (by simp at h)
              · exact cC.valid h }
        exact ⟨cSum.comp (FinGraph.isoOfSimpleGraph _).toHom⟩
      have hF'_eq : homCount F'.graph (mkG a₁).graph = homCount F'.graph (mkG a₂).graph := by
        rw [lemma_7_8_e (hbip_mkG a₁) hF'bip, lemma_7_8_e (hbip_mkG a₂) hF'bip]
      obtain ⟨eIso⟩ := FinGraph.iso_iff.mp (hdet (mkG a₁) (mkG a₂) hhomF hF'_eq)
      have eSum : (starBagGraph a₁ ⊕g SimpleGraph.cycleGraph 6) ≃g
          (starBagGraph a₂ ⊕g SimpleGraph.cycleGraph 6) :=
        ((FinGraph.isoOfSimpleGraph _).symm.trans eIso).trans (FinGraph.isoOfSimpleGraph _)
      exact ha_ne (eq_of_iso_starBagGraph_sum_cycleSix eSum)
  · -- Case 2: `F` is non-bipartite, so `hom(F, B) = 0` on all bipartite graphs `B`.
    let F' := E.enum (g 0)
    have hK1bip : (FinGraph.complete 1 Nat.zero_lt_one).graph.IsBipartite :=
      ⟨{ toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim (h (Subsingleton.elim _ _)) }⟩
    have hK2bip : (FinGraph.complete 2 (by omega)).graph.IsBipartite :=
      ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩
    have hE2bip : (FinGraph.edgeless 2 (by omega)).graph.IsBipartite :=
      ⟨{ toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim h }⟩
    by_cases hF'bip : F'.graph.IsBipartite
    · by_cases hF'edge : ∃ u v, F'.graph.Adj u v
      · -- `F'` has an edge: `K₁` and `E₂` are both edgeless, so `hom(F', K₁) = 0 = hom(F', E₂)`.
        have h1 : homCount F.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 :=
          lemma_7_8_e hK1bip hFbip
        have h2 : homCount F.graph (FinGraph.edgeless 2 (by omega)).graph = 0 :=
          lemma_7_8_e hE2bip hFbip
        have h0_K1 : homCount F'.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 := by
          rw [homCount_eq_zero_iff]
          refine ⟨fun f ↦ ?_⟩
          obtain ⟨u, v, huv⟩ := hF'edge
          exact (f.map_rel huv) (Subsingleton.elim _ _)
        have h0_E2 : homCount F'.graph (FinGraph.edgeless 2 (by omega)).graph = 0 := by
          rw [homCount_eq_zero_iff]
          refine ⟨fun f ↦ ?_⟩
          obtain ⟨u, v, huv⟩ := hF'edge
          exact f.map_rel huv
        have hiso := hdet (FinGraph.complete 1 Nat.zero_lt_one) (FinGraph.edgeless 2 (by omega))
          (h1.trans h2.symm) (by rw [h1, h0_K1, h0_E2])
        have hcard := hiso.card_eq
        change 1 = 2 at hcard; omega
      · -- `F'` is edgeless: `E₂` and `K₂` both have 2 vertices, so `hom(F', E₂) = hom(F', K₂)`.
        have h1 : homCount F.graph (FinGraph.edgeless 2 (by omega)).graph = 0 :=
          lemma_7_8_e hE2bip hFbip
        have h2 : homCount F.graph (FinGraph.complete 2 (by omega)).graph = 0 :=
          lemma_7_8_e hK2bip hFbip
        have hF'bot : F'.graph = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; exact fun h ↦ hF'edge ⟨u, v, h⟩
        have hhom_bot : ∀ K : FinGraph, homCount F'.graph K.graph = K.n ^ F'.n := fun K ↦ by
          rw [hF'bot]
          have e : ((⊥ : SimpleGraph (Fin F'.n)) →g K.graph) ≃ (Fin F'.n → Fin K.n) :=
            { toFun := fun f ↦ f
              invFun := fun f ↦ { toFun := f, map_rel' := fun h ↦ False.elim h }
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
        have hiso := hdet (FinGraph.edgeless 2 (by omega)) (FinGraph.complete 2 (by omega))
          (h1.trans h2.symm) (by rw [h1, hhom_bot, hhom_bot]; rfl)
        obtain ⟨eIso⟩ := FinGraph.iso_iff.mp hiso
        have hadj : (FinGraph.complete 2 (by omega)).graph.Adj (0 : Fin 2) (1 : Fin 2) :=
          (by decide : (completeGraph (Fin 2)).Adj 0 1)
        exact (eIso.symm.map_rel_iff.mpr hadj : (FinGraph.edgeless 2 (by omega)).graph.Adj _ _)
    · -- `F'` is non-bipartite: `K₁` and `K₂` are both bipartite, so both queries give `0`.
      have h1 : homCount F.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 :=
        lemma_7_8_e hK1bip hFbip
      have h2 : homCount F.graph (FinGraph.complete 2 (by omega)).graph = 0 :=
        lemma_7_8_e hK2bip hFbip
      have h1' : homCount F'.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 :=
        lemma_7_8_e hK1bip hF'bip
      have h2' : homCount F'.graph (FinGraph.complete 2 (by omega)).graph = 0 :=
        lemma_7_8_e hK2bip hF'bip
      have hiso := hdet (FinGraph.complete 1 Nat.zero_lt_one) (FinGraph.complete 2 (by omega))
        (h1.trans h2.symm) (by rw [h1, h1', h2'])
      have hcard := hiso.card_eq
      change 1 = 2 at hcard; omega

end Papers.lipics_mfcs_2022_32
