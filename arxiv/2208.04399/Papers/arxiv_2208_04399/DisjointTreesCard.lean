module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.NormNum.Prime
public import Papers.arxiv_2208_04399.DisjointTrees

/-!
# Disjoint Edge-Colored Trees via Vertex Count

This module formalizes Section 1.3 and Section 4.3 of `arXiv:2208.04399`, proving the
vertex-count-based disjoint tree packing bound `#U / |V(T)| - λ n / d`
for any edge-colored tree `T` when `#U ≥ |V(T)| * (|V(T)| - 1) * (λ n / d)`, together with a
concrete joint non-vacuity witness on `paleyEdgeLabeling (ZMod 181)` and a `2`-colored `P_4`.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlColored.le_maxDisjointColoredCopies_tree_card`:
  vertex-count lower bound `#U / |V(T)| - λ n / d` for edge-colored trees when
  `#U ≥ |V(T)| (|V(T)| - 1) λ n / d`.
* `Papers.arxiv_2208_04399.pathGraphFourTwoColoring`,
  `Papers.arxiv_2208_04399.paleyEdgeLabeling_zmod_181_pathGraph_four_witness`:
  concrete intended-domain joint non-vacuity witness on `paleyEdgeLabeling (ZMod 181)` with a
  genuinely `2`-colored non-star tree `P_4`.

## Source correspondence

* `main.tex`:
  *  (lines 202–205, 1133–1145):
    `IsNdlColored.le_maxDisjointColoredCopies_tree_card`.

## Formalization Notes

None for this module. Note that `IsNdlColored.le_maxDisjointColoredCopies_tree_card` holds for all
cardinalities `#U` satisfying the threshold without assuming `|V(T)| ∣ |U|`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph

/-! ### 1. Disjoint Colored Trees via Vertex Count -/

section DisjointTreesVertexCount

private def HasBipartiteMatching {V : Type*} (H : SimpleGraph V) (A B : Finset V) (t : ℕ) : Prop :=
  ∃ (a b : Fin t ↪ V), (∀ i : Fin t, a i ∈ A) ∧ (∀ i : Fin t, b i ∈ B) ∧
    (∀ i : Fin t, H.Adj (a i) (b i))

private lemma snoc_injective_of_notMem_image {V : Type*} [DecidableEq V] {t : ℕ}
    (a : Fin t ↪ V) {u : V} (hu : u ∉ Finset.univ.image a) :
    Function.Injective (Fin.snoc a u) := fun i ↦ Fin.lastCases
  (fun j ↦ Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩) hu) j)
  (fun i' j ↦ Fin.lastCases (fun hij ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩) hu)
    (fun j' hij ↦ by
      simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (a.injective hij)) j) i

private lemma exists_max_bipartiteMatching {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (A B : Finset V) :
    ∃ (t : ℕ) (a b : Fin t ↪ V),
      (∀ i : Fin t, a i ∈ A) ∧ (∀ i : Fin t, b i ∈ B) ∧ (∀ i : Fin t, H.Adj (a i) (b i)) ∧
      ∀ u ∈ A \ Finset.univ.image a, ∀ v ∈ B \ Finset.univ.image b, ¬ H.Adj u v := by
  classical
  have h0 : HasBipartiteMatching H A B 0 :=
    ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let t := Nat.findGreatest (HasBipartiteMatching H A B) #A
  obtain ⟨a, b, ha, hb, hadj⟩ := Nat.findGreatest_spec (Nat.zero_le #A) h0
  refine ⟨t, a, b, ha, hb, hadj, fun u hu v hv huv ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huA, hu_not⟩; rcases Finset.mem_sdiff.mp hv with ⟨hvB, hv_not⟩
  have hmore : HasBipartiteMatching H A B (t + 1) :=
    ⟨⟨Fin.snoc a u, snoc_injective_of_notMem_image a hu_not⟩,
      ⟨Fin.snoc b v, snoc_injective_of_notMem_image b hv_not⟩,
      Fin.lastCases (by simpa using huA) (fun i' ↦ by simpa using ha i'),
      Fin.lastCases (by simpa using hvB) (fun i' ↦ by simpa using hb i'),
      Fin.lastCases (by simpa using huv) (fun i' ↦ by simpa using hadj i')⟩
  have ht1_le_A : t + 1 ≤ #A := by
    rw [← Fintype.card_fin t, ← Finset.card_univ, ← Finset.card_image_of_injective _ a.injective,
      ← Finset.card_insert_of_notMem hu_not]
    exact Finset.card_le_card
      (Finset.insert_subset huA (Finset.image_subset_iff.mpr fun i _ ↦ ha i))
  have := Nat.le_findGreatest ht1_le_A hmore; omega

private lemma hasDisjointColoredCopies_of_leaf_matching {V W D : Type*} [Fintype W]
    [DecidableEq W] [DecidableEq V] {G : SimpleGraph V} {C : G.EdgeLabeling D}
    {T : SimpleGraph W} {cT : T.EdgeLabeling D} {U : Finset V} {ℓ x : W}
    (hxℓ : T.Adj x ℓ) (hℓ_uniq : ∀ y : W, T.Adj ℓ y → y = x)
    {k t : ℕ} (f : Fin k → ({w : W // w ≠ ℓ} ↪ V))
    (hf_copy : ∀ i : Fin k,
      IsColoredCopy C (cT.pullback (Embedding.induce ({ℓ} : Set W)ᶜ).toHom) U (f i))
    (hf_disj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)))
    (a b : Fin t ↪ V)
    (ha : ∀ j : Fin t, a j ∈ Finset.univ.image (fun i : Fin k ↦ f i ⟨x, hxℓ.ne⟩))
    (hb : ∀ j : Fin t, b j ∈ U \ Finset.univ.biUnion (fun i : Fin k ↦ Finset.univ.image (f i)))
    (hab : ∀ j : Fin t, (C.labelGraph (cT.get x ℓ hxℓ)).Adj (a j) (b j)) :
    HasDisjointColoredCopies C cT U t := by
  let S : Finset V := Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.image (f i)
  have hidx_ex : ∀ j : Fin t, ∃ i : Fin k, f i ⟨x, hxℓ.ne⟩ = a j := fun j ↦ by
    rcases Finset.mem_image.mp (ha j) with ⟨i, -, hi⟩; exact ⟨i, hi⟩
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    a.injective (by rw [← hidx j₁, ← hidx j₂, h])
  have hmemS : ∀ (i : Fin k) (w : {w : W // w ≠ ℓ}), f i w ∈ S := fun i w ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
  let hFun : Fin t → W → V := fun j w ↦ if hw : w = ℓ then b j else f (idx j) ⟨w, hw⟩
  have hh_inj : ∀ j : Fin t, Function.Injective (hFun j) := fun j w₁ w₂ heq ↦ by
    by_cases hw₁ : w₁ = ℓ <;> by_cases hw₂ : w₂ = ℓ <;>
      simp only [hFun, hw₁, hw₂, ↓reduceDIte] at heq
    · exact hw₁.trans hw₂.symm
    · exact absurd (heq ▸ hmemS (idx j) ⟨w₂, hw₂⟩) (Finset.mem_sdiff.mp (hb j)).2
    · exact absurd (heq.symm ▸ hmemS (idx j) ⟨w₁, hw₁⟩) (Finset.mem_sdiff.mp (hb j)).2
    · exact congrArg Subtype.val ((f (idx j)).injective heq)
  let emb : Fin t → (W ↪ V) := fun j ↦ ⟨hFun j, hh_inj j⟩
  rw [hasDisjointColoredCopies_iff]
  refine ⟨emb, fun j ↦ isColoredCopy_iff.mpr ⟨fun w ↦ ?_, fun u v huv ↦ ?_⟩, fun j₁ j₂ hne ↦ ?_⟩
  · change hFun j w ∈ U; by_cases hw : w = ℓ
    · simp only [hFun, hw, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (hb j)).1
    · simp only [hFun, hw, ↓reduceDIte]; exact (hf_copy (idx j)).mem ⟨w, hw⟩
  · change (C.labelGraph (cT.get u v huv)).Adj (hFun j u) (hFun j v)
    by_cases hu : u = ℓ
    · subst hu; have hvx : v = x := hℓ_uniq v huv; subst hvx
      simp only [hFun, ↓reduceDIte, hxℓ.ne, hidx j]; rw [EdgeLabeling.get_comm]; exact (hab j).symm
    · by_cases hv : v = ℓ
      · subst hv; have hux : u = x := hℓ_uniq u huv.symm; subst hux
        simp only [hFun, ↓reduceDIte, hxℓ.ne, hidx j]; exact hab j
      · simp only [hFun, hu, hv, ↓reduceDIte]
        exact (hf_copy (idx j)).adj (x := ⟨u, hu⟩) (y := ⟨v, hv⟩) huv
  · change Disjoint (Set.range (emb j₁)) (Set.range (emb j₂))
    rw [Set.disjoint_left]; rintro v ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    change hFun j₂ w₂ = hFun j₁ w₁ at hw₂
    by_cases hw₁ : w₁ = ℓ <;> by_cases hw₂' : w₂ = ℓ <;>
      simp only [hFun, hw₁, hw₂', ↓reduceDIte] at hw₂
    · exact hne (b.injective hw₂.symm)
    · exact (Finset.mem_sdiff.mp (hb j₁)).2 (hw₂ ▸ hmemS (idx j₂) ⟨w₂, hw₂'⟩)
    · exact (Finset.mem_sdiff.mp (hb j₂)).2 (hw₂.symm ▸ hmemS (idx j₁) ⟨w₁, hw₁⟩)
    · exact Set.disjoint_left.mp (hf_disj fun h ↦ hne (hidx_inj h))
        ⟨⟨w₁, hw₁⟩, rfl⟩ ⟨⟨w₂, hw₂'⟩, hw₂⟩

private lemma rem_add_div_le_of_mul_add_le_sq {m c r : ℕ} {L : ℝ} (hm : 3 ≤ m) (hr : r < m)
    (hL : 1 < L) (hsq : (c : ℝ) * ((c : ℝ) + (r : ℝ)) ≤ L ^ 2) :
    (c : ℝ) + (r : ℝ) / (m : ℝ) ≤ L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hc0 : c = 0
  · rw [hc0, Nat.cast_zero, zero_add]
    have : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hr); linarith
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hr_le : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
    have hcm : (m : ℝ) ≤ (c : ℝ) * (m : ℝ) := by nlinarith
    have hinner : 0 ≤ (c : ℝ) * (m : ℝ) * ((m : ℝ) - 2) - (r : ℝ) := by nlinarith
    have hdiff : (c : ℝ) * ((c : ℝ) + (r : ℝ)) - ((c : ℝ) + (r : ℝ) / (m : ℝ)) ^ 2 =
        ((r : ℝ) / (m : ℝ) ^ 2) * ((c : ℝ) * (m : ℝ) * ((m : ℝ) - 2) - (r : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    have hle : ((c : ℝ) + (r : ℝ) / (m : ℝ)) ^ 2 ≤ (c : ℝ) * ((c : ℝ) + (r : ℝ)) := by
      nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) / (m : ℝ) ^ 2 by positivity) hinner]
    exact (sq_le_sq₀ (by positivity) (by linarith)).mp (hle.trans hsq)

private lemma le_maxDisjointColoredCopies_tree_card_fin {V D : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ}
    (hC : IsNdlColored C n d lam) (hd : 0 < d) (U : Finset V) :
    ∀ m : ℕ, ∀ (T : SimpleGraph (Fin m)) (_ : T.IsTree) (cT : T.EdgeLabeling D),
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (lam * (n : ℝ) / (d : ℝ)) ≤ (#U : ℝ) →
        (#U : ℝ) / (m : ℝ) - lam * (n : ℝ) / (d : ℝ) ≤
          (maxDisjointColoredCopies C cT U : ℝ) := by
  intro m
  induction m with
  | zero => intro T hT; exact (IsEmpty.false (Classical.choice hT.connected.nonempty)).elim
  | succ m' ih =>
    intro T hT cT hU; classical
    let L : ℝ := lam * (n : ℝ) / (d : ℝ)
    have hL_nn : 0 ≤ L :=
      div_nonneg (mul_nonneg hC.lam_nonneg (Nat.cast_nonneg n)) (Nat.cast_nonneg d)
    rcases m' with _ | m''
    · have : Subsingleton (Fin (0 + 1)) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
      rw [maxDisjointColoredCopies_of_subsingleton]
      simp only [zero_add, Nat.cast_one, div_one]; linarith
    · rcases m'' with _ | m'''
      · have h01 : T.Adj 0 1 := by
          obtain ⟨p, _⟩ := hT.connected.exists_isPath (0 : Fin 2) (1 : Fin 2)
          cases p with
          | @cons _ w _ h0w _ => fin_cases w <;> [exact absurd rfl h0w.ne; exact h0w]
        have hgraph : T = pathGraph 2 := by
          ext u v; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, h01, h01.symm]
        let iso : pathGraph 2 ≃g T :=
          { toEquiv := Equiv.refl (Fin 2)
            map_rel_iff' := by rw [hgraph]; exact fun {_ _} ↦ Iff.rfl }
        have hpull : cT.pullback iso.toHom = constEdgeLabeling (pathGraph 2) (cT.get 0 1 h01) := by
          ext u v huv; have huv' : T.Adj u v := by rwa [hgraph]
          rw [constEdgeLabeling_get]
          fin_cases u <;> fin_cases v <;>
            first | exact absurd rfl huv'.ne | rfl | exact EdgeLabeling.get_comm 0 1 _
        have hbd := hC.le_maxDisjointColoredCopies_edge hd U (cT.get 0 1 h01)
        rw [← hpull, maxDisjointColoredCopies_pullback_iso] at hbd; simpa using hbd
      · have : Nontrivial (Fin (m''' + 3)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp)
        obtain ⟨ℓ, hℓ_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
        obtain ⟨x, hxℓ, hℓ_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hℓ_deg
        have hxℓ' : T.Adj x ℓ := hxℓ.symm; let c : D := cT.get x ℓ hxℓ'
        have hL_gt1 : 1 < L := (hC.labelGraph c).one_lt_lam_mul_div hd
        let S_star : Set (Fin (m''' + 3)) := {ℓ}ᶜ
        have hTstar_tree : (T.induce S_star).IsTree :=
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hℓ_deg,
            (fun _ p hp ↦ hT.isAcyclic (p.map (Embedding.induce S_star).toHom)
              (hp.map Subtype.val_injective))⟩
        have hcard_S : Fintype.card S_star = m''' + 2 := by
          change Fintype.card {w : Fin (m''' + 3) // ¬ (w = ℓ)} = m''' + 2
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
        let eStar : Fin (m''' + 2) ≃ S_star := (Fintype.equivFinOfCardEq hcard_S).symm
        let isoStar : (T.induce S_star).comap eStar ≃g T.induce S_star :=
          { toEquiv := eStar, map_rel_iff' := Iff.rfl }
        have hU_prev : ((m''' + 2 : ℕ) : ℝ) * ((m''' + 2 - 1 : ℕ) : ℝ) * L ≤ (#U : ℝ) :=
          (mul_le_mul_of_nonneg_right (by
            exact_mod_cast (show (m''' + 2) * (m''' + 1) ≤ (m''' + 3) * (m''' + 2) by nlinarith))
            hL_nn).trans hU
        let cT_ind := cT.pullback (Embedding.induce S_star).toHom
        have hih :=
          ih _ (isoStar.isTree_iff.mpr hTstar_tree) (cT_ind.pullback isoStar.toHom) hU_prev
        have : Nonempty S_star := ⟨⟨x, hxℓ'.ne⟩⟩
        rw [maxDisjointColoredCopies_pullback_iso] at hih
        let m : ℕ := m''' + 3; let k : ℕ := #U / m; let r : ℕ := #U % m
        have hdiv_mod : m * k + r = #U := Nat.div_add_mod #U m
        have hr_lt : r < m := Nat.mod_lt #U (by positivity)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hk_le : k ≤ maxDisjointColoredCopies C cT_ind U := by
          have hm1_pos : (0 : ℝ) < ((m''' + 2 : ℕ) : ℝ) := by positivity
          have hk_real : (k : ℝ) ≤ (#U : ℝ) / (m : ℝ) :=
            (le_div_iff₀ hm_pos).mpr (by exact_mod_cast (show k * m ≤ #U by rw [mul_comm]; omega))
          have hgap : L ≤ (#U : ℝ) / ((m''' + 2 : ℕ) : ℝ) - (#U : ℝ) / (m : ℝ) := by
            rw [show (#U : ℝ) / ((m''' + 2 : ℕ) : ℝ) - (#U : ℝ) / (m : ℝ) =
                (#U : ℝ) / ((m : ℝ) * ((m''' + 2 : ℕ) : ℝ)) by
                field_simp [hm_pos.ne', hm1_pos.ne']
                rw [show (m : ℝ) - ((m''' + 2 : ℕ) : ℝ) = 1 by dsimp [m]; push_cast; ring, mul_one],
              le_div_iff₀ (mul_pos hm_pos hm1_pos)]
            have : (m : ℝ) * ((m''' + 2 : ℕ) : ℝ) * L ≤ (#U : ℝ) := hU; linarith
          exact_mod_cast (show (k : ℝ) ≤ (maxDisjointColoredCopies C cT_ind U : ℝ) by linarith)
        obtain ⟨f, hf_copy, hf_disj⟩ :=
          hasDisjointColoredCopies_iff.mp (le_maxDisjointColoredCopies_iff.mp hk_le)
        let S : Finset V := Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.image (f i)
        let A : Finset V := Finset.univ.image fun i : Fin k ↦ f i ⟨x, hxℓ'.ne⟩
        let B : Finset V := U \ S
        have hS_card : #S = k * (m''' + 2) := by
          simpa [S, hcard_S] using card_biUnion_image_of_disjoint_range hf_disj
        have hA_card : #A = k := by
          rw [Finset.card_image_of_injective _
            (injective_eval_of_disjoint_range hf_disj ⟨x, hxℓ'.ne⟩),
            Finset.card_univ, Fintype.card_fin]
        have hB_card : #B = k + r := by
          have h1 := Finset.card_sdiff_add_card_eq_card
            (biUnion_image_subset_of_isColoredCopy hf_copy)
          have h2 : m * k = k * (m''' + 2) + k := by dsimp [m]; ring
          change #B + #S = #U at h1; omega
        obtain ⟨t, a, b, ha, hb, hab, hno_edge⟩ :=
          exists_max_bipartiteMatching (C.labelGraph c) A B
        have ht_le_max : (t : ℝ) ≤ (maxDisjointColoredCopies C cT U : ℝ) := by
          exact_mod_cast le_maxDisjointColoredCopies_iff.mpr
            (hasDisjointColoredCopies_of_leaf_matching hxℓ' hℓ_uniq f hf_copy hf_disj a b ha hb hab)
        let C_rem : Finset V := A \ Finset.univ.image a
        let D_rem : Finset V := B \ Finset.univ.image b
        have hcard_im : ∀ {g : Fin t ↪ V} {X : Finset V}, (∀ i, g i ∈ X) →
            #(X \ Finset.univ.image g) + t = #X := fun {g X} hg ↦ by
          have hsub : (Finset.univ : Finset (Fin t)).image g ⊆ X :=
            Finset.image_subset_iff.mpr fun i _ ↦ hg i
          have h1 := Finset.card_sdiff_add_card_eq_card hsub
          have h2 : #(Finset.univ.image g) = t := by
            rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
          omega
        have hCrem_add : #C_rem + t = k := hA_card ▸ hcard_im ha
        have hDrem_card : #D_rem = #C_rem + r := by
          have : #D_rem + t = #B := hcard_im hb; omega
        have hprod_le : (#C_rem : ℝ) * ((#C_rem : ℝ) + (r : ℝ)) ≤ L ^ 2 := by
          have h := (hC.labelGraph c).card_mul_card_le_of_forall_not_adj hd hno_edge
          rwa [hDrem_card, Nat.cast_add] at h
        have hrem_le_L : (#C_rem : ℝ) + (r : ℝ) / (m : ℝ) ≤ L :=
          rem_add_div_le_of_mul_add_le_sq (by dsimp [m]; omega) hr_lt hL_gt1 hprod_le
        have hdiff_eq : (#U : ℝ) / (m : ℝ) - (t : ℝ) = (#C_rem : ℝ) + (r : ℝ) / (m : ℝ) := by
          have hU_c : (#U : ℝ) = (m : ℝ) * ((#C_rem : ℝ) + (t : ℝ)) + (r : ℝ) := by
            exact_mod_cast (show #U = m * (#C_rem + t) + r by rw [hCrem_add, hdiv_mod])
          rw [hU_c]; field_simp [hm_pos.ne']; ring
        exact (show (#U : ℝ) / (m : ℝ) - L ≤ (maxDisjointColoredCopies C cT U : ℝ) by linarith)

/-- **Disjoint edge-colored trees via vertex count**: for any `(n, d, λ)`-colored graph `C`, any
finite tree `T` on `m = Fintype.card W` vertices with edge-coloring `cT`, and any subset
`U : Finset V` with `m * (m - 1) * (λ n / d) ≤ #U`, the number of pairwise vertex-disjoint
colored copies of `(T, cT)` in `U` is at least `#U / m - λ n / d`. -/
theorem IsNdlColored.le_maxDisjointColoredCopies_tree_card
    {V W D : Type*} [Fintype V] [Nonempty V] [Fintype W] {G : SimpleGraph V}
    {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ} (hC : IsNdlColored C n d lam) (hd : 0 < d)
    {T : SimpleGraph W} (hT : T.IsTree) (cT : T.EdgeLabeling D) (U : Finset V)
    (hU : (Fintype.card W : ℝ) * ((Fintype.card W - 1 : ℕ) : ℝ) *
      (lam * (n : ℝ) / (d : ℝ)) ≤ (#U : ℝ)) :
    (#U : ℝ) / (Fintype.card W : ℝ) - lam * (n : ℝ) / (d : ℝ) ≤
      (maxDisjointColoredCopies C cT U : ℝ) := by
  have : Nonempty W := hT.connected.nonempty
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hbd := le_maxDisjointColoredCopies_tree_card_fin hC hd U (Fintype.card W) _
    (iso.isTree_iff.mpr hT) (cT.pullback iso.toHom) hU
  rwa [maxDisjointColoredCopies_pullback_iso] at hbd

end DisjointTreesVertexCount

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Witness (`ZMod 181`, 2-Colored `P_4`) -/

section ConcreteWitness

/-- A genuine `2`-coloring of the non-star tree `pathGraph 4` assigning `true` to the central edge
`1 ~ 2` and `false` to the outer edges `0 ~ 1` and `2 ~ 3`. -/
def pathGraphFourTwoColoring : (pathGraph 4).EdgeLabeling Bool :=
  EdgeLabeling.mk (fun u v _ ↦ decide (min u v = 1)) (fun u v _ ↦ by rw [min_comm])

/-- Definitional expansion of `pathGraphFourTwoColoring`. -/
theorem pathGraphFourTwoColoring_def :
    pathGraphFourTwoColoring =
      EdgeLabeling.mk (fun u v _ ↦ decide (min u v = 1)) (fun u v _ ↦ by rw [min_comm]) := by rfl

@[simp, grind =] theorem pathGraphFourTwoColoring_get {u v : Fin 4} (h : (pathGraph 4).Adj u v) :
    pathGraphFourTwoColoring.get u v h = decide (min u v = 1) := by rfl

/-- **Joint intended-domain non-vacuity witness**: on `paleyEdgeLabeling (ZMod 181)`
(`181` prime, `181 % 4 = 1`, `n = 181`, `d = 90`, `λ = (√181 + 1) / 2`) with the genuinely
`2`-colored non-star tree `pathGraphFourTwoColoring` on `pathGraph 4`, all hypotheses of both
`IsNdlColored.le_maxDisjointColoredCopies_tree_stringiness` and
`IsNdlColored.le_maxDisjointColoredCopies_tree_card` hold simultaneously on `U = Finset.univ`,
producing concrete positive lower bounds of `15` and `30` pairwise disjoint colored copies
respectively. -/
theorem paleyEdgeLabeling_zmod_181_pathGraph_four_witness :
    have : Fact (Nat.Prime 181) := ⟨by norm_num⟩
    let C := paleyEdgeLabeling (ZMod 181) (by simp)
    let U : Finset (ZMod 181) := Finset.univ
    let lam : ℝ := (Real.sqrt 181 + 1) / 2
    IsNdlColored C 181 90 lam ∧
      (pathGraph 4).IsTree ∧
      (¬ ∃ r : Fin 4, pathGraph 4 = starGraph r) ∧
      pathGraphFourTwoColoring.get 0 1 (by simp [pathGraph_adj]) = false ∧
      pathGraphFourTwoColoring.get 1 2 (by simp [pathGraph_adj]) = true ∧
      pathGraphFourTwoColoring.get 2 3 (by simp [pathGraph_adj]) = false ∧
      stringiness (pathGraph 4) = 6 ∧
      (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) *
          (lam * (181 : ℝ) / (90 : ℝ)) ≤ (#U : ℝ) ∧
      15 ≤ maxDisjointColoredCopies C pathGraphFourTwoColoring U ∧
      30 ≤ maxDisjointColoredCopies C pathGraphFourTwoColoring U := by
  have hp : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  let C := paleyEdgeLabeling (ZMod 181) (by simp)
  let U : Finset (ZMod 181) := Finset.univ
  let lam : ℝ := (Real.sqrt 181 + 1) / 2
  have hC : IsNdlColored C 181 90 lam := isNdlColored_paleyEdgeLabeling_zmod (p := 181) rfl
  have htree := isTree_pathGraph_add_one 3
  have hstr := stringiness_pathGraph_four
  have hU_card : (#U : ℝ) = 181 := by simp [U]
  have hsqrt : Real.sqrt 181 < 27 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hL_lt : lam * (181 : ℝ) / (90 : ℝ) < 5249 / 360 := by dsimp [lam]; linarith
  have hthresh : (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) *
      (lam * (181 : ℝ) / (90 : ℝ)) ≤ (#U : ℝ) := by
    rw [Fintype.card_fin, hU_card]; norm_num; linarith
  have hthm1 := hC.le_maxDisjointColoredCopies_tree_stringiness (by norm_num) htree
    pathGraphFourTwoColoring U
  have hthm12 := hC.le_maxDisjointColoredCopies_tree_card (by norm_num) htree
    pathGraphFourTwoColoring U hthresh
  rw [hU_card, hstr] at hthm1; rw [hU_card, Fintype.card_fin] at hthm12
  have h15 : (15 : ℝ) ≤ (maxDisjointColoredCopies C pathGraphFourTwoColoring U : ℝ) := by linarith
  have h30 : (30 : ℝ) ≤ (maxDisjointColoredCopies C pathGraphFourTwoColoring U : ℝ) := by linarith
  exact ⟨hC, htree, not_exists_pathGraph_four_eq_starGraph, by simp, by simp, by simp,
    hstr, hthresh, by exact_mod_cast h15, by exact_mod_cast h30⟩

end ConcreteWitness

end Papers.arxiv_2208_04399
