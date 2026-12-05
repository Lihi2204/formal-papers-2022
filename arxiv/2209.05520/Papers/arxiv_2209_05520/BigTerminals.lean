module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.BigTerminalsRounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm for Big Terminals Only (Section 4 & Theorem 2)

Formalizes Section 4 (`main.tex:320-405`) and Theorem 2 (`main.tex:127-130`) of
Grandoni–Mathieu–Zhou:

- `lem_big_demands_1` (Lemma 7, `main.tex:356-382`): `opt I' ≤ (1 + δ / 2) * opt I`.
- `lem_big_demands_conversion` (Lemma 9, `main.tex:397-403`):
  `solCost I S ≤ (1 + δ / 2) * solCost I' S`.
- `lem_big_demands_2` (Lemma 8, `main.tex:385-395`): polynomial-time `(1 + η)`-optimal solution
  of `I'` via `algBigTerminals`, together with exact existence of an optimal solution `S'`.
- `lem_big_demands_general_C` & `lem_big_demands` (Lemma 6, `main.tex:325-328`): polynomial-time
  `(1 + ε)`-approximation for big bounded-distance instances (also parameterized by arbitrary
  ratio bound `C ≥ 1` for reuse in Section 5.1).
- `thm_big_demands` (Theorem 2, `main.tex:127-130`): polynomial-time `(1 + ε)`-approximation
  scheme for all big-terminal unsplittable Euclidean CVRP instances for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Lemmas 7, 8, 9, 6 and Theorem 2 (`main.tex:325-405, 127-130`) -/

private theorem filterMap_sum_le {α β : Type*} (f : α → Option β) (g : β → ℝ) (h : α → ℝ)
    (hnn : ∀ a, 0 ≤ h a) (hle : ∀ a b, f a = some b → g b ≤ h a) (l : List α) :
    ((l.filterMap f).map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons, hf, List.map_cons, List.sum_cons]
      linarith [hnn a]
    | some b =>
      simp only [List.filterMap_cons, hf, List.map_cons, List.sum_cons]
      linarith [hle a b hf]

private theorem filterMap_map_sublist {α β γ : Type*} (f : α → Option β) (g : β → γ) (h : α → γ)
    (heq : ∀ a b, f a = some b → g b = h a) (l : List α) :
    ((l.filterMap f).map g).Sublist (l.map h) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons, hf, List.map_cons]
      exact List.Sublist.cons _ ih
    | some b =>
      simp only [List.filterMap_cons, hf, List.map_cons, heq a b hf]
      exact List.Sublist.cons_cons _ ih

/-- **Lemma 7 (`lem:big-demands-1`, `main.tex:356-382`)**:
Moving big terminals to closest polar grid centers and adaptively rounding demands into `G` groups
per center increases the optimal CVRP cost by at most a factor `1 + δ / 2 ≤ 1 + δ`. -/
theorem lem_big_demands_1 {ε_big δ C : ℝ} (hεb : 0 < ε_big) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδb : δ ≤ ε_big) (hC : 1 ≤ C)
    (bp : BigParams) (hrp : bp.rp = RatPolarParams.ofEpsC δ C)
    (hG_ge : (8 * (C + 1) / (δ * ε_big) : ℝ) ≤ (bp.G : ℝ))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbig : AllBig ε_big (x.toInstance hx))
    (hDmin : 0 < (x.toInstance hx).minDist hpos)
    (hDmax : (x.toInstance hx).maxDist hpos ≤ C * (x.toInstance hx).minDist hpos) :
    let dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
    opt (bp.roundedInstance x hx dminHat) ≤ (1 + δ / 2) * opt (x.toInstance hx) := by
  intro dminHat
  set I := x.toInstance hx
  set I' := bp.roundedInstance x hx dminHat
  set Dmin := I.minDist hpos
  set Dmax := I.maxDist hpos
  have hshift : ∀ v : Fin x.2.length, dist (I.pos v) (I'.pos v) ≤ δ ^ 2 * Dmin / 4 :=
    bp.dist_to_roundedInstance_le hδ0 hδ1 hC hrp x hx hpos hDmin hDmax
  obtain ⟨OPT, hOPT_feas, hOPT_cost⟩ := exists_optimal I
  -- Classify each terminal `i < x.2.length` by `(c, g)` and position `j` inside its group.
  let cOf (i : ℕ) : ℕ := bp.typeOf x dminHat i / bp.G
  let gOf (i : ℕ) : ℕ := bp.typeOf x dminHat i % bp.G
  let qc (c : ℕ) : List (ℕ × ℚ) := bp.centerSorted x dminHat c
  let isTop (i : ℕ) : Prop := bp.G ≤ (qc (cOf i)).length ∧ gOf i = bp.G - 1
  -- For every non-top `i < x.2.length`, define its target slot `φ i < x.2.length` in `OPT`.
  have hgroup_info : ∀ i (hi : i < x.2.length),
      cOf i < bp.numCenters ∧ gOf i < bp.G ∧
        (i, (x.2[i]'hi).2) ∈ takeGroup bp.G (qc (cOf i)) (gOf i) := by
    intro i hi
    have hτ_lt : bp.typeOf x dminHat i < bp.numTypes := (bp.typeOf_spec x dminHat hi).1
    have hc_lt : cOf i < bp.numCenters := by
      dsimp only [cOf]; rw [BigParams.numTypes_eq] at hτ_lt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hg_lt : gOf i < bp.G := Nat.mod_lt _ (by have := bp.hG; omega)
    have hdiv : cOf i * bp.G + gOf i = bp.typeOf x dminHat i := by
      dsimp only [cOf, gOf]; have := Nat.div_add_mod (bp.typeOf x dminHat i) bp.G; linarith
    have hmem := (bp.mem_typedGroups_of_typeOf x dminHat hi).1
    have hτ_grp : bp.typeOf x dminHat i < (bp.typedGroups x dminHat).length := by
      rw [bp.typedGroups_length]; exact hτ_lt
    rw [getD_of_lt _ _ hτ_grp] at hmem
    have hge := bp.typedGroups_getElem x dminHat hc_lt hg_lt
    simp only [hdiv] at hge
    rw [hge] at hmem
    exact ⟨hc_lt, hg_lt, hmem⟩
  -- Every `(u, d)` in `takeGroup bp.G (qc c) g` has `u < x.2.length`, `cOf u = c`, `gOf u = g`.
  have hmem_take_info : ∀ c < bp.numCenters, ∀ g < bp.G, ∀ p ∈ takeGroup bp.G (qc c) g,
      ∃ hu : p.1 < x.2.length, p.2 = (x.2[p.1]'hu).2 ∧
        bp.typeOf x dminHat p.1 = c * bp.G + g ∧ cOf p.1 = c ∧ gOf p.1 = g := by
    intro c hc g hg p hp
    have hτ_lt : c * bp.G + g < bp.numTypes := by
      rw [BigParams.numTypes_eq]
      have : (c + 1) * bp.G ≤ bp.numCenters * bp.G := Nat.mul_le_mul_right bp.G (by omega)
      nlinarith
    have hge := bp.typedGroups_getElem x dminHat hc hg
    have hp_b : p.1 ∈ (bp.typedBuckets x dminHat).getD (c * bp.G + g) [] := by
      rw [getD_of_lt _ _ (by rw [bp.typedBuckets_length]; exact hτ_lt)]
      simp only [BigParams.typedBuckets_eq, List.getElem_map]
      rw [hge]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hτ_b : c * bp.G + g < (bp.typedBuckets x dminHat).length := by
      rw [bp.typedBuckets_length]; exact hτ_lt
    have hp_b' : p.1 ∈ (bp.typedBuckets x dminHat)[c * bp.G + g]'hτ_b := by
      rwa [getD_of_lt _ _ hτ_b] at hp_b
    have hu : p.1 < x.2.length := List.mem_range.mp
      ((bp.typedBuckets_flatten_perm x dminHat).mem_iff.mp
        (List.mem_flatten.mpr ⟨_, List.getElem_mem hτ_b, hp_b'⟩))
    have htype : c * bp.G + g = bp.typeOf x dminHat p.1 :=
      (bp.typeOf_spec x dminHat hu).2.2 _ hτ_lt hp_b
    have hp_zi : p ∈ x.2.zipIdx.map fun q => (q.2, q.1.2) :=
      (bp.typedGroups_flatten_perm x dminHat).mem_iff.mp
        (List.mem_flatten.mpr ⟨_, by
          rw [← hge]; exact List.getElem_mem _, hp⟩)
    obtain ⟨q, hq_zi, hp_eq⟩ := List.mem_map.mp hp_zi
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq_zi
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget
    have hp1 : p.1 = k := by rw [← hp_eq, ← hget]
    have hp2 : p.2 = (x.2[k]'hk).2 := by rw [← hp_eq, ← hget]
    subst hp1
    have hGpos : 0 < bp.G := by have := bp.hG; omega
    refine ⟨hu, hp2, htype.symm, ?_, ?_⟩
    · dsimp only [cOf]
      rw [← htype, Nat.mul_comm c bp.G, Nat.mul_add_div hGpos, Nat.div_eq_of_lt hg, add_zero]
    · dsimp only [gOf]
      rw [← htype, Nat.mul_comm c bp.G, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  -- Define `φ : ℕ → ℕ` on non-top terminals `i < x.2.length`.
  classical
  let grpOf (i : ℕ) : List (ℕ × ℚ) := takeGroup bp.G (qc (cOf i)) (gOf i)
  let nextGrpOf (i : ℕ) : List (ℕ × ℚ) := takeGroup bp.G (qc (cOf i)) (gOf i + 1)
  let posInGrp (i : ℕ) : ℕ := (grpOf i |>.map Prod.fst).idxOf i
  let φ (i : ℕ) : ℕ :=
    if bp.G ≤ (qc (cOf i)).length then ((nextGrpOf i).getD (posInGrp i) (0, 0)).1 else i
  -- Key properties of `φ` on `{i < x.2.length | ¬ isTop i}`:
  have hφ_props : ∀ i (hi : i < x.2.length), ¬ isTop i →
      φ i < x.2.length ∧
        I'.posNat i = I'.posNat (φ i) ∧
        I'.demandNat i ≤ I.demandNat (φ i) := by
    intro i hi hntop
    obtain ⟨hc_lt, hg_lt, hmem_g⟩ := hgroup_info i hi
    by_cases hm : bp.G ≤ (qc (cOf i)).length
    · have hg1 : gOf i + 1 < bp.G := by
        have : gOf i ≠ bp.G - 1 := fun h => hntop ⟨hm, h⟩
        omega
      have hi_mem_map : i ∈ (grpOf i).map Prod.fst := List.mem_map.mpr ⟨_, hmem_g, rfl⟩
      have hpos_lt : posInGrp i < (grpOf i).length := by
        simpa [posInGrp] using List.idxOf_lt_length_iff.mpr hi_mem_map
      have hnext_le : (grpOf i).length ≤ (nextGrpOf i).length := by
        dsimp only [grpOf, nextGrpOf]
        rw [takeGroup_length bp.hG _ hg_lt, takeGroup_length bp.hG _ hg1]
        exact groupSize_mono hm
      have hpos_lt2 : posInGrp i < (nextGrpOf i).length := hpos_lt.trans_le hnext_le
      have hφ_eq : φ i = ((nextGrpOf i)[posInGrp i]'hpos_lt2).1 := by
        simp only [φ, hm, ↓reduceIte, getD_of_lt _ _ hpos_lt2]
      have hp_mem : (nextGrpOf i)[posInGrp i]'hpos_lt2 ∈ takeGroup bp.G (qc (cOf i)) (gOf i + 1) :=
        List.getElem_mem hpos_lt2
      obtain ⟨hu0, hu_dem0, _, hu_c0, _⟩ :=
        hmem_take_info (cOf i) hc_lt (gOf i + 1) hg1 _ hp_mem
      have hu : φ i < x.2.length := hφ_eq.symm ▸ hu0
      have hu_dem : ((nextGrpOf i)[posInGrp i]'hpos_lt2).2 = (x.2[φ i]'hu).2 := by
        simpa only [← hφ_eq] using hu_dem0
      have hu_c : cOf (φ i) = cOf i := by simpa only [← hφ_eq] using hu_c0
      refine ⟨hu, ?_, ?_⟩
      · rw [I'.posNat_of_lt hi, I'.posNat_of_lt hu]
        change ratPointToPlane ((bp.typedPositions x.1 dminHat).getD
            (bp.typeOf x dminHat i) x.1) =
          ratPointToPlane ((bp.typedPositions x.1 dminHat).getD
            (bp.typeOf x dminHat (φ i)) x.1)
        have hτ1 := (bp.typeOf_spec x dminHat hi).1
        have hτ2 := (bp.typeOf_spec x dminHat hu).1
        rw [getD_of_lt _ _ (by rw [bp.typedPositions_length]; exact hτ1),
          getD_of_lt _ _ (by rw [bp.typedPositions_length]; exact hτ2)]
        simp only [BigParams.typedPositions_eq, List.getElem_map, List.getElem_range]
        change ratPointToPlane ((bp.centerPoints x.1 dminHat).getD (cOf i) x.1) =
          ratPointToPlane ((bp.centerPoints x.1 dminHat).getD (cOf (φ i)) x.1)
        rw [hu_c]
      · rw [I'.demandNat_of_lt hi, I.demandNat_of_lt hu]
        change (((bp.typedDemands x dminHat).getD (bp.typeOf x dminHat i) 0 : ℚ) : ℝ) ≤
          ((x.2[φ i]'hu).2 : ℝ)
        have hτ1 := (bp.typeOf_spec x dminHat hi).1
        rw [getD_of_lt _ _ (by rw [bp.typedDemands_length]; exact hτ1)]
        simp only [BigParams.typedDemands_eq, List.getElem_map]
        have hdiv : cOf i * bp.G + gOf i = bp.typeOf x dminHat i := by
          dsimp only [cOf, gOf]; have := Nat.div_add_mod (bp.typeOf x dminHat i) bp.G; linarith
        have hge : (bp.typedGroups x dminHat)[bp.typeOf x dminHat i]'(by
            rw [bp.typedGroups_length]; exact hτ1) = grpOf i := by
          simpa [hdiv, grpOf, qc] using bp.typedGroups_getElem x dminHat hc_lt hg_lt
        rw [hge]
        have hne_g : grpOf i ≠ [] := List.ne_nil_of_mem hmem_g
        have hleQ : ((grpOf i).getLastD (0, 0)).2 ≤
            ((nextGrpOf i)[posInGrp i]'hpos_lt2).2 :=
          takeGroup_getLast_le_next bp.hG (sortByKey_pairwise Prod.snd _) hg1 hm hne_g (0, 0) hp_mem
        rw [hu_dem] at hleQ
        exact_mod_cast hleQ
    · -- `m < G`: no rounding at center `cOf i`! `φ i = i` and `grpOf i = [(i, dem i)]`.
      have hφ_eq : φ i = i := by simp [φ, hm]
      rw [hφ_eq]
      refine ⟨hi, rfl, ?_⟩
      rw [I'.demandNat_of_lt hi, I.demandNat_of_lt hi]
      change (((bp.typedDemands x dminHat).getD (bp.typeOf x dminHat i) 0 : ℚ) : ℝ) ≤
        ((x.2[i]'hi).2 : ℝ)
      have hτ1 := (bp.typeOf_spec x dminHat hi).1
      rw [getD_of_lt _ _ (by rw [bp.typedDemands_length]; exact hτ1)]
      simp only [BigParams.typedDemands_eq, List.getElem_map]
      have hdiv : cOf i * bp.G + gOf i = bp.typeOf x dminHat i := by
        dsimp only [cOf, gOf]; have := Nat.div_add_mod (bp.typeOf x dminHat i) bp.G; linarith
      have hge : (bp.typedGroups x dminHat)[bp.typeOf x dminHat i]'(by
          rw [bp.typedGroups_length]; exact hτ1) = grpOf i := by
        simpa [hdiv, grpOf, qc] using bp.typedGroups_getElem x dminHat hc_lt hg_lt
      rw [hge]
      have hlen_g : (grpOf i).length = 1 := by
        dsimp only [grpOf]
        rw [takeGroup_length bp.hG _ hg_lt]
        have hmlt : (qc (cOf i)).length < bp.G := not_le.mp hm
        rw [groupSize_of_lt hmlt]
        have hne : takeGroup bp.G (qc (cOf i)) (gOf i) ≠ [] := List.ne_nil_of_mem hmem_g
        by_cases hgl : gOf i < (qc (cOf i)).length
        · simp [hgl]
        · have h0 : (takeGroup bp.G (qc (cOf i)) (gOf i)).length = 0 := by
            rw [takeGroup_length bp.hG _ hg_lt, groupSize_of_lt hmlt]; simp [hgl]
          exact absurd (List.eq_nil_of_length_eq_zero h0) hne
      obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp hlen_g
      have hmem_g' : (i, (x.2[i]'hi).2) ∈ grpOf i := hmem_g
      rw [ha_eq] at hmem_g' ⊢
      have ha_eq2 : (i, (x.2[i]'hi).2) = a := List.mem_singleton.mp hmem_g'
      rw [← ha_eq2]
      simp
  -- Injectivity of `φ` on non-top terminals `< x.2.length`.
  have hφ_inj : ∀ i₁ (hi₁ : i₁ < x.2.length), ¬ isTop i₁ →
      ∀ i₂ (hi₂ : i₂ < x.2.length), ¬ isTop i₂ → φ i₁ = φ i₂ → i₁ = i₂ := by
    intro i₁ hi₁ hnt₁ i₂ hi₂ hnt₂ heq
    obtain ⟨hc₁, hg₁, hm₁⟩ := hgroup_info i₁ hi₁
    obtain ⟨hc₂, hg₂, hm₂⟩ := hgroup_info i₂ hi₂
    have hcenter_eq : cOf i₁ = cOf i₂ := by
      have hc_img : ∀ i (hi : i < x.2.length), ¬ isTop i → cOf (φ i) = cOf i := by
        intro i hi hnt
        obtain ⟨hc, hg, hmg⟩ := hgroup_info i hi
        by_cases hm : bp.G ≤ (qc (cOf i)).length
        · have hg' : gOf i + 1 < bp.G := by
            have : gOf i ≠ bp.G - 1 := fun h => hnt ⟨hm, h⟩
            omega
          have hmem_map : i ∈ (grpOf i).map Prod.fst := List.mem_map.mpr ⟨_, hmg, rfl⟩
          have hpos_lt : posInGrp i < (grpOf i).length := by
            simpa [posInGrp] using List.idxOf_lt_length_iff.mpr hmem_map
          have hpos_lt2 : posInGrp i < (nextGrpOf i).length :=
            hpos_lt.trans_le (by
              dsimp only [grpOf, nextGrpOf]
              rw [takeGroup_length bp.hG _ hg, takeGroup_length bp.hG _ hg']
              exact groupSize_mono hm)
          have hφ_eq : φ i = ((nextGrpOf i)[posInGrp i]'hpos_lt2).1 := by
            simp only [φ, hm, ↓reduceIte, getD_of_lt _ _ hpos_lt2]
          rw [hφ_eq]
          exact (hmem_take_info (cOf i) hc (gOf i + 1) hg' _ (List.getElem_mem hpos_lt2)).2.2.2.1
        · simp [φ, hm]
      rw [← hc_img i₁ hi₁ hnt₁, ← hc_img i₂ hi₂ hnt₂, heq]
    by_cases hm : bp.G ≤ (qc (cOf i₁)).length
    · have hmlen₂ : bp.G ≤ (qc (cOf i₂)).length := hcenter_eq ▸ hm
      have hg₁' : gOf i₁ + 1 < bp.G := by
        have : gOf i₁ ≠ bp.G - 1 := fun h => hnt₁ ⟨hm, h⟩; omega
      have hg₂' : gOf i₂ + 1 < bp.G := by
        have : gOf i₂ ≠ bp.G - 1 := fun h => hnt₂ ⟨hmlen₂, h⟩; omega
      have hpos₁_g : posInGrp i₁ < (grpOf i₁).length := by
        have hmem : i₁ ∈ (grpOf i₁).map Prod.fst := List.mem_map.mpr ⟨_, hm₁, rfl⟩
        simpa [posInGrp] using List.idxOf_lt_length_iff.mpr hmem
      have hpos₁ : posInGrp i₁ < (nextGrpOf i₁).length :=
        hpos₁_g.trans_le (by
          dsimp only [grpOf, nextGrpOf]
          rw [takeGroup_length bp.hG _ hg₁, takeGroup_length bp.hG _ hg₁']
          exact groupSize_mono hm)
      have hpos₂_g : posInGrp i₂ < (grpOf i₂).length := by
        have hmem : i₂ ∈ (grpOf i₂).map Prod.fst := List.mem_map.mpr ⟨_, hm₂, rfl⟩
        simpa [posInGrp] using List.idxOf_lt_length_iff.mpr hmem
      have hpos₂ : posInGrp i₂ < (nextGrpOf i₂).length :=
        hpos₂_g.trans_le (by
          dsimp only [grpOf, nextGrpOf]
          rw [takeGroup_length bp.hG _ hg₂, takeGroup_length bp.hG _ hg₂']
          exact groupSize_mono hmlen₂)
      have hφ₁ : φ i₁ = ((nextGrpOf i₁)[posInGrp i₁]'hpos₁).1 := by
        simp only [φ, hm, ↓reduceIte, getD_of_lt _ _ hpos₁]
      have hφ₂ : φ i₂ = ((nextGrpOf i₂)[posInGrp i₂]'hpos₂).1 := by
        simp only [φ, hmlen₂, ↓reduceIte, getD_of_lt _ _ hpos₂]
      have hg_img₁ := (hmem_take_info (cOf i₁) hc₁ (gOf i₁ + 1) hg₁' _
        (List.getElem_mem hpos₁)).2.2.2.2
      have hg_img₂ := (hmem_take_info (cOf i₂) hc₂ (gOf i₂ + 1) hg₂' _
        (List.getElem_mem hpos₂)).2.2.2.2
      rw [← hφ₁, heq] at hg_img₁; rw [← hφ₂] at hg_img₂
      have hg_eq : gOf i₁ = gOf i₂ := by omega
      -- Now `nextGrpOf i₁ = nextGrpOf i₂`, and its `.map Prod.fst` is `Nodup`!
      have hnd_next : ((nextGrpOf i₁).map Prod.fst).Nodup := by
        have hsub : ((nextGrpOf i₁).map Prod.fst) =
            (bp.typedBuckets x dminHat)[cOf i₁ * bp.G + (gOf i₁ + 1)]'(by
              rw [bp.typedBuckets_length, BigParams.numTypes_eq]
              have : (cOf i₁ + 1) * bp.G ≤ bp.numCenters * bp.G :=
                Nat.mul_le_mul_right bp.G (by omega)
              nlinarith) := by
          simp only [BigParams.typedBuckets_eq, List.getElem_map]
          rw [bp.typedGroups_getElem x dminHat hc₁ hg₁']
        have hnd_all := bp.typedBuckets_flatten_nodup x dminHat
        have hmem_fl : ((nextGrpOf i₁).map Prod.fst) ∈ bp.typedBuckets x dminHat := by
          rw [hsub]; exact List.getElem_mem _
        exact (List.nodup_flatten.mp hnd_all).1 _ hmem_fl
      have hnext_eq : nextGrpOf i₁ = nextGrpOf i₂ := by
        dsimp only [nextGrpOf]; rw [hcenter_eq, hg_eq]
      have hpos_eq : posInGrp i₁ = posInGrp i₂ := by
        have hget_eq : ((nextGrpOf i₁).map Prod.fst)[posInGrp i₁]'(by simpa using hpos₁) =
            ((nextGrpOf i₁).map Prod.fst)[posInGrp i₂]'(by simpa [hnext_eq] using hpos₂) := by
          simp only [List.getElem_map, ← hφ₁, heq, hφ₂]
          simp [hnext_eq]
        exact (List.Nodup.getElem_inj_iff hnd_next).mp hget_eq
      have hgrp_eq : grpOf i₁ = grpOf i₂ := by
        dsimp only [grpOf]; rw [hcenter_eq, hg_eq]
      have hp1 : posInGrp i₁ < ((grpOf i₁).map Prod.fst).length := by
        simpa using hpos₁_g
      have hp2 : posInGrp i₂ < ((grpOf i₂).map Prod.fst).length := by
        simpa using hpos₂_g
      have h1 := List.getElem_idxOf hp1
      have h2 := List.getElem_idxOf hp2
      change ((grpOf i₁).map Prod.fst)[posInGrp i₁]'hp1 = i₁ at h1
      change ((grpOf i₂).map Prod.fst)[posInGrp i₂]'hp2 = i₂ at h2
      rw [← h1, ← h2]
      simp [hgrp_eq, hpos_eq]
    · have hmlen₂ : ¬ bp.G ≤ (qc (cOf i₂)).length := hcenter_eq ▸ hm
      simpa [φ, hm, hmlen₂] using heq
  -- Partial inverse `ψ : ℕ → Option ℕ` of `φ` on non-top terminals.
  let ψ (u : ℕ) : Option ℕ :=
    if h : ∃ i < x.2.length, ¬ isTop i ∧ φ i = u then some h.choose else none
  have hψ_spec : ∀ u i, ψ u = some i ↔ i < x.2.length ∧ ¬ isTop i ∧ φ i = u := by
    intro u i
    constructor
    · intro h
      dsimp only [ψ] at h
      split_ifs at h with hex
      · have heq : hex.choose = i := Option.some.inj h
        subst heq; exact hex.choose_spec
    · rintro ⟨hi, hnt, hφ⟩
      have hex : ∃ j < x.2.length, ¬ isTop j ∧ φ j = u := ⟨i, hi, hnt, hφ⟩
      dsimp only [ψ]
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      obtain ⟨hj, hntj, hφj⟩ := hex.choose_spec
      exact hφ_inj _ hj hntj i hi hnt (hφj.trans hφ.symm)
  -- Build `S_round = S_sub ++ S_top`
  let S_sub : CVRPSolution := (OPT.map fun t => t.filterMap ψ).filter fun t => !t.isEmpty
  let topList : List ℕ := (List.range x.2.length).filter fun i => decide (isTop i)
  let nonTopList : List ℕ := (List.range x.2.length).filter fun i => !decide (isTop i)
  let S_top : CVRPSolution := topList.map fun i => [i]
  let S_round : CVRPSolution := S_sub ++ S_top
  have hfeas_round : Feasible I' S_round := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with hsub | htop
      · have hne := (List.mem_filter.mp hsub).2
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne; exact hne
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htop; simp
    · rw [List.flatten_append]
      have hsub_fl : S_sub.flatten = OPT.flatten.filterMap ψ := by
        dsimp only [S_sub]
        have hflt_ne : ∀ L : List (List ℕ), (L.filter fun t => !t.isEmpty).flatten = L.flatten := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih => cases t <;> simp [ih]
        rw [hflt_ne]
        have hgen : ∀ L : List (List ℕ),
            (L.map (List.filterMap ψ)).flatten = L.flatten.filterMap ψ := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.filterMap_append, ih]
        exact hgen OPT
      have htop_fl : S_top.flatten = topList := by
        dsimp only [S_top]
        have hgen : ∀ L : List ℕ, (L.map fun i => [i]).flatten = L := by
          intro L; induction L with
          | nil => simp
          | cons a as ih => simp [ih]
        exact hgen topList
      have hp_sub : (OPT.flatten.filterMap ψ).Perm nonTopList := by
        have hp1 : (OPT.flatten.filterMap ψ).Perm ((List.range x.2.length).filterMap ψ) :=
          hOPT_feas.covers_exact.filterMap ψ
        refine hp1.trans ?_
        rw [List.perm_iff_count]
        intro i
        have hcnt_fm : ∀ (L : List ℕ),
            (L.filterMap ψ).count i = (L.filter fun u => decide (ψ u = some i)).length := by
          intro L; induction L with
          | nil => simp
          | cons u us ih =>
            cases hψu : ψ u with
            | none => simp [hψu, ih]
            | some j =>
              by_cases hj : j = i
              · subst hj; simp [hψu, ih, Nat.add_comm]
              · simp [hψu, hj, ih]
        rw [hcnt_fm]
        by_cases hi : i < x.2.length ∧ ¬ isTop i
        · have hmem_nt : i ∈ nonTopList :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hi.1, by simp [hi.2]⟩
          have hnd_nt : nonTopList.Nodup := List.nodup_range.filter _
          rw [List.Nodup.count hnd_nt]; simp only [hmem_nt, ↓reduceIte]
          have hφ_lt := (hφ_props i hi.1 hi.2).1
          have hflt_eq : ((List.range x.2.length).filter fun u => decide (ψ u = some i)) =
              ((List.range x.2.length).filter fun u => decide (u = φ i)) :=
            List.filter_congr fun u _ => by
              simp only [hψ_spec, hi.1, hi.2, not_false_eq_true, true_and, eq_comm]
          rw [hflt_eq]
          have hcnt_r : ((List.range x.2.length).filter fun u => decide (u = φ i)).length =
              (List.range x.2.length).count (φ i) := by
            rw [List.count_eq_length_filter]; congr 1
          rw [hcnt_r, List.Nodup.count List.nodup_range]
          simp only [List.mem_range, hφ_lt, ↓reduceIte]
        · have hnot_nt : i ∉ nonTopList := fun hm => by
            have h1 := List.mem_range.mp (List.mem_filter.mp hm).1
            have h2 := (List.mem_filter.mp hm).2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
            exact hi ⟨h1, h2⟩
          rw [List.count_eq_zero.mpr hnot_nt]
          refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun u _ => ?_)
          simp only [decide_eq_true_eq, hψ_spec]
          intro h; exact hi ⟨h.1, h.2.1⟩
      have hp_all : (nonTopList ++ topList).Perm (List.range x.2.length) := by
        dsimp only [nonTopList, topList]
        have hgen : ∀ (L : List ℕ) (p : ℕ → Bool),
            (L.filter (fun a => !p a) ++ L.filter p).Perm L := by
          intro L p; induction L with
          | nil => simp
          | cons a as ih =>
            cases hpa : p a <;>
              simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
                Bool.false_eq_true, List.cons_append]
            · exact ih.cons a
            · exact List.perm_middle.trans (ih.cons a)
        exact hgen _ _
      rw [hsub_fl, htop_fl]
      exact (hp_sub.append_right topList).trans hp_all
    · intro t ht
      rcases List.mem_append.mp ht with hsub | htop
      · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hsub).1
        rw [tourDemand_eq]
        have hle := filterMap_sum_le ψ I'.demandNat I.demandNat I.demandNat_nonneg
          (fun u i hψu => by
            obtain ⟨hi, hnt, rfl⟩ := (hψ_spec u i).mp hψu
            exact (hφ_props i hi hnt).2.2) t0
        have hcap := hOPT_feas.cap t0 ht0
        rw [tourDemand_eq] at hcap
        exact hle.trans hcap
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htop
        rw [tourDemand_singleton]
        exact I'.demandNat_le_one i
  -- Cost bound on `S_sub`
  have hcost_sub : solCost I' S_sub ≤ (1 + δ / 4) * opt I := by
    rw [← hOPT_cost]
    dsimp only [S_sub]
    have hflt_sum : ∀ L : List (List ℕ),
        solCost I' (L.filter fun t => !t.isEmpty) = solCost I' L := by
      intro L; induction L with
      | nil => simp
      | cons t ts ih => cases t <;> simp [solCost_cons, tourCost_nil, ih]
    rw [hflt_sum, solCost_eq, solCost_eq, list_sum_mul_left_real, List.map_map, List.map_map]
    refine List.sum_le_sum fun t ht => ?_
    simp only [Function.comp_apply]
    have hsublist : ((t.filterMap ψ).map I'.posNat).Sublist (t.map I'.posNat) :=
      filterMap_map_sublist ψ I'.posNat I'.posNat
        (fun u i hψu => by
          obtain ⟨hi, hnt, rfl⟩ := (hψ_spec u i).mp hψu
          exact (hφ_props i hi hnt).2.1) t
    have h1 : tourCost I' (t.filterMap ψ) ≤ tourCost I' t := by
      rw [tourCost_eq, tourCost_eq]; exact tourCostPoints_sublist_le hsublist
    have hmove : tourCost I' t ≤ tourCost I t + (δ ^ 2 * Dmin / 2) * (t.length : ℝ) := by
      rw [tourCost_eq, tourCost_eq]
      have hm := tourCostPoints_move_le (O := I.depot) (l₁ := t.map I'.posNat)
        (l₂ := t.map I.posNat) (by simp)
      have hzip_le : (((t.map I'.posNat).zip (t.map I.posNat)).map fun p => dist p.1 p.2).sum ≤
          (t.length : ℝ) * (δ ^ 2 * Dmin / 4) := by
        have hze : ((t.map I'.posNat).zip (t.map I.posNat)).map (fun p => dist p.1 p.2) =
            t.map fun i => dist (I'.posNat i) (I.posNat i) := by
          refine List.ext_getElem (by simp) fun k h1 h2 => by simp
        rw [hze]
        have hle : (t.map fun i => dist (I'.posNat i) (I.posNat i)).sum ≤
            (t.map fun _ => δ ^ 2 * Dmin / 4).sum :=
          List.sum_le_sum fun i hi => by
            have hilt := hOPT_feas.mem_lt ht hi
            rw [I'.posNat_of_lt hilt, I.posNat_of_lt hilt, dist_comm]
            exact hshift ⟨i, hilt⟩
        simpa [List.sum_replicate, nsmul_eq_mul] using hle
      have hdep : I'.depot = I.depot := rfl
      rw [hdep]
      linarith
    have hlen_le : (t.length : ℝ) ≤ 1 / ε_big := by
      have hfl := BigParams.tour_len_le_of_allBig hεb hbig hOPT_feas ht
      exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity))
    have htour_ge : 2 * Dmin ≤ tourCost I t := by
      obtain ⟨i, xs, rfl⟩ := List.exists_cons_of_ne_nil (hOPT_feas.nonempty_tours t ht)
      have hilt := hOPT_feas.mem_lt ht List.mem_cons_self
      have hd : Dmin ≤ dist (I.posNat i) I.depot := by
        rw [I.posNat_of_lt hilt]
        exact (I.minDist_le hpos ⟨i, hilt⟩).trans_eq (I.depotDist_eq ⟨i, hilt⟩)
      have h2 := two_mul_dist_le_tourCostPoints (O := I.depot)
        (pts := (i :: xs).map I.posNat) (List.mem_map_of_mem List.mem_cons_self)
      rw [tourCost_eq]
      linarith
    have hdelta : (δ ^ 2 * Dmin / 2) * (t.length : ℝ) ≤ (δ / 4) * tourCost I t := by
      have h1' : (δ ^ 2 * Dmin / 2) * (t.length : ℝ) ≤ (δ ^ 2 * Dmin / 2) * (1 / ε_big) :=
        mul_le_mul_of_nonneg_left hlen_le (by positivity)
      have h2' : δ ^ 2 / ε_big ≤ δ := by
        rw [div_le_iff₀ hεb]; nlinarith
      have h3' : (δ ^ 2 * Dmin / 2) * (1 / ε_big) = (δ ^ 2 / ε_big) * (Dmin / 2) := by ring
      have h4' : (δ ^ 2 / ε_big) * (Dmin / 2) ≤ δ * (Dmin / 2) :=
        mul_le_mul_of_nonneg_right h2' (by positivity)
      nlinarith
    linarith
  -- Cost bound on `S_top`
  have hcost_top : solCost I' S_top ≤ (δ / 4) * opt I := by
    have hsingle : ∀ i ∈ topList, tourCost I' [i] ≤ 2 * (C + 1) * Dmin := by
      intro i hi
      have hilt : i < x.2.length := List.mem_range.mp (List.mem_filter.mp hi).1
      rw [tourCost_singleton, I'.posNat_of_lt hilt]
      have htri : dist (I'.pos ⟨i, hilt⟩) I.depot ≤
          dist (I'.pos ⟨i, hilt⟩) (I.pos ⟨i, hilt⟩) + dist (I.pos ⟨i, hilt⟩) I.depot :=
        dist_triangle _ _ _
      have hs := hshift ⟨i, hilt⟩
      rw [dist_comm] at hs
      have hm : dist (I.pos ⟨i, hilt⟩) I.depot ≤ C * Dmin :=
        (I.depotDist_eq ⟨i, hilt⟩).symm.trans_le ((I.le_maxDist hpos ⟨i, hilt⟩).trans hDmax)
      have hδsq : δ ^ 2 / 4 ≤ 1 := by nlinarith
      have h1 : δ ^ 2 * Dmin / 4 ≤ Dmin := by nlinarith
      have hdep : I'.depot = I.depot := rfl
      rw [hdep]
      have hdist_le : dist (I'.pos ⟨i, hilt⟩) I.depot ≤ (C + 1) * Dmin := by
        calc dist (I'.pos ⟨i, hilt⟩) I.depot
            ≤ dist (I'.pos ⟨i, hilt⟩) (I.pos ⟨i, hilt⟩) + dist (I.pos ⟨i, hilt⟩) I.depot := htri
          _ ≤ Dmin + C * Dmin := add_le_add (hs.trans h1) hm
          _ = (C + 1) * Dmin := by ring
      linarith
    have hsum_top : solCost I' S_top ≤ (topList.length : ℝ) * (2 * (C + 1) * Dmin) := by
      dsimp only [S_top]
      rw [solCost_eq, List.map_map]
      dsimp only [Function.comp_def]
      have hle : (topList.map fun i => tourCost I' [i]).sum ≤
          (topList.map fun _ => 2 * (C + 1) * Dmin).sum :=
        List.sum_le_sum fun i hi => hsingle i hi
      simpa [List.sum_replicate, nsmul_eq_mul] using hle
    -- Count `topList.length ≤ 2 * x.2.length / bp.G`
    have htop_card : (topList.length : ℝ) ≤ 2 * (x.2.length : ℝ) / (bp.G : ℝ) := by
      -- Partition `topList` by `c ∈ List.range bp.numCenters`
      have hsub_cnt : ∀ c < bp.numCenters,
          ((topList.filter fun i => decide (cOf i = c)).length : ℝ) ≤
            2 * ((qc c).length : ℝ) / (bp.G : ℝ) := by
        intro c hc
        by_cases hm : bp.G ≤ (qc c).length
        · have hsub_lst : ∀ i ∈ topList.filter fun i => decide (cOf i = c),
              i ∈ (takeGroup bp.G (qc c) (bp.G - 1)).map Prod.fst := by
            intro i hi
            have hi_top := (List.mem_filter.mp hi).1
            have hc_eq : cOf i = c := of_decide_eq_true (List.mem_filter.mp hi).2
            have hi_lt : i < x.2.length := List.mem_range.mp (List.mem_filter.mp hi_top).1
            have htop_i : isTop i := of_decide_eq_true (List.mem_filter.mp hi_top).2
            have hmem := (hgroup_info i hi_lt).2.2
            rw [hc_eq, htop_i.2] at hmem
            exact List.mem_map.mpr ⟨_, hmem, rfl⟩
          have hnd_flt : (topList.filter fun i => decide (cOf i = c)).Nodup :=
            (List.nodup_range.filter _).filter _
          have hcard_le : (topList.filter fun i => decide (cOf i = c)).length ≤
              (takeGroup bp.G (qc c) (bp.G - 1)).length := by
            have h1 : (topList.filter fun i => decide (cOf i = c)).length ≤
                ((takeGroup bp.G (qc c) (bp.G - 1)).map Prod.fst).toFinset.card := by
              rw [← List.toFinset_card_of_nodup hnd_flt]
              exact Finset.card_le_card fun a ha =>
                List.mem_toFinset.mpr (hsub_lst a (List.mem_toFinset.mp ha))
            exact h1.trans (List.toFinset_card_le _ |>.trans (by simp))
          rw [takeGroup_length bp.hG _ (by have := bp.hG; omega)] at hcard_le
          exact (Nat.cast_le.mpr hcard_le).trans (groupSize_last_real_le bp.hG hm)
        · have hnil : topList.filter (fun i => decide (cOf i = c)) = [] :=
            List.filter_eq_nil_iff.mpr fun i hi => by
              simp only [decide_eq_true_eq]
              intro hc_eq
              have htop_i : isTop i := of_decide_eq_true (List.mem_filter.mp hi).2
              exact hm (hc_eq ▸ htop_i.1)
          rw [hnil]; simp only [List.length_nil, Nat.cast_zero]; positivity
      -- Sum `topList.length = ∑_{c < numCenters} (topList.filter (cOf = c)).length`
      have htop_sum : (topList.length : ℝ) =
          ((List.range bp.numCenters).map fun c =>
            ((topList.filter fun i => decide (cOf i = c)).length : ℝ)).sum := by
        have hperm : topList.Perm ((List.range bp.numCenters).flatMap fun c =>
            topList.filter fun i => decide (cOf i = c)) := by
          rw [List.perm_iff_count]
          intro i
          have hsum : ∀ R : List ℕ,
              (R.flatMap fun c => topList.filter fun x => decide (cOf x = c)).count i =
                (R.map fun c => (topList.filter fun x => decide (cOf x = c)).count i).sum := by
            intro R; induction R with
            | nil => simp
            | cons a as ih => simp [List.count_append, ih]
          rw [hsum]
          by_cases hi : i ∈ topList
          · have hi_lt := List.mem_range.mp (List.mem_filter.mp hi).1
            have hc_lt := (hgroup_info i hi_lt).1
            have hterm : ∀ c ∈ List.range bp.numCenters,
                (topList.filter fun x => decide (cOf x = c)).count i =
                  if c = cOf i then topList.count i else 0 := by
              intro c _; by_cases h1 : c = cOf i
              · subst h1; simp [List.count_filter]
              · simp only [h1, ↓reduceIte, List.count_eq_zero]
                intro hmem; exact h1 (of_decide_eq_true (List.mem_filter.mp hmem).2).symm
            rw [← List.sum_toFinset _ List.nodup_range,
              Finset.sum_congr rfl (fun c hc => hterm c (List.mem_toFinset.mp hc)),
              Finset.sum_ite_eq' (List.range bp.numCenters).toFinset (cOf i)]
            simp [List.mem_toFinset, hc_lt]
          · have hzero : ∀ c ∈ List.range bp.numCenters,
                (topList.filter fun x => decide (cOf x = c)).count i = 0 := fun c _ =>
              List.count_eq_zero.mpr fun hmem => hi (List.mem_filter.mp hmem).1
            rw [← List.sum_toFinset _ List.nodup_range,
              Finset.sum_congr rfl (fun c hc => hzero c (List.mem_toFinset.mp hc)),
              Finset.sum_const_zero, List.count_eq_zero.mpr hi]
        have hlen := hperm.length_eq
        rw [List.length_flatMap] at hlen
        have hcast : (topList.length : ℝ) =
            ((((List.range bp.numCenters).map fun c =>
              (topList.filter fun i => decide (cOf i = c)).length).sum : ℕ) : ℝ) := by
          exact_mod_cast hlen
        rw [hcast, Nat.cast_list_sum, List.map_map]; rfl
      have hqc_sum : ((List.range bp.numCenters).map fun c => ((qc c).length : ℝ)).sum =
          (x.2.length : ℝ) := by
        have hflat : (bp.typedGroups x dminHat).flatten =
            (List.range bp.numCenters).flatMap qc := by
          rw [BigParams.typedGroups_eq]
          have hfl_fm : ∀ (L : List ℕ) (f : ℕ → List (List (ℕ × ℚ))),
              (L.flatMap f).flatten = L.flatMap fun a => (f a).flatten := by
            intro L f; induction L with
            | nil => simp
            | cons a as ih => simp only [List.flatMap_cons, List.flatten_append, ih]
          rw [hfl_fm]
          refine List.flatMap_congr fun c _ => takeGroup_flatten_eq bp.hG _
        have hlen := (bp.typedGroups_flatten_perm x dminHat).length_eq
        rw [hflat, List.length_flatMap] at hlen
        simp only [List.length_map, List.length_zipIdx] at hlen
        have hcast : ((((List.range bp.numCenters).map fun c => (qc c).length).sum : ℕ) : ℝ) =
            (x.2.length : ℝ) := by exact_mod_cast hlen
        rw [Nat.cast_list_sum, List.map_map] at hcast
        exact hcast
      rw [htop_sum]
      calc ((List.range bp.numCenters).map fun c =>
              ((topList.filter fun i => decide (cOf i = c)).length : ℝ)).sum
          ≤ ((List.range bp.numCenters).map fun c => 2 * ((qc c).length : ℝ) / (bp.G : ℝ)).sum :=
            List.sum_le_sum fun c hc => hsub_cnt c (List.mem_range.mp hc)
        _ = (2 / (bp.G : ℝ)) *
              ((List.range bp.numCenters).map fun c => ((qc c).length : ℝ)).sum := by
            rw [list_sum_mul_left_real, List.map_map]
            congr 1; refine List.map_congr_left fun c _ => by simp only [Function.comp_apply]; ring
        _ = 2 * (x.2.length : ℝ) / (bp.G : ℝ) := by rw [hqc_sum]; ring
    have hopt_lower : 2 * Dmin * ((x.2.length : ℝ) * ε_big) ≤ opt I := by
      have h1 : ∑ _v : Fin I.n, Dmin * ε_big ≤ ∑ v : Fin I.n, I.depotDist v * I.demand v :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul (I.minDist_le hpos v) (hbig v) hεb.le (I.depotDist_nonneg v)
      have hsum_c : ∑ _v : Fin I.n, Dmin * ε_big = (x.2.length : ℝ) * (Dmin * ε_big) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        rfl
      have h2 := sum_two_mul_dist_mul_demand_le_opt I
      linarith
    have hGpos : (0 : ℝ) < (bp.G : ℝ) := by exact_mod_cast bp.hG
    have hcoef : 2 * (C + 1) / ((bp.G : ℝ) * ε_big) ≤ δ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      rw [div_le_iff₀ (by positivity)] at hG_ge
      nlinarith
    have h1 : (topList.length : ℝ) * (2 * (C + 1) * Dmin) ≤
        (2 * (x.2.length : ℝ) / (bp.G : ℝ)) * (2 * (C + 1) * Dmin) :=
      mul_le_mul_of_nonneg_right htop_card (by positivity)
    have h2 : (2 * (x.2.length : ℝ) / (bp.G : ℝ)) * (2 * (C + 1) * Dmin) =
        (2 * (C + 1) / ((bp.G : ℝ) * ε_big)) * (2 * Dmin * ((x.2.length : ℝ) * ε_big)) := by
      field_simp [hGpos.ne', hεb.ne']
    have h3 : (2 * (C + 1) / ((bp.G : ℝ) * ε_big)) * (2 * Dmin * ((x.2.length : ℝ) * ε_big)) ≤
        (δ / 4) * opt I :=
      mul_le_mul hcoef hopt_lower (by positivity) (by positivity)
    linarith
  have htotal : solCost I' S_round ≤ (1 + δ / 2) * opt I := by
    dsimp only [S_round]
    rw [solCost_append]
    linarith
  exact (opt_le_solCost hfeas_round).trans htotal

/-- **Lemma 9 (`lem:big-demands-conversion`, `main.tex:397-403`)**:
Moving every terminal in a feasible solution `S'` of the rounded instance `I'` back to its
original position in `I` preserves feasibility and increases cost by at most `(1 + δ / 2)`. -/
theorem lem_big_demands_conversion {ε_big δ C : ℝ} (hεb : 0 < ε_big) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδb : δ ≤ ε_big) (hC : 1 ≤ C)
    (bp : BigParams) (hrp : bp.rp = RatPolarParams.ofEpsC δ C)
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbig : AllBig ε_big (x.toInstance hx))
    (hDmin : 0 < (x.toInstance hx).minDist hpos)
    (hDmax : (x.toInstance hx).maxDist hpos ≤ C * (x.toInstance hx).minDist hpos)
    {S' : CVRPSolution}
    (hS' : Feasible (bp.roundedInstance x hx (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))) S') :
    let dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
    Feasible (x.toInstance hx) S' ∧
      solCost (x.toInstance hx) S' ≤
        (1 + δ / 2) * solCost (bp.roundedInstance x hx dminHat) S' := by
  intro dminHat
  set I := x.toInstance hx
  set I' := bp.roundedInstance x hx dminHat
  set Dmin := I.minDist hpos
  have hfeas_I : Feasible I S' := bp.feasible_of_feasible_rounded x hx dminHat hS'
  have hshift : ∀ v : Fin x.2.length, dist (I.pos v) (I'.pos v) ≤ δ ^ 2 * Dmin / 4 :=
    bp.dist_to_roundedInstance_le hδ0 hδ1 hC hrp x hx hpos hDmin hDmax
  refine ⟨hfeas_I, ?_⟩
  rw [solCost_eq, solCost_eq, list_sum_mul_left_real, List.map_map]
  refine List.sum_le_sum fun t ht => ?_
  simp only [Function.comp_apply]
  have hmove : tourCost I t ≤ tourCost I' t + (δ ^ 2 * Dmin / 2) * (t.length : ℝ) := by
    rw [tourCost_eq, tourCost_eq]
    have hm := tourCostPoints_move_le (O := I.depot) (l₁ := t.map I.posNat)
      (l₂ := t.map I'.posNat) (by simp)
    have hzip_le : (((t.map I.posNat).zip (t.map I'.posNat)).map fun p => dist p.1 p.2).sum ≤
        (t.length : ℝ) * (δ ^ 2 * Dmin / 4) := by
      have hze : ((t.map I.posNat).zip (t.map I'.posNat)).map (fun p => dist p.1 p.2) =
          t.map fun i => dist (I.posNat i) (I'.posNat i) := by
        refine List.ext_getElem (by simp) fun k h1 h2 => by simp
      rw [hze]
      have hle : (t.map fun i => dist (I.posNat i) (I'.posNat i)).sum ≤
          (t.map fun _ => δ ^ 2 * Dmin / 4).sum :=
        List.sum_le_sum fun i hi => by
          have hilt := hS'.mem_lt ht hi
          rw [I.posNat_of_lt hilt, I'.posNat_of_lt hilt]
          exact hshift ⟨i, hilt⟩
      simpa [List.sum_replicate, nsmul_eq_mul] using hle
    have hdep : I'.depot = I.depot := rfl
    rw [hdep]
    linarith
  have hlen_le : (t.length : ℝ) ≤ 1 / ε_big :=
    (Nat.cast_le.mpr (BigParams.tour_len_le_of_allBig hεb hbig hfeas_I ht)).trans
      (Nat.floor_le (by positivity))
  have htour'_ge : (3 / 2) * Dmin ≤ tourCost I' t := by
    obtain ⟨i, xs, rfl⟩ := List.exists_cons_of_ne_nil (hS'.nonempty_tours t ht)
    have hilt := hS'.mem_lt ht List.mem_cons_self
    have htri : dist (I.pos ⟨i, hilt⟩) I.depot ≤
        dist (I.pos ⟨i, hilt⟩) (I'.pos ⟨i, hilt⟩) + dist (I'.pos ⟨i, hilt⟩) I.depot :=
      dist_triangle _ _ _
    have hd_min : Dmin ≤ dist (I.pos ⟨i, hilt⟩) I.depot :=
      (I.minDist_le hpos ⟨i, hilt⟩).trans_eq (I.depotDist_eq ⟨i, hilt⟩)
    have hs := hshift ⟨i, hilt⟩
    have hδsq1 : δ ^ 2 ≤ 1 := by nlinarith
    have hδsq : δ ^ 2 * Dmin / 4 ≤ Dmin / 4 := by nlinarith
    have hdist_ge : (3 / 4) * Dmin ≤ dist (I'.pos ⟨i, hilt⟩) I.depot := by
      have hsum : dist (I.pos ⟨i, hilt⟩) (I'.pos ⟨i, hilt⟩) ≤ Dmin / 4 := hs.trans hδsq
      linarith
    have hd' : (3 / 4) * Dmin ≤ dist (I'.posNat i) I'.depot := by
      rw [I'.posNat_of_lt hilt]
      exact hdist_ge
    have h2 := two_mul_dist_le_tourCostPoints (O := I'.depot)
      (pts := (i :: xs).map I'.posNat) (List.mem_map_of_mem List.mem_cons_self)
    rw [tourCost_eq]
    linarith
  have hdelta : (δ ^ 2 * Dmin / 2) * (t.length : ℝ) ≤ (δ / 2) * tourCost I' t := by
    have h1 : (δ ^ 2 * Dmin / 2) * (t.length : ℝ) ≤ (δ ^ 2 * Dmin / 2) * (1 / ε_big) :=
      mul_le_mul_of_nonneg_left hlen_le (by positivity)
    have h2 : δ ^ 2 / ε_big ≤ δ := by rw [div_le_iff₀ hεb]; nlinarith
    have h3 : (δ ^ 2 * Dmin / 2) * (1 / ε_big) = (δ ^ 2 / ε_big) * (Dmin / 2) := by ring
    have h4 : (δ ^ 2 / ε_big) * (Dmin / 2) ≤ δ * (Dmin / 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  linarith

/-- **Lemma 8 (`lem:big-demands-2`, `main.tex:385-395`)**:
For any fixed polar grid parameters `bp`, big-terminal threshold `ε_big > 0` with
`⌊1 / ε_big⌋₊ ≤ bp.L`, and accuracy `η > 0`, an optimal solution to the rounded instance `I'`
exists in `ℝ`, and refining `bp.prec` yields a polynomial-time algorithm computing a feasible
solution `S'` to `I'` with `solCost I' S' ≤ (1 + η) * opt I'`. -/
theorem lem_big_demands_2 {ε_big η : ℝ} (hεb : 0 < ε_big) (hη : 0 < η)
    (bp : BigParams) (hL : Nat.floor (1 / ε_big) ≤ bp.L) :
    let bp' : BigParams := { bp with prec := Nat.ceil (2 / η) + 2, hprec := by omega }
    ComputableInPolyTime bp'.algBigTerminals encCVRPInput encCVRPSolution ∧
      ∀ (x : RatCVRPInput) (hx : x.ValidNonneg), 0 < x.2.length →
        0 < minRatSqDist x → AllBig ε_big (x.toInstance hx) →
        let dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
        let I' := bp.roundedInstance x hx dminHat
        (∃ S_opt, IsOptimal I' S_opt) ∧
          Feasible I' (bp'.algBigTerminals x) ∧
          solCost I' (bp'.algBigTerminals x) ≤ (1 + η) * opt I' := by
  intro bp'
  refine ⟨bp'.computableInPolyTime_algBigTerminals, ?_⟩
  intro x hx hpos hdpos hbig dminHat I'
  have hsp := bp'.algBigTerminals_rounded_spec hεb hL x hx hpos hdpos hbig
  dsimp only at hsp
  have hI'_eq : bp'.roundedInstance x hx dminHat = I' := rfl
  rw [hI'_eq] at hsp
  refine ⟨exists_optimal I', hsp.1, ?_⟩
  have hprec_ge : 2 / η + 2 ≤ (bp'.prec : ℝ) := by
    dsimp only [bp']
    have := Nat.le_ceil (2 / η)
    push_cast; linarith
  have hprec_pos : (0 : ℝ) < (bp'.prec : ℝ) := by positivity
  have h1 : 1 ≤ (1 + η) * (1 - 1 / (bp'.prec : ℝ)) := by
    have hmul : (1 + η) * (1 - 1 / (bp'.prec : ℝ)) =
        1 + (η * (bp'.prec : ℝ) - 1 - η) / (bp'.prec : ℝ) := by
      field_simp [hprec_pos.ne']; ring
    rw [hmul]
    have hnum : 0 ≤ η * (bp'.prec : ℝ) - 1 - η := by
      have : η * (2 / η + 2) = 2 + 2 * η := by field_simp [hη.ne']
      nlinarith
    have : 0 ≤ (η * (bp'.prec : ℝ) - 1 - η) / (bp'.prec : ℝ) := div_nonneg hnum hprec_pos.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hsp.2 (show (0 : ℝ) ≤ 1 + η by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 (solCost_nonneg I' (bp'.algBigTerminals x))
  linarith

/-- Generalized **Lemma 6 (`lem:big-demands`)** for arbitrary distance ratio `C ≥ 1`, big-demand
threshold `ε_big > 0`, and target accuracy `ε_approx > 0` (also directly reused in Section 5.1
with `C = boundedDistConst ε + 1`). -/
theorem lem_big_demands_general_C {ε_big ε_approx C : ℝ} (hεb : 0 < ε_big) (hεa : 0 < ε_approx)
    (hC : 1 ≤ C) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg,
          AllBig ε_big (x.toInstance hx) ∧
          ∀ h : 0 < (x.toInstance hx).n,
            0 < (x.toInstance hx).minDist h ∧
              (x.toInstance hx).maxDist h ≤ C * (x.toInstance hx).minDist h)
        (1 + ε_approx) alg := by
  set δ : ℝ := min (ε_approx / 4) (min ε_big (1 / 2))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min hεb (by norm_num))
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδb : δ ≤ ε_big := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ ε_approx / 4 := min_le_left _ _
  let bp : BigParams :=
    { rp := RatPolarParams.ofEpsC δ C
      G := max 1 (Nat.ceil (8 * (C + 1) / (δ * ε_big)))
      hG := le_max_left _ _
      L := max 1 (Nat.floor (1 / ε_big))
      hL := le_max_left _ _
      prec := Nat.ceil (8 / δ) + 2
      hprec := by omega }
  refine ⟨bp.algBigTerminals, bp.computableInPolyTime_algBigTerminals, ?_⟩
  intro x hx hP
  obtain ⟨hbig, hbd⟩ := hP hx
  set I := x.toInstance hx
  by_cases hpos : 0 < x.2.length
  · obtain ⟨hDmin, hDmax⟩ := hbd hpos
    have hdminSq_eq : (minRatSqDist x : ℝ) = (I.minDist hpos) ^ 2 :=
      minRatSqDist_eq_minDist_sq x hx hpos
    have hdmin_pos : 0 < minRatSqDist x := by
      have : (0 : ℝ) < (minRatSqDist x : ℝ) := by rw [hdminSq_eq]; positivity
      exact_mod_cast this
    have hG_ge : (8 * (C + 1) / (δ * ε_big) : ℝ) ≤ (bp.G : ℝ) := by
      dsimp only [bp]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hL_ge : Nat.floor (1 / ε_big) ≤ bp.L := le_max_right 1 _
    have hlem1 := lem_big_demands_1 hεb hδ0 hδ1 hδb hC bp rfl hG_ge x hx hpos hbig hDmin hDmax
    have hlem2 := bp.algBigTerminals_rounded_spec hεb hL_ge x hx hpos hdmin_pos hbig
    have hlem9 := lem_big_demands_conversion hεb hδ0 hδ1 hδb hC bp rfl x hx hpos hbig hDmin
      hDmax hlem2.1
    refine ⟨hlem9.1, ?_⟩
    set dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
    set I' := bp.roundedInstance x hx dminHat
    have hprec_ge : 8 / δ ≤ (bp.prec : ℝ) := by
      dsimp only [bp]; have := Nat.le_ceil (8 / δ); push_cast; linarith
    have hprec_pos : (0 : ℝ) < (bp.prec : ℝ) := by positivity
    have hinv_le : 1 / (bp.prec : ℝ) ≤ δ / 8 := by
      rw [div_le_div_iff₀ hprec_pos (by norm_num : (0 : ℝ) < 8)]
      rw [div_le_iff₀ hδ0] at hprec_ge
      linarith
    have hS'_cost : solCost I' (bp.algBigTerminals x) ≤ (1 + δ / 4) * opt I' := by
      have h1 : (1 - δ / 8) * solCost I' (bp.algBigTerminals x) ≤
          (1 - 1 / (bp.prec : ℝ)) * solCost I' (bp.algBigTerminals x) :=
        mul_le_mul_of_nonneg_right (by linarith) (solCost_nonneg I' _)
      have h2 : (1 - δ / 8) * solCost I' (bp.algBigTerminals x) ≤ opt I' := h1.trans hlem2.2
      have h3 : 1 ≤ (1 - δ / 8) * (1 + δ / 4) := by nlinarith
      have h4 : opt I' ≤ (1 - δ / 8) * ((1 + δ / 4) * opt I') := by
        have := mul_le_mul_of_nonneg_right h3 (opt_nonneg I'); linarith
      have hpos_f : 0 < 1 - δ / 8 := by linarith
      nlinarith
    have hprod : (1 + δ / 2) * (1 + δ / 4) * (1 + δ / 2) ≤ 1 + ε_approx := by
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have hδ3 : δ ^ 3 ≤ δ := by nlinarith
      nlinarith
    calc solCost I (bp.algBigTerminals x)
        ≤ (1 + δ / 2) * solCost I' (bp.algBigTerminals x) := hlem9.2
      _ ≤ (1 + δ / 2) * ((1 + δ / 4) * opt I') :=
          mul_le_mul_of_nonneg_left hS'_cost (by positivity)
      _ ≤ (1 + δ / 2) * ((1 + δ / 4) * ((1 + δ / 2) * opt I)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlem1 (by positivity)) (by positivity)
      _ = (1 + δ / 2) * (1 + δ / 4) * (1 + δ / 2) * opt I := by ring
      _ ≤ (1 + ε_approx) * opt I := mul_le_mul_of_nonneg_right hprod (opt_nonneg I)
  · -- Empty instance `x.2 = []`
    have hnil : x.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have halg_nil : bp.algBigTerminals x = [] := by simp [BigParams.algBigTerminals_eq, hnil]
    rw [halg_nil]
    refine ⟨⟨(fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩, ?_⟩
    · show ([] : CVRPSolution).flatten.Perm (List.range I.n)
      have hn0 : I.n = 0 := by simp [I, hnil]
      simp [hn0]
    · rw [solCost_nil]
      exact mul_nonneg (by linarith) (opt_nonneg I)

/-- **Lemma 6 (`lem:big-demands`, `main.tex:325-328`)**:
For every `ε > 0`, there is a polynomial-time `(1 + ε)`-approximation algorithm (`algBigTerminals`)
for unsplittable Euclidean CVRP on instances where all terminals are big (`demand ≥ ε`) and have
bounded distance (`HasBoundedDistance ε`). -/
theorem lem_big_demands {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg,
          AllBig ε (x.toInstance hx) ∧ HasBoundedDistance ε (x.toInstance hx))
        (1 + ε) alg := by
  obtain ⟨alg, hpt, hspec⟩ :=
    lem_big_demands_general_C hε hε (le_max_left 1 (boundedDistConst ε))
  refine ⟨alg, hpt, fun x hx hP => hspec x hx fun hx' => ?_⟩
  obtain ⟨hbig, hbd⟩ := hP hx'
  refine ⟨hbig, fun hpos => ?_⟩
  obtain ⟨hmin, hmax⟩ := hbd hpos
  exact ⟨hmin, hmax.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hmin.le)⟩

/-- **Theorem 2 (`thm:big-demands`, `main.tex:127-130`)**:
For every `ε > 0`, assuming all terminals are big w.r.t. `ε` (`demand(v) ≥ ε`), there is a
deterministic polynomial-time `(1 + ε)`-approximation algorithm for the unsplittable Euclidean
capacitated vehicle routing problem. -/
theorem thm_big_demands {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox (fun x => ∀ hx : x.ValidNonneg, AllBig ε (x.toInstance hx)) (1 + ε) alg := by
  set ρ : ℝ := 1 + ε / 2
  set ε_bd : ℝ := min ((ε / 2) / ρ) ((2 : ℝ) ^ (-100 : ℤ))
  have hρ1 : 1 ≤ ρ := by dsimp only [ρ]; linarith
  obtain ⟨alg_bd, hbd_pt, hbd_spec⟩ :=
    lem_big_demands_general_C hε (by linarith : 0 < ε / 2)
      (le_max_left 1 (boundedDistConst ε_bd))
  let P_big : RatCVRPInput → Prop := fun x => ∀ p ∈ x.2, ε ≤ (p.2 : ℝ)
  have hP_sub : ∀ (x : RatCVRPInput) (l : List (RatPoint × ℚ)), l.Sublist x.2 →
      P_big x → P_big (x.1, l) := fun _ _ hsub hPx p hp => hPx p (hsub.subset hp)
  have halg_bd : IsPolyTimeApprox
      (fun x => P_big x ∧ ∀ hx : x.ValidNonneg, HasBoundedDistance ε_bd (x.toInstance hx))
      ρ alg_bd := by
    refine ⟨hbd_pt, fun x hx hP => hbd_spec x hx fun hx' => ?_⟩
    refine ⟨fun v => hP.1 _ (List.get_mem x.2 v), fun hpos => ?_⟩
    obtain ⟨hmin, hmax⟩ := hP.2 hx' hpos
    exact ⟨hmin, hmax.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hmin.le)⟩
  obtain ⟨alg, hpt, hspec⟩ :=
    lem_bounded_distance_of_bounded_rho (by linarith : 0 < ε / 2) hρ1 le_rfl hP_sub halg_bd
  refine ⟨alg, hpt, fun x hx hbig => ?_⟩
  have hP : P_big x := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hbig hx ⟨k, hk⟩
  have hres := hspec x hx hP
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp only [ρ]; ring

end Papers.arxiv_2209_05520
