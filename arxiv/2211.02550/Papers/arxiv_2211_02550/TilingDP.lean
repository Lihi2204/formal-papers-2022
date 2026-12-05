module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs
public import Papers.arxiv_2211_02550.TilingArcs

/-!
# Residue Factorization and Dynamic Programming for Step-`r` Tilings

This module proves the residue-class factorization of the step-`r` tiling weight enumerator
`f_{r,n}`, the `r = 1` dynamic programming recurrence, concrete examples `f_{3,5}` and `f_{3,7}`,
and the `r = 1` factorial identity `C^{(n,1)}_\alpha \prod_k a_k! = (\sum a_k)!`.

## Source correspondence

- `main.tex:225, 248-252`: DP factorization/recurrence (`tilingWeightPoly_eq_prod_residue`,
  `tilingWeightPoly_one_zero`, `tilingWeightPoly_one_succ`, `tilingWeightPoly_3_5`,
  `tilingWeightPoly_3_7`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Residue-class factorization and `r = 1` dynamic programming -/

/-- Number of elements of `{1, ..., n}` congruent to `q + 1` modulo `r`. -/
def residueCount (r n : ℕ) (q : Fin r) : ℕ :=
  if q.1 < n % r then n / r + 1 else n / r

theorem residueCount_def (r n : ℕ) (q : Fin r) :
    residueCount r n q = if q.1 < n % r then n / r + 1 else n / r := by
  rfl

@[simp]
theorem residueCount_one (n : ℕ) (q : Fin 1) : residueCount 1 n q = n := by
  simp [residueCount, Nat.mod_one]

@[simp]
theorem residueCount_zero (r : ℕ) (q : Fin r) : residueCount r 0 q = 0 := by
  simp [residueCount]

private def residueLift (r : ℕ) (q : Fin r) (u : ℕ) : ℕ :=
  (u - 1) * r + q.1 + 1

private def residueProj (r x : ℕ) : ℕ :=
  (x - 1) / r + 1

private theorem residueLift_mem_Icc {r n : ℕ} (q : Fin r) {u : ℕ}
    (hu : u ∈ Finset.Icc 1 (residueCount r n q)) : residueLift r q u ∈ Finset.Icc 1 n := by
  rw [Finset.mem_Icc] at hu ⊢
  rw [residueCount_def] at hu
  refine ⟨by dsimp [residueLift]; omega, ?_⟩
  dsimp [residueLift]
  have hdiv := Nat.div_add_mod n r
  split_ifs at hu with hq
  · have hmul : (u - 1) * r ≤ r * (n / r) := by
      calc (u - 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r (by omega)
      _ = r * (n / r) := Nat.mul_comm _ _
    omega
  · have h1 : 1 ≤ n / r := by omega
    have hmul : (u - 1) * r + r ≤ r * (n / r) := by
      calc (u - 1) * r + r ≤ (n / r - 1) * r + r :=
            Nat.add_le_add_right (Nat.mul_le_mul_right r (by omega)) r
        _ = (n / r - 1 + 1) * r := by ring
        _ = (n / r) * r := by rw [Nat.sub_add_cancel h1]
        _ = r * (n / r) := Nat.mul_comm _ _
    have hq_lt : q.1 < r := q.isLt
    omega

private theorem residueProj_mem_Icc {r n : ℕ} (hr : 1 ≤ r) {x : ℕ} (hx : x ∈ Finset.Icc 1 n) :
    residueProj r x ∈ Finset.Icc 1 (residueCount r n ⟨(x - 1) % r, Nat.mod_lt _ hr⟩) := by
  rw [Finset.mem_Icc] at hx ⊢
  refine ⟨by dsimp [residueProj]; exact Nat.succ_pos _, ?_⟩
  rw [residueCount_def]
  dsimp [residueProj]
  have hxdiv := Nat.div_add_mod (x - 1) r
  have hndiv := Nat.div_add_mod n r
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  split_ifs with hq
  · by_contra hgt
    have hmul : r * (n / r + 1) ≤ r * ((x - 1) / r) := Nat.mul_le_mul_left r (by omega)
    rw [Nat.mul_add, mul_one] at hmul
    omega
  · by_contra hgt
    have hmul : r * (n / r) ≤ r * ((x - 1) / r) := Nat.mul_le_mul_left r (by omega)
    omega

private theorem residueLift_eq_iff {r : ℕ} (hr : 1 ≤ r) {q₁ q₂ : Fin r} {u₁ u₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) :
    residueLift r q₁ u₁ = residueLift r q₂ u₂ ↔ q₁ = q₂ ∧ u₁ = u₂ := by
  constructor
  · intro heq
    have hsub : (u₁ - 1) * r + q₁.1 = (u₂ - 1) * r + q₂.1 := by
      dsimp [residueLift] at heq; omega
    have hmod : q₁.1 = q₂.1 := by
      have h1 := congrArg (· % r) hsub
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q₁.isLt,
        Nat.mod_eq_of_lt q₂.isLt] using h1
    have hq : q₁ = q₂ := Fin.ext hmod
    subst hq
    have hmul : (u₁ - 1) * r = (u₂ - 1) * r := by omega
    have hu_eq : u₁ - 1 = u₂ - 1 := Nat.eq_of_mul_eq_mul_right hr hmul
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem residueLift_proj {r : ℕ} (hr : 1 ≤ r) {x : ℕ} (hx : 1 ≤ x) :
    residueLift r ⟨(x - 1) % r, Nat.mod_lt _ hr⟩ (residueProj r x) = x := by
  dsimp [residueLift, residueProj]
  rw [mul_comm, Nat.div_add_mod (x - 1) r]
  omega

private theorem residueProj_lift {r : ℕ} (hr : 1 ≤ r) (q : Fin r) {u : ℕ} (hu : 1 ≤ u) :
    residueProj r (residueLift r q u) = u := by
  dsimp [residueLift, residueProj]
  rw [add_comm ((u - 1) * r) q.1, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt q.isLt]
  omega

private theorem residueLift_mod {r : ℕ} (q : Fin r) (u : ℕ) :
    (residueLift r q u - 1) % r = q.1 := by
  dsimp [residueLift]
  rw [add_comm ((u - 1) * r) q.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]

private theorem isStepRTile_image_residueLift {r : ℕ} (q : Fin r) {J : Finset ℕ}
    (hJ : IsStepRTile 1 J) : IsStepRTile r (J.image (residueLift r q)) := by
  rcases isStepRTile_iff.mp hJ with ⟨a, k, ha, hk, rfl⟩
  refine isStepRTile_iff.mpr ⟨residueLift r q a, k, by dsimp [residueLift]; omega, hk, ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  dsimp [residueLift]
  have h1 : a + j * 1 - 1 = (a - 1) + j := by omega
  rw [h1]; ring

private theorem isStepRTile_image_residueProj {r : ℕ} (hr : 1 ≤ r) {I : Finset ℕ}
    (hI : IsStepRTile r I) : IsStepRTile 1 (I.image (residueProj r)) := by
  rcases isStepRTile_iff.mp hI with ⟨a, k, ha, hk, rfl⟩
  refine isStepRTile_iff.mpr
    ⟨residueProj r a, k, by dsimp [residueProj]; exact Nat.succ_pos _, hk, ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  dsimp [residueProj]
  have h1 : a + j * r - 1 = (a - 1) + j * r := by omega
  rw [h1, Nat.add_mul_div_right _ _ hr]
  omega

private noncomputable def residueToTiling (r n : ℕ) (hr : 1 ≤ r)
    (f : ∀ q : Fin r, {T : Finpartition (Finset.Icc 1 (residueCount r n q)) //
      IsStepRTiling 1 (residueCount r n q) T}) :
    {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T} :=
  ⟨Finpartition.ofExistsUnique
    (Finset.univ.biUnion fun q : Fin r ↦ (f q).1.parts.image (Finset.image (residueLift r q)))
    (by
      intro I hI
      rw [Finset.mem_biUnion] at hI
      rcases hI with ⟨q, _, hJq⟩
      rw [Finset.mem_image] at hJq
      rcases hJq with ⟨J, hJ, rfl⟩
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨u, hu, rfl⟩
      exact residueLift_mem_Icc q ((f q).1.subset hJ hu))
    (by
      intro x hx
      set q : Fin r := ⟨(x - 1) % r, Nat.mod_lt _ hr⟩
      set u := residueProj r x
      have hu : u ∈ Finset.Icc 1 (residueCount r n q) := residueProj_mem_Icc hr hx
      obtain ⟨J, ⟨hJ, huJ⟩, huniq⟩ := (f q).1.existsUnique_mem hu
      refine ⟨J.image (residueLift r q), ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_image.mpr ⟨J, hJ, rfl⟩⟩
      · exact Finset.mem_image.mpr ⟨u, huJ, residueLift_proj hr (Finset.mem_Icc.mp hx).1⟩
      · intro I' ⟨hI', hxI'⟩
        rw [Finset.mem_biUnion] at hI'
        rcases hI' with ⟨q', _, hJq'⟩
        rw [Finset.mem_image] at hJq'
        rcases hJq' with ⟨J', hJ', rfl⟩
        rw [Finset.mem_image] at hxI'
        rcases hxI' with ⟨u', hu', hlift⟩
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
        have hu'1 : 1 ≤ u' := (Finset.mem_Icc.mp ((f q').1.subset hJ' hu')).1
        have heq := (residueLift_eq_iff hr hu'1 hu1).mp
          (hlift.trans (residueLift_proj hr (Finset.mem_Icc.mp hx).1).symm)
        obtain ⟨rfl, rfl⟩ := heq
        have hJJ' : J' = J := huniq J' ⟨hJ', hu'⟩
        rw [hJJ'])
    (by
      intro hmem
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨q, _, hJq⟩
      rw [Finset.mem_image] at hJq
      rcases hJq with ⟨J, hJ, hbot⟩
      rw [Finset.image_eq_empty] at hbot
      rw [hbot] at hJ
      exact (f q).1.empty_notMem_parts hJ),
    by
      rw [isStepRTiling_iff]
      intro I hI
      rw [Finpartition.ofExistsUnique_parts, Finset.mem_biUnion] at hI
      rcases hI with ⟨q, _, hJq⟩
      rw [Finset.mem_image] at hJq
      rcases hJq with ⟨J, hJ, rfl⟩
      exact isStepRTile_image_residueLift q (isStepRTiling_mem (f q).2 hJ)⟩

private noncomputable def tilingToResidue (r n : ℕ) (hr : 1 ≤ r)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T}) (q : Fin r) :
    {T_q : Finpartition (Finset.Icc 1 (residueCount r n q)) //
      IsStepRTiling 1 (residueCount r n q) T_q} :=
  ⟨Finpartition.ofExistsUnique
    ((T.1.parts.filter fun I ↦ ∀ x ∈ I, (x - 1) % r = q.1).image (Finset.image (residueProj r)))
    (by
      intro J hJ
      rw [Finset.mem_image] at hJ
      rcases hJ with ⟨I, hI, rfl⟩
      rw [Finset.mem_filter] at hI
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨x, hx, rfl⟩
      have hxI := T.1.subset hI.1 hx
      have hq_eq : (⟨(x - 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = q := Fin.ext (hI.2 x hx)
      have hmem := residueProj_mem_Icc hr hxI
      rwa [hq_eq] at hmem)
    (by
      intro u hu
      set x := residueLift r q u
      have hx : x ∈ Finset.Icc 1 n := residueLift_mem_Icc q hu
      obtain ⟨I, ⟨hI, hxI⟩, huniq⟩ := T.1.existsUnique_mem hx
      have hmod : ∀ y ∈ I, (y - 1) % r = q.1 := fun y hy ↦ by
        rw [isStepRTile_mod_eq hr (isStepRTiling_mem T.2 hI) hy hxI]
        exact residueLift_mod q u
      refine ⟨I.image (residueProj r), ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hmod⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨x, hxI, residueProj_lift hr q (Finset.mem_Icc.mp hu).1⟩
      · intro J' ⟨hJ', huJ'⟩
        rw [Finset.mem_image] at hJ'
        rcases hJ' with ⟨I', hI', rfl⟩
        rw [Finset.mem_filter] at hI'
        rw [Finset.mem_image] at huJ'
        rcases huJ' with ⟨x', hx', hpx'⟩
        have hx'1 : 1 ≤ x' := (Finset.mem_Icc.mp (T.1.subset hI'.1 hx')).1
        have hq' : (⟨(x' - 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = q := Fin.ext (hI'.2 x' hx')
        have hx'_eq : x' = x := by
          have := residueLift_proj hr hx'1
          rw [hq', hpx'] at this
          exact this.symm
        rw [hx'_eq] at hx'
        rw [huniq I' ⟨hI'.1, hx'⟩])
    (by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨I, hI, hbot⟩
      rw [Finset.mem_filter] at hI
      rw [Finset.image_eq_empty] at hbot
      have hI1 := hI.1
      rw [hbot] at hI1
      exact T.1.empty_notMem_parts hI1),
    by
      rw [isStepRTiling_iff]
      intro J hJ
      rw [Finpartition.ofExistsUnique_parts, Finset.mem_image] at hJ
      rcases hJ with ⟨I, hI, rfl⟩
      rw [Finset.mem_filter] at hI
      exact isStepRTile_image_residueProj hr (isStepRTiling_mem T.2 hI.1)⟩

private noncomputable def stepRTilingEquivResidue (r n : ℕ) (hr : 1 ≤ r) :
    {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T} ≃
      ∀ q : Fin r, {T : Finpartition (Finset.Icc 1 (residueCount r n q)) //
        IsStepRTiling 1 (residueCount r n q) T} where
  toFun := tilingToResidue r n hr
  invFun := residueToTiling r n hr
  left_inv T := by
    refine Subtype.ext (Finpartition.ext (Finset.ext fun I ↦ ?_))
    simp only [residueToTiling, tilingToResidue, Finpartition.ofExistsUnique_parts,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, _, ⟨I', ⟨hI', hmod⟩, rfl⟩, rfl⟩
      have hId : (I'.image (residueProj r)).image (residueLift r q) = I' := by
        refine Finset.ext fun y ↦ ?_
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (T.1.subset hI' hx)).1
          have hq : q = ⟨(x - 1) % r, Nat.mod_lt _ hr⟩ := Fin.ext (hmod x hx).symm
          rwa [hq, residueLift_proj hr hx1]
        · intro hy
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (T.1.subset hI' hy)).1
          have hq : q = ⟨(y - 1) % r, Nat.mod_lt _ hr⟩ := Fin.ext (hmod y hy).symm
          exact ⟨residueProj r y, ⟨y, hy, rfl⟩, by rw [hq, residueLift_proj hr hy1]⟩
      rwa [hId]
    · intro hI
      have htile := isStepRTiling_mem T.2 hI
      have hne := isStepRTile_nonempty htile
      obtain ⟨x₀, hx₀⟩ := hne
      set q : Fin r := ⟨(x₀ - 1) % r, Nat.mod_lt _ hr⟩
      have hmod : ∀ x ∈ I, (x - 1) % r = q.1 := fun x hx ↦
        isStepRTile_mod_eq hr htile hx hx₀
      refine ⟨q, I.image (residueProj r), ⟨I, ⟨hI, hmod⟩, rfl⟩, ?_⟩
      refine Finset.ext fun y ↦ ?_
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (T.1.subset hI hx)).1
        have hq : q = ⟨(x - 1) % r, Nat.mod_lt _ hr⟩ := Fin.ext (hmod x hx).symm
        rwa [hq, residueLift_proj hr hx1]
      · intro hy
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (T.1.subset hI hy)).1
        have hq : q = ⟨(y - 1) % r, Nat.mod_lt _ hr⟩ := Fin.ext (hmod y hy).symm
        exact ⟨residueProj r y, ⟨y, hy, rfl⟩, by rw [hq, residueLift_proj hr hy1]⟩
  right_inv f := by
    funext q
    refine Subtype.ext (Finpartition.ext (Finset.ext fun J ↦ ?_))
    simp only [tilingToResidue, residueToTiling, Finpartition.ofExistsUnique_parts,
      Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨I, ⟨⟨q', J', hJ', rfl⟩, hmod⟩, rfl⟩
      obtain ⟨u₀, hu₀⟩ := (f q').1.nonempty_of_mem_parts hJ'
      have hq_eq : q' = q := Fin.ext <| by
        rw [← residueLift_mod q' u₀]
        exact hmod _ (Finset.mem_image_of_mem _ hu₀)
      subst hq_eq
      have hId : (J'.image (residueLift r q')).image (residueProj r) = J' := by
        refine Finset.ext fun u ↦ ?_
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp ((f q').1.subset hJ' hv)).1
          rwa [residueProj_lift hr q' hv1]
        · intro hu
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp ((f q').1.subset hJ' hu)).1
          exact ⟨residueLift r q' u, ⟨u, hu, rfl⟩, residueProj_lift hr q' hu1⟩
      rwa [hId]
    · intro hJ
      refine ⟨J.image (residueLift r q), ⟨⟨q, J, hJ, rfl⟩, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact residueLift_mod q u
      · refine Finset.ext fun u ↦ ?_
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp ((f q).1.subset hJ hv)).1
          rwa [residueProj_lift hr q hv1]
        · intro hu
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp ((f q).1.subset hJ hu)).1
          exact ⟨residueLift r q u, ⟨u, hu, rfl⟩, residueProj_lift hr q hu1⟩

/-- Residue-class factorization of `f_{r,n}` (`main.tex:248`). -/
theorem tilingWeightPoly_eq_prod_residue (r n : ℕ) (hr : 1 ≤ r) :
    tilingWeightPoly r n = ∏ q : Fin r, tilingWeightPoly 1 (residueCount r n q) := by
  classical
  have hsum_step : ∀ r' n', tilingWeightPoly r' n' =
      ∑ T : {T : Finpartition (Finset.Icc 1 n') // IsStepRTiling r' n' T}, tilingWeight T.1 := by
    intro r' n'
    rw [tilingWeightPoly_def]
    exact Finset.sum_subtype (stepRTilings r' n') (fun _ ↦ mem_stepRTilings)
      (fun T ↦ tilingWeight T)
  rw [hsum_step r n]
  simp_rw [hsum_step 1 _, Fintype.prod_sum]
  refine Fintype.sum_equiv (stepRTilingEquivResidue r n hr)
    (fun T ↦ tilingWeight T.1) (fun f ↦ ∏ q : Fin r, tilingWeight (f q).1) fun T ↦ ?_
  set f := stepRTilingEquivResidue r n hr T
  have hT_eq : T = (stepRTilingEquivResidue r n hr).symm f :=
    ((stepRTilingEquivResidue r n hr).left_inv T).symm
  conv_lhs => rw [hT_eq]
  set T' := (stepRTilingEquivResidue r n hr).symm f
  rw [tilingWeight_def]
  have hT_parts : T'.1.parts =
      Finset.univ.biUnion fun q : Fin r ↦
        (f q).1.parts.image (Finset.image (residueLift r q)) := rfl
  rw [hT_parts, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [tilingWeight_def, Finset.prod_image]
    · refine Finset.prod_congr rfl fun J hJ ↦ ?_
      have hinj : Set.InjOn (residueLift r q) (J : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁1 : 1 ≤ u₁ := (Finset.mem_Icc.mp ((f q).1.subset hJ hu₁)).1
        have hu₂1 : 1 ≤ u₂ := (Finset.mem_Icc.mp ((f q).1.subset hJ hu₂)).1
        exact ((residueLift_eq_iff hr hu₁1 hu₂1).mp heq).2
      rw [Finset.card_image_of_injOn hinj]
    · intro J₁ hJ₁ J₂ hJ₂ heq
      refine Finset.ext fun u ↦ ?_
      constructor
      · intro hu
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp ((f q).1.subset hJ₁ hu)).1
        have hmem : residueLift r q u ∈ J₂.image (residueLift r q) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, heqv⟩
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp ((f q).1.subset hJ₂ hv)).1
        have huv := ((residueLift_eq_iff hr hv1 hu1).mp heqv).2
        rwa [← huv]
      · intro hu
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp ((f q).1.subset hJ₂ hu)).1
        have hmem : residueLift r q u ∈ J₁.image (residueLift r q) := by
          rw [heq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, heqv⟩
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp ((f q).1.subset hJ₁ hv)).1
        have huv := ((residueLift_eq_iff hr hv1 hu1).mp heqv).2
        rwa [← huv]
  · intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro I hI₁ hI₂
    rw [Finset.mem_image] at hI₁ hI₂
    rcases hI₁ with ⟨J₁, hJ₁, rfl⟩
    rcases hI₂ with ⟨J₂, hJ₂, heq⟩
    obtain ⟨u₁, hu₁⟩ := (f q₁).1.nonempty_of_mem_parts hJ₁
    have hmem : residueLift r q₁ u₁ ∈ J₂.image (residueLift r q₂) := by
      rw [heq]; exact Finset.mem_image_of_mem _ hu₁
    rcases Finset.mem_image.mp hmem with ⟨u₂, hu₂, heqv⟩
    have hu₁1 : 1 ≤ u₁ := (Finset.mem_Icc.mp ((f q₁).1.subset hJ₁ hu₁)).1
    have hu₂1 : 1 ≤ u₂ := (Finset.mem_Icc.mp ((f q₂).1.subset hJ₂ hu₂)).1
    exact hne ((residueLift_eq_iff hr hu₂1 hu₁1).mp heqv).1.symm

/-- Base case `f_{1,0} = 1` of the `r = 1` DP recurrence. -/
theorem tilingWeightPoly_one_zero : tilingWeightPoly 1 0 = 1 := by
  rw [tilingWeightPoly_def]
  have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  have hfilt : stepRTilings 1 0 = {(⊥ : Finpartition (Finset.Icc 1 0))} := by
    ext T
    simp only [mem_stepRTilings, Finset.mem_singleton, isStepRTiling_iff]
    constructor
    · intro _
      apply finpartition_eq_of_part_eq
      intro x hx
      rw [hIcc] at hx
      exact (Finset.notMem_empty x hx).elim
    · rintro rfl I hI
      have hemp : (⊥ : Finpartition (Finset.Icc 1 0)).parts = ∅ := by
        rw [Finpartition.parts_bot, hIcc, Finset.map_empty]
      rw [hemp] at hI
      exact (Finset.notMem_empty I hI).elim
  rw [hfilt, Finset.sum_singleton, tilingWeight_def]
  have hemp : (⊥ : Finpartition (Finset.Icc 1 0)).parts = ∅ := by
    rw [Finpartition.parts_bot, hIcc, Finset.map_empty]
  rw [hemp, Finset.prod_empty]

private theorem stepOneSucc_part_eq (m : ℕ)
    (T : {T : Finpartition (Finset.Icc 1 (m + 1)) // IsStepRTiling 1 (m + 1) T}) :
    T.1.part (m + 1) = Finset.Icc (m + 1 - ((T.1.part (m + 1)).card - 1)) (m + 1) := by
  have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  set I := T.1.part (m + 1)
  have hI_mem : I ∈ T.1.parts := T.1.part_mem.mpr hm_mem
  have hI_tile : IsStepRTile 1 I := isStepRTiling_mem T.2 hI_mem
  have hI_ne : I.Nonempty := isStepRTile_nonempty hI_tile
  have hI_sub : I ⊆ Finset.Icc 1 (m + 1) := T.1.subset hI_mem
  rcases (isStepRTile_one_iff_Icc hI_ne).mp hI_tile with ⟨a, b, ha, hab, hIab⟩
  have hm_in : m + 1 ∈ I := T.1.mem_part hm_mem
  rw [hIab, Finset.mem_Icc] at hm_in
  have hbm : b ≤ m + 1 := by
    have hb_mem : b ∈ I := by rw [hIab]; exact Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    exact (Finset.mem_Icc.mp (hI_sub hb_mem)).2
  have hb_eq : b = m + 1 := le_antisymm hbm hm_in.2
  have hcard_ab : I.card = b + 1 - a := by rw [hIab, Nat.card_Icc]
  have ha_eq : a = m + 1 - (I.card - 1) := by omega
  conv_lhs => rw [hIab]
  rw [ha_eq, hb_eq]

private theorem stepOneSucc_I_ne (m : ℕ) (k : Fin (m + 1)) :
    Finset.Icc (m + 1 - k.1) (m + 1) ≠ ⊥ := by
  rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
  exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩

private theorem stepOneSucc_disj (m : ℕ) (k : Fin (m + 1)) :
    Disjoint (Finset.Icc 1 (m - k.1)) (Finset.Icc (m + 1 - k.1) (m + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Icc] at hx1 hx2
  omega

private theorem stepOneSucc_union (m : ℕ) (k : Fin (m + 1)) :
    Finset.Icc 1 (m - k.1) ⊔ Finset.Icc (m + 1 - k.1) (m + 1) = Finset.Icc 1 (m + 1) := by
  refine Finset.ext fun x ↦ ?_
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private noncomputable def stepOneSuccTo (m : ℕ)
    (T : {T : Finpartition (Finset.Icc 1 (m + 1)) // IsStepRTiling 1 (m + 1) T}) :
    Σ k : Fin (m + 1),
      {T' : Finpartition (Finset.Icc 1 (m - k.1)) // IsStepRTiling 1 (m - k.1) T'} :=
  let hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let I := T.1.part (m + 1)
  have hI_mem : I ∈ T.1.parts := T.1.part_mem.mpr hm_mem
  have hI_sub : I ⊆ Finset.Icc 1 (m + 1) := T.1.subset hI_mem
  have hI_pos : 1 ≤ I.card := (T.1.nonempty_of_mem_parts hI_mem).card_pos
  have hI_le : I.card ≤ m + 1 := by
    have := Finset.card_le_card hI_sub
    simpa [Nat.card_Icc] using this
  let k : Fin (m + 1) := ⟨I.card - 1, by omega⟩
  have hsdiff : Finset.Icc 1 (m + 1) \ I = Finset.Icc 1 (m - k.1) := by
    have hI_eq : I = Finset.Icc (m + 1 - k.1) (m + 1) := stepOneSucc_part_eq m T
    rw [hI_eq]
    refine Finset.ext fun x ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    omega
  ⟨k, ⟨(T.1.avoid I).copy hsdiff, by
    rw [isStepRTiling_iff]
    intro J hJ
    rw [Finpartition.copy_parts, Finpartition.mem_avoid] at hJ
    rcases hJ with ⟨D, hD, hnD, rfl⟩
    have hDI : D ≠ I := by rintro rfl; exact hnD le_rfl
    have hdisj : Disjoint D I := T.1.disjoint hD hI_mem hDI
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    exact isStepRTiling_mem T.2 hD⟩⟩

private noncomputable def stepOneSuccInv (m : ℕ)
    (p : Σ k : Fin (m + 1),
      {T' : Finpartition (Finset.Icc 1 (m - k.1)) // IsStepRTiling 1 (m - k.1) T'}) :
    {T : Finpartition (Finset.Icc 1 (m + 1)) // IsStepRTiling 1 (m + 1) T} :=
  ⟨p.2.1.extend (stepOneSucc_I_ne m p.1) (stepOneSucc_disj m p.1) (stepOneSucc_union m p.1), by
    rw [isStepRTiling_iff]
    intro J hJ
    rw [Finpartition.extend_parts, Finset.mem_insert] at hJ
    rcases hJ with rfl | hJ'
    · exact (isStepRTile_one_iff_Icc
        (Finset.nonempty_iff_ne_empty.mpr (stepOneSucc_I_ne m p.1))).mpr
        ⟨m + 1 - p.1.1, m + 1, by omega, by omega, rfl⟩
    · exact isStepRTiling_mem p.2.2 hJ'⟩

private theorem sigma_ext_subtype_finpartition {m : ℕ} {k₁ k₂ : Fin (m + 1)}
    {T₁ : {T : Finpartition (Finset.Icc 1 (m - k₁.1)) // IsStepRTiling 1 (m - k₁.1) T}}
    {T₂ : {T : Finpartition (Finset.Icc 1 (m - k₂.1)) // IsStepRTiling 1 (m - k₂.1) T}}
    (hk : k₁ = k₂) (hparts : T₁.1.parts = T₂.1.parts) :
    (⟨k₁, T₁⟩ : Σ k : Fin (m + 1),
      {T : Finpartition (Finset.Icc 1 (m - k.1)) // IsStepRTiling 1 (m - k.1) T}) = ⟨k₂, T₂⟩ := by
  subst hk
  congr 1
  exact Subtype.ext (Finpartition.ext hparts)

private noncomputable def stepOneSuccEquiv (m : ℕ) :
    {T : Finpartition (Finset.Icc 1 (m + 1)) // IsStepRTiling 1 (m + 1) T} ≃
      Σ k : Fin (m + 1),
        {T' : Finpartition (Finset.Icc 1 (m - k.1)) // IsStepRTiling 1 (m - k.1) T'} where
  toFun := stepOneSuccTo m
  invFun := stepOneSuccInv m
  left_inv T := by
    refine Subtype.ext (Finpartition.ext (Finset.ext fun J ↦ ?_))
    change J ∈ (stepOneSuccInv m (stepOneSuccTo m T)).1.parts ↔ J ∈ T.1.parts
    rw [stepOneSuccInv, Finpartition.extend_parts, Finset.mem_insert]
    dsimp only [stepOneSuccTo]
    rw [Finpartition.copy_parts, Finpartition.mem_avoid]
    set I := T.1.part (m + 1)
    have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hI_mem : I ∈ T.1.parts := T.1.part_mem.mpr hm_mem
    have hI_eq : I = Finset.Icc (m + 1 - (I.card - 1)) (m + 1) := stepOneSucc_part_eq m T
    constructor
    · rintro (rfl | ⟨D, hD, hnD, rfl⟩)
      · rwa [← hI_eq]
      · have hDI : D ≠ I := by rintro rfl; exact hnD le_rfl
        have hdisj : Disjoint D I := T.1.disjoint hD hI_mem hDI
        rwa [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    · intro hJ
      by_cases hJI : J = I
      · left
        conv_lhs => rw [hJI]
        exact hI_eq
      · right
        have hdisj : Disjoint J I := T.1.disjoint hJ hI_mem hJI
        have hne_J : J.Nonempty := T.1.nonempty_of_mem_parts hJ
        refine ⟨J, hJ, ?_, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj⟩
        intro hle
        obtain ⟨x, hx⟩ := hne_J
        exact Finset.disjoint_left.mp hdisj hx (hle hx)
  right_inv p := by
    rcases p with ⟨k, T'⟩
    have hk_le : k.1 ≤ m := by omega
    set I := Finset.Icc (m + 1 - k.1) (m + 1)
    have hI_card : I.card = k.1 + 1 := by simp [I, Nat.card_Icc]; omega
    set T_ext := (stepOneSuccInv m ⟨k, T'⟩).1
    have hpart_eq : T_ext.parts = insert I T'.1.parts := by
      dsimp only [T_ext, stepOneSuccInv]
      exact Finpartition.extend_parts _ _ _ _
    have hm_in_I : m + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hpart_m : T_ext.part (m + 1) = I := by
      apply Finpartition.part_eq_of_mem
      · rw [hpart_eq]; exact Finset.mem_insert_self I _
      · exact hm_in_I
    have hk_eq : (stepOneSuccTo m (stepOneSuccInv m ⟨k, T'⟩)).1 = k := by
      apply Fin.ext
      change (T_ext.part (m + 1)).card - 1 = k.1
      rw [hpart_m, hI_card]
      omega
    rw [← Sigma.eta (stepOneSuccTo m (stepOneSuccInv m ⟨k, T'⟩))]
    refine sigma_ext_subtype_finpartition hk_eq ?_
    change ((stepOneSuccTo m (stepOneSuccInv m ⟨k, T'⟩)).2.1).parts = T'.1.parts
    dsimp only [stepOneSuccTo]
    rw [Finpartition.copy_parts]
    refine Finset.ext fun J ↦ ?_
    change J ∈ (T_ext.avoid (T_ext.part (m + 1))).parts ↔ J ∈ T'.1.parts
    rw [Finpartition.mem_avoid, hpart_m, hpart_eq]
    constructor
    · rintro ⟨D, hD, hnD, rfl⟩
      rw [Finset.mem_insert] at hD
      rcases hD with rfl | hD'
      · exact (hnD le_rfl).elim
      · have hdisj : Disjoint D I := by
          rw [Finset.disjoint_left]
          intro x hxD hxI
          have hx1 := Finset.mem_Icc.mp (T'.1.subset hD' hxD)
          have hx2 := Finset.mem_Icc.mp hxI
          omega
        rwa [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    · intro hJ
      have hdisj : Disjoint J I := by
        rw [Finset.disjoint_left]
        intro x hxJ hxI
        have hx1 := Finset.mem_Icc.mp (T'.1.subset hJ hxJ)
        have hx2 := Finset.mem_Icc.mp hxI
        omega
      have hne_J : J.Nonempty := T'.1.nonempty_of_mem_parts hJ
      refine ⟨J, Finset.mem_insert_of_mem hJ, ?_, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj⟩
      intro hle
      obtain ⟨x, hx⟩ := hne_J
      exact Finset.disjoint_left.mp hdisj hx (hle hx)

/-- Dynamic programming recurrence for `f_{1,m+1}` (`main.tex:248`). -/
theorem tilingWeightPoly_one_succ (m : ℕ) :
    tilingWeightPoly 1 (m + 1) =
      ∑ k : Fin (m + 1), MvPolynomial.X (k.1 + 1) * tilingWeightPoly 1 (m - k.1) := by
  classical
  have hsum_step : ∀ n', tilingWeightPoly 1 n' =
      ∑ T : {T : Finpartition (Finset.Icc 1 n') // IsStepRTiling 1 n' T}, tilingWeight T.1 := by
    intro n'
    rw [tilingWeightPoly_def]
    exact Finset.sum_subtype (stepRTilings 1 n') (fun _ ↦ mem_stepRTilings)
      (fun T ↦ tilingWeight T)
  rw [hsum_step (m + 1)]
  rw [Fintype.sum_equiv (stepOneSuccEquiv m) (fun T ↦ tilingWeight T.1)
    (fun p ↦ MvPolynomial.X (p.1.1 + 1) * tilingWeight p.2.1)]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, hsum_step (m - k.1)]
  · intro T
    set p := stepOneSuccEquiv m T
    have hT_eq : T = (stepOneSuccEquiv m).symm p := ((stepOneSuccEquiv m).left_inv T).symm
    conv_lhs => rw [hT_eq]
    change tilingWeight (stepOneSuccInv m p).1 = _
    dsimp only [stepOneSuccInv]
    set I := Finset.Icc (m + 1 - p.1.1) (m + 1)
    rw [tilingWeight_def, Finpartition.extend_parts, Finset.prod_insert]
    · have hcard : I.card = p.1.1 + 1 := by simp [I, Nat.card_Icc]; omega
      rw [hcard, tilingWeight_def]
    · intro hmem
      have hsub := p.2.1.subset hmem
      have hm_in : m + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have := Finset.mem_Icc.mp (hsub hm_in)
      omega

private theorem tilingWeightPoly_one_one :
    tilingWeightPoly 1 1 = MvPolynomial.X 1 := by
  rw [tilingWeightPoly_one_succ 0, Fin.sum_univ_one]
  simp [tilingWeightPoly_one_zero]

private theorem tilingWeightPoly_one_two :
    tilingWeightPoly 1 2 = MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 := by
  rw [tilingWeightPoly_one_succ 1, Fin.sum_univ_two]
  simp [tilingWeightPoly_one_zero, tilingWeightPoly_one_one]
  ring

private theorem tilingWeightPoly_one_three :
    tilingWeightPoly 1 3 =
      MvPolynomial.X 1 ^ 3 + 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 := by
  rw [tilingWeightPoly_one_succ 2, Fin.sum_univ_three]
  simp [tilingWeightPoly_one_zero, tilingWeightPoly_one_one, tilingWeightPoly_one_two]
  ring

/-- Concrete paper value `f_{3,5}` (`main.tex:225`). -/
theorem tilingWeightPoly_3_5 :
    tilingWeightPoly 3 5 =
      MvPolynomial.X 1 ^ 5 + 2 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
  rw [tilingWeightPoly_eq_prod_residue 3 5 (by omega), Fin.prod_univ_three]
  have h0 : residueCount 3 5 0 = 2 := by decide
  have h1 : residueCount 3 5 1 = 2 := by decide
  have h2 : residueCount 3 5 2 = 1 := by decide
  rw [h0, h1, h2, tilingWeightPoly_one_two, tilingWeightPoly_one_one]
  ring

/-- Concrete paper value `f_{3,7}` (`main.tex:251-252`). -/
theorem tilingWeightPoly_3_7 :
    tilingWeightPoly 3 7 =
      MvPolynomial.X 1 ^ 7 + 4 * MvPolynomial.X 1 ^ 5 * MvPolynomial.X 2 +
        MvPolynomial.X 1 ^ 4 * MvPolynomial.X 3 +
        5 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 2 +
        2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 * MvPolynomial.X 3 +
        2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 := by
  rw [tilingWeightPoly_eq_prod_residue 3 7 (by omega), Fin.prod_univ_three]
  have h0 : residueCount 3 7 0 = 3 := by decide
  have h1 : residueCount 3 7 1 = 2 := by decide
  have h2 : residueCount 3 7 2 = 2 := by decide
  rw [h0, h1, h2, tilingWeightPoly_one_three, tilingWeightPoly_one_two]
  ring

private theorem tilingCoeff_one_zero (α : Nat.Partition 0) : tilingCoeff 1 0 α = 1 := by
  have h1 : ((tilingWeightPoly 1 0).coeff (partitionFreq α)) = (tilingCoeff 1 0 α : ℤ) :=
    coeff_tilingWeightPoly 1 0 α
  rw [tilingWeightPoly_one_zero] at h1
  have hsupp : partitionFreq α = 0 := by
    ext k
    simp
  rw [hsupp, MvPolynomial.coeff_one] at h1
  simp only [↓reduceIte] at h1
  omega

private theorem tilingCoeff_one_succ_eq (m : ℕ) (α : Nat.Partition (m + 1)) :
    tilingCoeff 1 (m + 1) α =
      ∑ k ∈ Finset.Icc 1 (m + 1), if hmem : k ∈ α.parts then
        tilingCoeff 1 (m + 1 - k)
          (Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
            (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩)
      else 0 := by
  have hcoeff : (tilingCoeff 1 (m + 1) α : ℤ) =
      (tilingWeightPoly 1 (m + 1)).coeff (partitionFreq α) :=
    (coeff_tilingWeightPoly 1 (m + 1) α).symm
  rw [tilingWeightPoly_one_succ m, MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ k : Fin (m + 1),
      (MvPolynomial.X (k.1 + 1) * tilingWeightPoly 1 (m - k.1)).coeff (partitionFreq α) =
        if hmem : k.1 + 1 ∈ α.parts then
          (tilingCoeff 1 (m + 1 - (k.1 + 1))
            (Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
              (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩) : ℤ)
        else 0 := by
    intro k
    rw [MvPolynomial.coeff_X_mul']
    by_cases hmem : k.1 + 1 ∈ α.parts
    · have hsupp : k.1 + 1 ∈ (partitionFreq α).support := by
        simpa [Finsupp.mem_support_iff, Multiset.count_eq_zero] using hmem
      rw [dite_eq_left hmem, ite_eq_left hsupp]
      have hsub : m - k.1 = m + 1 - (k.1 + 1) := by omega
      rw [hsub]
      set β := Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
        (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩
      have hfreq : partitionFreq α - Finsupp.single (k.1 + 1) 1 = partitionFreq β := by
        ext j
        simp only [Finsupp.coe_tsub, Pi.sub_apply, partitionFreq_apply, Finsupp.single_apply,
          Nat.Partition.partitionWithPartEquiv_apply_parts, β]
        by_cases hj : k.1 + 1 = j
        · subst hj
          rw [Multiset.count_erase_self, ite_eq_left rfl]
        · rw [Multiset.count_erase_of_ne (Ne.symm hj), ite_eq_right hj, Nat.sub_zero]
      rw [hfreq, coeff_tilingWeightPoly]
    · have hsupp : k.1 + 1 ∉ (partitionFreq α).support := by
        simpa [Finsupp.mem_support_iff, Multiset.count_eq_zero] using hmem
      rw [dite_eq_right hmem, ite_eq_right hsupp]
  have hsum_fin : (tilingCoeff 1 (m + 1) α : ℤ) =
      ∑ k : Fin (m + 1), if hmem : k.1 + 1 ∈ α.parts then
        (tilingCoeff 1 (m + 1 - (k.1 + 1))
          (Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
            (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩) : ℤ)
      else 0 := by
    rw [hcoeff]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hsum_icc : (tilingCoeff 1 (m + 1) α : ℤ) =
      ∑ k ∈ Finset.Icc 1 (m + 1), if hmem : k ∈ α.parts then
        (tilingCoeff 1 (m + 1 - k)
          (Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
            (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩) : ℤ)
      else 0 := by
    rw [hsum_fin]
    refine Finset.sum_bij (fun (k : Fin (m + 1)) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp; omega
    · intro k _
      rfl
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [hsum_icc, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : k ∈ α.parts <;> simp [hmem]

/-- Factorial simplification for `r = 1`:
`C^{(n,1)}_α * ∏_{k=1}^n (a_k)! = (∑ a_k)!`. -/
theorem tilingCoeff_one_mul_factorial (n : ℕ) (α : Nat.Partition n) :
    tilingCoeff 1 n α * (∏ k ∈ Finset.Icc 1 n, (α.parts.count k).factorial) =
      α.parts.card.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [tilingCoeff_one_zero α]
    · set P := ∏ j ∈ Finset.Icc 1 (m + 1), (α.parts.count j).factorial
      rw [tilingCoeff_one_succ_eq m α, Finset.sum_mul]
      have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
          (if hmem : k ∈ α.parts then
            tilingCoeff 1 (m + 1 - k)
              (Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
                (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩)
          else 0) * P =
            α.parts.count k * (α.parts.card - 1).factorial := by
        intro k hk
        by_cases hmem : k ∈ α.parts
        · rw [dite_eq_left hmem]
          set β := Nat.Partition.partitionWithPartEquiv (α.parts_pos hmem)
            (Nat.Partition.le_of_mem_parts hmem) ⟨α, hmem⟩
          set Q := ∏ j ∈ Finset.Icc 1 (m + 1 - k), (β.parts.count j).factorial
          have hQ_eq : Q = ∏ j ∈ Finset.Icc 1 (m + 1), (β.parts.count j).factorial := by
            refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) ?_
            intro j hj hj_not
            rw [Finset.mem_Icc] at hj hj_not
            have hj_gt : m + 1 - k < j := by omega
            have hj_not_mem : j ∉ β.parts := fun hjb ↦
              absurd (Nat.Partition.le_of_mem_parts hjb) (not_le_of_gt hj_gt)
            rw [Multiset.count_eq_zero.mpr hj_not_mem, Nat.factorial_zero]
          have hP_eq : P = α.parts.count k * Q := by
            rw [hQ_eq]
            dsimp [P]
            rw [Finset.prod_eq_prod_sdiff_singleton_mul hk,
              Finset.prod_eq_prod_sdiff_singleton_mul hk]
            have hsdiff_eq :
                (∏ j ∈ Finset.Icc 1 (m + 1) \ {k}, (α.parts.count j).factorial) =
                  ∏ j ∈ Finset.Icc 1 (m + 1) \ {k}, (β.parts.count j).factorial := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjk : j ≠ k := fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr h)
              simp only [β, Nat.Partition.partitionWithPartEquiv_apply_parts]
              rw [Multiset.count_erase_of_ne hjk]
            have hcnt_pos : α.parts.count k ≠ 0 := Multiset.count_ne_zero.mpr hmem
            have hbeta_k : β.parts.count k = α.parts.count k - 1 := by
              simp only [β, Nat.Partition.partitionWithPartEquiv_apply_parts]
              exact Multiset.count_erase_self k α.parts
            have hfac : (α.parts.count k).factorial =
                α.parts.count k * (β.parts.count k).factorial := by
              rw [hbeta_k]
              exact (Nat.mul_factorial_pred hcnt_pos).symm
            rw [hsdiff_eq, hfac]
            ring
          have hlt : m + 1 - k < m + 1 := by
            have hk_pos := α.parts_pos hmem
            omega
          have hih := ih (m + 1 - k) hlt β
          have hcard_beta : β.parts.card = α.parts.card - 1 := by
            simp only [β, Nat.Partition.partitionWithPartEquiv_apply_parts]
            rw [Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
          rw [hP_eq, ← mul_assoc, mul_comm (tilingCoeff 1 (m + 1 - k) β) (α.parts.count k),
            mul_assoc, hih, hcard_beta]
        · rw [dite_eq_right hmem, zero_mul, Multiset.count_eq_zero.mpr hmem, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_cnt : ∑ k ∈ Finset.Icc 1 (m + 1), α.parts.count k = α.parts.card := by
        refine Multiset.sum_count_eq_card fun a ha ↦ ?_
        exact Finset.mem_Icc.mpr ⟨α.parts_pos ha, Nat.Partition.le_of_mem_parts ha⟩
      rw [hsum_cnt]
      have hne_zero : α.parts.card ≠ 0 := by
        intro hzero
        have hemp : α.parts = 0 := Multiset.card_eq_zero.mp hzero
        have hsum0 := α.parts_sum
        rw [hemp, Multiset.sum_zero] at hsum0
        omega
      exact Nat.mul_factorial_pred hne_zero

end Papers.arxiv_2211_02550
