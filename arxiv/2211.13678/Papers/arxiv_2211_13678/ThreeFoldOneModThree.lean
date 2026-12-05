module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13678.CriticalNumbers
public import Papers.arxiv_2211_13678.CyclicTwoIntervals

/-!
# Three-Fold Sumsets When All Divisors of $|G|$ Are $1 \pmod 3$ (Theorem 4.4)

This module proves Claims 1–3 and Theorem 4.4
of Béla Bajnok and Péter Pál Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`),
under standard Lean axioms: for every finite additive abelian group $G$ of order $n$ whose divisors
are all congruent to $1 \pmod 3$ and which is not an elementary abelian $7$-group,
$$S(G, 3) = \{n - 3, n - 1\}.$$

## Main declarations

- `Papers.arxiv_2211_13678.claim1_one_mod_three`: Claim 1 (`S(G, 3) ⊆ {n - 3, n - 2, n - 1}`).
- `Papers.arxiv_2211_13678.claim2_one_mod_three`: Claim 2 (`{n - 3, n - 1} ⊆ S(G, 3)` when `G`
  is not an elementary abelian `7`-group).
- `Papers.arxiv_2211_13678.claim3_one_mod_three`: Claim 3 (`n - 2 ∉ S(G, 3)`).
- `Papers.arxiv_2211_13678.thm_three_sumset_all_divisors_one_mod_three`: Theorem 4.4.

## Source correspondence

- Section 4 (`arXiv:2211.13678`, lines 529–616): Theorem 4.4 and Claims 1–3.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Arithmetic, Critical Number, and Stabilizer Preliminaries -/

section PrelimBounds

private lemma card_nsmul_eq_zero_of_fintype {H : Type*} [AddCommGroup H] [Fintype H] (g : H) :
    Fintype.card H • g = 0 := by
  have hsum : ∑ x : H, (g + x) = ∑ x : H, x :=
    Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun _ ↦ rfl)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
  exact add_right_cancel (hsum.trans (zero_add _).symm)

private lemma card_ge_two_of_not_elemAbelian_seven {G : Type*} [AddCommGroup G] [Fintype G]
    (hnot7 : ¬ IsElemAbelianPGroup 7 G) :
    2 ≤ Fintype.card G := by
  by_contra hlt
  have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact hnot7 (isElemAbelianPGroup_iff.mpr ⟨by decide, fun _ ↦ Subsingleton.elim _ _⟩)

private lemma mod_six_eq_one_of_dvd {n d : ℕ} (hmod1 : ∀ m : ℕ, m ∣ n → m % 3 = 1)
    (hd : d ∣ n) :
    d % 6 = 1 := by
  have hd3 : d % 3 = 1 := hmod1 d hd
  have hnot2 : ¬ 2 ∣ d := fun h2d ↦ by have := hmod1 2 (h2d.trans hd); omega
  omega

private lemma hCriticalNumber_three_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    hCriticalNumber G 3 = (Fintype.card G - 1) / 3 + 1 := by
  have hcrit := hCriticalNumber_three_of_no_prime_two_mod_three (G := G) fun p _ hpd ↦ by
    have := hmod1 p hpd; omega
  have hn1 : Fintype.card G % 3 = 1 := hmod1 _ dvd_rfl
  omega

private lemma stabilizer_three_eq_one_and_card_bounds {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hn2 : 2 ≤ Fintype.card G)
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) {A : Finset G}
    (hinc : IsHIncomplete 3 A) (hmax : #A = hCriticalNumber G 3 - 1) :
    #(3 • A).addStabilizer = 1 ∧
      Fintype.card G - 3 ≤ #(3 • A) ∧ #(3 • A) < Fintype.card G := by
  classical
  have hcrit := hCriticalNumber_three_eq hmod1
  have hA_card : #A = (Fintype.card G - 1) / 3 := by omega
  have hn_mod : Fintype.card G % 6 = 1 := mod_six_eq_one_of_dvd hmod1 dvd_rfl
  let H := AddAction.stabilizer G (3 • A)
  let K := (3 • A).addStabilizer
  let d := Fintype.card (G ⧸ H)
  let k₁ := #(A.image (QuotientAddGroup.mk' H))
  let k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
  have hlem : A + K = A ∧ (3 • A) + K = 3 • A ∧ #A = k₁ * #K ∧ #(3 • A) = k₂ * #K ∧
      Fintype.card G = d * #K ∧ 3 * k₁ - 3 + 1 ≤ k₂ ∧ k₂ < d :=
    lemma_k2_ge (by omega : 1 ≤ 3) hinc hmax
  rcases hlem with ⟨_, _, hcardA, hcard3A, hcardG, hk2_ge, hk2_lt⟩
  have hmul_one : (d - 3 * k₁) * #K = 1 := by
    calc (d - 3 * k₁) * #K = d * #K - 3 * (k₁ * #K) := by rw [Nat.sub_mul]; ring_nf
      _ = Fintype.card G - 3 * #A := by rw [← hcardG, ← hcardA]
      _ = 1 := by omega
  have hK1 : #K = 1 := Nat.eq_one_of_mul_eq_one_left hmul_one
  rw [hK1, mul_one] at hcardA hcard3A hcardG
  refine ⟨hK1, ?_, ?_⟩ <;> omega

end PrelimBounds

/-! ### 2. Claim 1 and Claim 2 -/

section Claim1AndClaim2

/-- **Claim 1** in the proof of Theorem 4.4 (`arXiv:2211.13678`, lines 540–545): if `2 ≤ |G|`
and all divisors of `n = |G|` are congruent to `1 mod 3`, then
`S(G, 3) ⊆ {n - 3, n - 2, n - 1}`. -/
theorem claim1_one_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hn2 : 2 ≤ Fintype.card G) (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    maxHIncompleteSumsetSizes G 3 ⊆
      {Fintype.card G - 3, Fintype.card G - 2, Fintype.card G - 1} := by
  classical
  intro s hs
  obtain ⟨A, hinc, hmax, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hs
  obtain ⟨_, hlo, hhi⟩ := stabilizer_three_eq_one_and_card_bounds hn2 hmod1 hinc hmax
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **Claim 2** in the proof of Theorem 4.4 (`arXiv:2211.13678`, lines 548–554): if all divisors
of `n = |G|` are congruent to `1 mod 3` and `G` is not an elementary abelian `7`-group, then
`{n - 3, n - 1} ⊆ S(G, 3)`. -/
theorem claim2_one_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1)
    (hnot7 : ¬ IsElemAbelianPGroup 7 G) :
    {Fintype.card G - 3, Fintype.card G - 1} ⊆ maxHIncompleteSumsetSizes G 3 := by
  classical
  have hn2 : 2 ≤ Fintype.card G := card_ge_two_of_not_elemAbelian_seven hnot7
  have hn_mod6 : Fintype.card G % 6 = 1 := mod_six_eq_one_of_dvd hmod1 dvd_rfl
  have hn7 : 7 ≤ Fintype.card G := by omega
  have hcrit := hCriticalNumber_three_eq hmod1
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · obtain ⟨A, hA_card, h3A_card⟩ := exists_one_mod_three_incomplete_n_sub_three hn2 hmod1
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hinc : IsHIncomplete 3 A := (isHIncomplete_iff_card_lt hAne).mpr (by omega)
    exact mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, by omega, h3A_card⟩
  · obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, hm_last⟩ := exists_invariantFactor_pi_zmod hn2
    have hm_pos : ∀ k, 0 < m k := fun k ↦ (hm_gt1 k).pos
    have hm_mod6 : ∀ k : Fin (r + 1), m k % 6 = 1 := fun k ↦
      mod_six_eq_one_of_dvd hmod1 (hm_prod ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ k))
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hexp_ne7 : AddMonoid.exponent G ≠ 7 := fun hexp ↦
      hnot7 ((isElemAbelianPGroup_nontrivial_iff_exponent_eq (by decide) G).mpr hexp)
    have hlast_ge13 : 13 ≤ m (Fin.last r) := by
      have hgt1 := hm_gt1 (Fin.last r)
      have h6 := hm_mod6 (Fin.last r)
      have hne7 : m (Fin.last r) ≠ 7 := hm_last ▸ hexp_ne7
      omega
    have hdvd3 : ∀ k : Fin (r + 1), 3 ∣ m k - 1 := fun k ↦ by have := hm_mod6 k; omega
    obtain ⟨_, hdigits⟩ := mixedRadixDigits_pred_div hm_pos (by omega : 1 ≤ 3) hdvd3
    let M := (Fintype.card G - 1) / 3
    have hM_eq : ((∏ j : Fin (r + 1), m j) - 1) / 3 = M := by rw [hm_prod]
    have hM_lt : M < ∏ k : Fin (r + 1), m k := by rw [hm_prod]; dsimp [M]; omega
    have hq_bound : ∀ k : Fin (r + 1), 3 * mixedRadixDigits m M k < m k := fun k ↦ by
      rw [← hM_eq, hdigits k, Nat.mul_div_cancel' (hdvd3 k)]; have := hm_pos k; omega
    have hq_last3 : 3 ≤ mixedRadixDigits m M (Fin.last r) := by
      rw [← hM_eq, hdigits (Fin.last r)]; omega
    have hmod := (prop_initial_segments hm_pos e hM_lt (by omega : 1 ≤ 3) hq_bound).2 hq_last3
    let A := modifiedInitialSegment hm_pos e M
    have hA_card : #A = M := hmod.1
    have h3A_card : #(3 • A) = Fintype.card G - 1 := by rw [hmod.2]; dsimp [M]; omega
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hinc : IsHIncomplete 3 A := (isHIncomplete_iff_card_lt hAne).mpr (by omega)
    exact mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, by omega, h3A_card⟩

end Claim1AndClaim2

/-! ### 3. Claim 3 and Theorem 4.4 -/

section Claim3AndMainTheorem

private lemma exists_missing_pair_and_sdiff_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hn2 : 2 ≤ Fintype.card G)
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) {A : Finset G}
    (hinc : IsHIncomplete 3 A) (hmax : #A = hCriticalNumber G 3 - 1)
    (h3A : #(3 • A) = Fintype.card G - 2) :
    ∃ x y : G, x ≠ y ∧ Finset.univ \ (3 • A) = {x, y} ∧ #(A \ ((x - y) +ᵥ A)) ≤ 2 := by
  have hn_mod6 : Fintype.card G % 6 = 1 := mod_six_eq_one_of_dvd hmod1 dvd_rfl
  have hcrit := hCriticalNumber_three_eq hmod1
  have hA_card : #A = (Fintype.card G - 1) / 3 := by omega
  obtain ⟨hAne, _⟩ := isHIncomplete_iff.mp hinc
  obtain ⟨hK3_eq1, _, _⟩ := stabilizer_three_eq_one_and_card_bounds hn2 hmod1 hinc hmax
  have hstab_sub : (2 • A).addStabilizer ⊆ (3 • A).addStabilizer := by
    intro g hg
    rw [Finset.mem_addStabilizer_iff_mem_stabilizer (nsmul_nonempty hAne),
      AddAction.mem_stabilizer_iff] at hg ⊢
    have hvadd : g +ᵥ (2 • A + A) = (g +ᵥ (2 • A)) + A := by
      ext z; simp [Finset.mem_vadd_finset, Finset.mem_add, add_assoc]
    rw [succ_nsmul A 2, hvadd, hg]
  have hK2_pos : 1 ≤ #(2 • A).addStabilizer :=
    (Finset.addStabilizer_nonempty (nsmul_nonempty hAne)).card_pos
  have hK2_le1 : #(2 • A).addStabilizer ≤ 1 :=
    (Finset.card_le_card hstab_sub).trans hK3_eq1.le
  have hkneser2 := kneser_nsmul (by omega : 1 ≤ 2) hAne
  have hcompl2A_le : #(Finset.univ \ (2 • A)) ≤ #A + 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hcompl3A_card : #(Finset.univ \ (3 • A)) = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3A]; omega
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcompl3A_card
  have hx_not : x ∉ 3 • A := (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_self x {y})).2
  have hy_not : y ∉ 3 • A :=
    (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
  let subMap (z : G) : G ↪ G := ⟨fun a ↦ z - a, fun _ _ h ↦ sub_right_injective h⟩
  let B₁ := A.map (subMap x)
  let B₂ := A.map (subMap y)
  have hsub_compl : ∀ z : G, z ∉ 3 • A → A.map (subMap z) ⊆ Finset.univ \ (2 • A) := by
    intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 ↦ hz ?_⟩
    rw [succ_nsmul A 2]
    exact Finset.mem_add.mpr ⟨z - a, h2, a, ha, sub_add_cancel z a⟩
  have hunion_le : #(B₁ ∪ B₂) ≤ #A + 2 :=
    (Finset.card_le_card (Finset.union_subset (hsub_compl x hx_not) (hsub_compl y hy_not))).trans
      hcompl2A_le
  have hsdiff_B : #(B₁ \ B₂) ≤ 2 := by
    have hcard_u : #(B₁ \ B₂) + #B₂ = #(B₁ ∪ B₂) := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    have hB₂_card : #B₂ = #A := Finset.card_map _
    omega
  have hmap_sdiff : (A \ ((x - y) +ᵥ A)).map (subMap x) ⊆ B₁ \ B₂ := by
    intro w hw
    obtain ⟨a, ha_sdiff, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨ha, ha_not⟩ := Finset.mem_sdiff.mp ha_sdiff
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem _ ha, fun hB₂ ↦ ha_not ?_⟩
    obtain ⟨a', ha', heq⟩ := Finset.mem_map.mp hB₂
    change y - a' = x - a at heq
    refine Finset.mem_vadd_finset.mpr ⟨a', ha', ?_⟩
    have h1 : x = y - a' + a := eq_add_of_sub_eq heq.symm
    change (x - y) + a' = a
    rw [h1]; abel
  refine ⟨x, y, hxy, hpair, ?_⟩
  calc #(A \ ((x - y) +ᵥ A)) = #((A \ ((x - y) +ᵥ A)).map (subMap x)) := (Finset.card_map _).symm
    _ ≤ #(B₁ \ B₂) := Finset.card_le_card hmap_sdiff
    _ ≤ 2 := hsdiff_B

private lemma exists_zmod_addHom_zmultiples {G : Type*} [AddCommGroup G] [Fintype G]
    {ℓ : G} (hℓ : ℓ ≠ 0) :
    2 ≤ Nat.card (AddSubgroup.zmultiples ℓ) ∧
      Nat.card (AddSubgroup.zmultiples ℓ) ∣ Fintype.card G ∧
      Fintype.card G =
        Fintype.card (G ⧸ AddSubgroup.zmultiples ℓ) * Nat.card (AddSubgroup.zmultiples ℓ) ∧
      ∃ ι : ZMod (Nat.card (AddSubgroup.zmultiples ℓ)) →+ G,
        Function.Injective ι ∧ ι 1 = ℓ ∧
        (∀ g : G, g ∈ AddSubgroup.zmultiples ℓ ↔ ∃ j, ι j = g) := by
  classical
  set K := AddSubgroup.zmultiples ℓ
  set k := Nat.card K
  have hk_eq_card : k = Fintype.card K := Nat.card_eq_fintype_card
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  have hℓK : (⟨ℓ, AddSubgroup.mem_zmultiples ℓ⟩ : K) ≠ 0 := fun h0 ↦ hℓ (congrArg Subtype.val h0)
  have : Nontrivial K := ⟨⟨0, ⟨ℓ, AddSubgroup.mem_zmultiples ℓ⟩, hℓK.symm⟩⟩
  have hk2 : 2 ≤ k := hk_eq_card ▸ Fintype.one_lt_card
  have : NeZero k := ⟨by omega⟩
  have hk_nsmul_zero : k • ℓ = 0 := by
    have h0 := card_nsmul_eq_zero_of_fintype (⟨ℓ, AddSubgroup.mem_zmultiples ℓ⟩ : K)
    rw [← hk_eq_card] at h0
    exact congrArg Subtype.val h0
  have hmod_nsmul : ∀ m : ℕ, (m % k) • ℓ = m • ℓ := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m k]
    rw [add_nsmul, mul_nsmul, hk_nsmul_zero, nsmul_zero, add_zero]
  let ι : ZMod k →+ G :=
    { toFun := fun j ↦ j.val • ℓ
      map_zero' := by simp
      map_add' := fun j₁ j₂ ↦ by
        change (j₁ + j₂).val • ℓ = j₁.val • ℓ + j₂.val • ℓ
        rw [ZMod.val_add, hmod_nsmul, add_nsmul] }
  have hι_one : ι 1 = ℓ := by change (1 : ZMod k).val • ℓ = ℓ; rw [ZMod.val_one'' (by omega)]; simp
  let f : ZMod k → K := fun j ↦ ⟨ι j, nsmul_mem (AddSubgroup.mem_zmultiples ℓ) j.val⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    exact ⟨z • 1, Subtype.ext (by change ι (z • 1) = z • ℓ; rw [map_zsmul, hι_one])⟩
  have himg_univ : Finset.univ.image f = Finset.univ := Finset.eq_univ_of_forall fun y ↦ by
    obtain ⟨j, hj⟩ := hf_surj y
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Finset.injOn_of_card_image_eq
      (by rw [himg_univ, Finset.card_univ, Finset.card_univ, ZMod.card, hk_eq_card])
      (Finset.mem_univ j₁) (Finset.mem_univ j₂) h
  have hι_inj : Function.Injective ι := fun _ _ h ↦ hf_inj (Subtype.ext h)
  have hι_mem : ∀ g : G, g ∈ K ↔ ∃ j : ZMod k, ι j = g := fun g ↦
    ⟨fun hg ↦ ⟨(hf_surj ⟨g, hg⟩).choose, congrArg Subtype.val (hf_surj ⟨g, hg⟩).choose_spec⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (f j).2⟩
  exact ⟨hk2, ⟨Fintype.card (G ⧸ K), by rw [hlag, mul_comm]⟩, hlag, ι, hι_inj, hι_one, hι_mem⟩

private def cosetEmb {G : Type*} [AddCommGroup G] {k : ℕ} (ι : ZMod k →+ G)
    (hι : Function.Injective ι) (g₀ : G) : ZMod k ↪ G :=
  ⟨fun j ↦ g₀ + ι j, fun _ _ h ↦ hι (add_left_cancel h)⟩

private def cosetSlice {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ} [NeZero k]
    (ι : ZMod k →+ G) (g₀ : G) (X : Finset G) : Finset (ZMod k) :=
  Finset.univ.filter (fun j : ZMod k ↦ g₀ + ι j ∈ X)

private lemma cosetSlice_map_eq_filter {G Q : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup Q] [DecidableEq Q] (mk : G →+ Q) {k : ℕ} [NeZero k] {ι : ZMod k →+ G}
    (hι : Function.Injective ι) (hker : ∀ g : G, mk g = 0 ↔ ∃ j : ZMod k, ι j = g)
    (g₀ : G) (X : Finset G) :
    (cosetSlice ι g₀ X).map (cosetEmb ι hι g₀) = X.filter (fun g ↦ mk g = mk g₀) := by
  ext g
  simp only [cosetSlice, cosetEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hgX, rfl⟩
    refine ⟨hgX, ?_⟩
    change mk (g₀ + ι j) = mk g₀
    rw [map_add, (hker (ι j)).mpr ⟨j, rfl⟩, add_zero]
  · rintro ⟨hgX, hmk⟩
    have hdiff_zero : mk (g - g₀) = 0 := by rw [map_sub, hmk, sub_self]
    obtain ⟨j, hj⟩ := (hker (g - g₀)).mp hdiff_zero
    exact ⟨j, by rwa [hj, add_sub_cancel], by change g₀ + ι j = g; rw [hj, add_sub_cancel]⟩

private lemma card_sdiff_one_vadd_cosetSlice {G Q : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup Q] [DecidableEq Q] (mk : G →+ Q) {k : ℕ} [NeZero k] {ι : ZMod k →+ G}
    (hι : Function.Injective ι) (hker : ∀ g : G, mk g = 0 ↔ ∃ j : ZMod k, ι j = g)
    (g₀ : G) (X : Finset G) :
    #(cosetSlice ι g₀ X \ ((1 : ZMod k) +ᵥ cosetSlice ι g₀ X)) =
      #((X \ ((ι 1) +ᵥ X)).filter (fun g ↦ mk g = mk g₀)) := by
  let emb := cosetEmb ι hι g₀
  let S := cosetSlice ι g₀ X
  rw [← Finset.card_map emb, Finset.map_sdiff]
  congr 1
  have hS_map := cosetSlice_map_eq_filter mk hι hker g₀ X
  have hvadd_map : ((1 : ZMod k) +ᵥ S).map emb = (ι 1) +ᵥ (S.map emb) := by
    ext g; simp only [emb, cosetEmb, Finset.mem_map, Finset.mem_vadd_finset]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨g₀ + ι j, ⟨j, hj, rfl⟩, ?_⟩
      change ι 1 + (g₀ + ι j) = g₀ + ι (1 + j); rw [map_add]; abel
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨1 + j, ⟨j, hj, rfl⟩, ?_⟩
      change g₀ + ι (1 + j) = ι 1 + (g₀ + ι j); rw [map_add]; abel
  rw [hvadd_map, hS_map]
  have hℓK : mk (ι 1) = 0 := (hker (ι 1)).mpr ⟨1, rfl⟩
  ext g; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_vadd_finset]
  refine ⟨fun ⟨⟨hgX, hmk⟩, hnot⟩ ↦ ⟨⟨hgX, fun ⟨a, haX, hga⟩ ↦ hnot ⟨a, ⟨haX, ?_⟩, hga⟩⟩, hmk⟩,
    fun ⟨⟨hgX, hnot⟩, hmk⟩ ↦ ⟨⟨hgX, hmk⟩, fun ⟨a, ⟨haX, _⟩, hga⟩ ↦ hnot ⟨a, haX, hga⟩⟩⟩
  change ι 1 + a = g at hga
  have hmka : mk (ι 1 + a) = mk g₀ := hga.symm ▸ hmk
  rwa [map_add, hℓK, zero_add] at hmka

private lemma map_cosetEmb_add {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    [DecidableEq (ZMod k)] {ι : ZMod k →+ G} (hι : Function.Injective ι)
    (g₁ g₂ : G) (S₁ S₂ : Finset (ZMod k)) :
    S₁.map (cosetEmb ι hι g₁) + S₂.map (cosetEmb ι hι g₂) =
      (S₁ + S₂).map (cosetEmb ι hι (g₁ + g₂)) := by
  ext g; simp only [cosetEmb, Finset.mem_add, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j₁, hj₁, rfl⟩, _, ⟨j₂, hj₂, rfl⟩, rfl⟩
    refine ⟨j₁ + j₂, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, ?_⟩
    change (g₁ + g₂) + ι (j₁ + j₂) = (g₁ + ι j₁) + (g₂ + ι j₂); rw [map_add]; abel
  · rintro ⟨_, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, rfl⟩
    refine ⟨g₁ + ι j₁, ⟨j₁, hj₁, rfl⟩, g₂ + ι j₂, ⟨j₂, hj₂, rfl⟩, ?_⟩
    change (g₁ + ι j₁) + (g₂ + ι j₂) = (g₁ + g₂) + ι (j₁ + j₂); rw [map_add]; abel

private lemma nsmul_map_cosetEmb {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    [DecidableEq (ZMod k)] {ι : ZMod k →+ G} (hι : Function.Injective ι)
    (h : ℕ) (g₀ : G) (S : Finset (ZMod k)) :
    h • (S.map (cosetEmb ι hι g₀)) = (h • S).map (cosetEmb ι hι (h • g₀)) := by
  induction h with
  | zero => ext g; simp [cosetEmb]
  | succ m ih => rw [succ_nsmul, succ_nsmul, succ_nsmul, ih, map_cosetEmb_add]

private lemma two_partial_cosets_contradiction {Q : Type*} [AddCommGroup Q] [Fintype Q]
    [DecidableEq Q] (hQ_mod6 : Fintype.card Q % 6 = 1) {k : ℕ} (hk7 : 7 ≤ k)
    (hk_mod6 : k % 6 = 1) {G : Type*} [AddCommGroup G] [DecidableEq G]
    (mk : G →+ Q) {ι : ZMod k →+ G} (hι : Function.Injective ι)
    (hmk_ι : ∀ j : ZMod k, mk (ι j) = 0)
    {g₁ g₂ : G} (hq₁₂ : mk g₁ ≠ mk g₂) {a₁ r₁ a₂ r₂ : ℕ}
    (hr₁_pos : 1 ≤ r₁) (hr₁_lt : r₁ < k) (hr₂_pos : 1 ≤ r₂) (hr₂_lt : r₂ < k)
    (hr_sum_mod : (r₁ + r₂) % k = (k - 1) / 3) (qstar : Q)
    (hR3 : #((3 • ((zmodInterval k a₁ r₁).map (cosetEmb ι hι g₁) ∪
      (zmodInterval k a₂ r₂).map (cosetEmb ι hι g₂))).filter (fun g ↦ mk g = qstar)) = k - 2) :
    False := by
  let I₁ := zmodInterval k a₁ r₁; let I₂ := zmodInterval k a₂ r₂
  let A₁ := I₁.map (cosetEmb ι hι g₁); let A₂ := I₂.map (cosetEmb ι hι g₂)
  let C₀ := 3 • A₁; let C₁ := 2 • A₁ + A₂; let C₂ := A₁ + 2 • A₂; let C₃ := 3 • A₂
  have h3union : 3 • (A₁ ∪ A₂) = C₀ ∪ C₁ ∪ C₂ ∪ C₃ := by
    have h3 : ∀ X : Finset G, (3 : ℕ) • X = (X + X) + X := fun X ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    ext z; simp only [C₀, C₁, C₂, C₃, h3, two_nsmul, Finset.mem_union, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx | hx, y, hy | hy, rfl⟩, w, hw | hw, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x + w, ⟨x, hx, w, hw, rfl⟩, y, hy, by abel⟩))
      · exact Or.inl (Or.inr ⟨x, hx, y + w, ⟨y, hy, w, hw, rfl⟩, by abel⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨y + w, ⟨y, hy, w, hw, rfl⟩, x, hx, by abel⟩))
      · exact Or.inl (Or.inr ⟨y, hy, x + w, ⟨x, hx, w, hw, rfl⟩, by abel⟩)
      · exact Or.inl (Or.inr ⟨w, hw, x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩)
      · exact Or.inr ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    · rintro (((⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩ | ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩) |
          ⟨x, hx, _, ⟨y, hy, w, hw, rfl⟩, rfl⟩) | ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩)
      · exact ⟨x + y, ⟨x, Or.inl hx, y, Or.inl hy, rfl⟩, w, Or.inl hw, rfl⟩
      · exact ⟨x + y, ⟨x, Or.inl hx, y, Or.inl hy, rfl⟩, w, Or.inr hw, rfl⟩
      · exact ⟨x + y, ⟨x, Or.inl hx, y, Or.inr hy, rfl⟩, w, Or.inr hw, by abel⟩
      · exact ⟨x + y, ⟨x, Or.inr hx, y, Or.inr hy, rfl⟩, w, Or.inr hw, rfl⟩
  have hC₀_eq : C₀ = (3 • I₁).map (cosetEmb ι hι (3 • g₁)) := nsmul_map_cosetEmb hι 3 g₁ I₁
  have hC₁_eq : C₁ = (2 • I₁ + I₂).map (cosetEmb ι hι (2 • g₁ + g₂)) := by
    dsimp [C₁]; rw [nsmul_map_cosetEmb hι 2 g₁ I₁, map_cosetEmb_add]
  have hC₂_eq : C₂ = (I₁ + 2 • I₂).map (cosetEmb ι hι (g₁ + 2 • g₂)) := by
    dsimp [C₂]; rw [nsmul_map_cosetEmb hι 2 g₂ I₂, map_cosetEmb_add]
  have hC₃_eq : C₃ = (3 • I₂).map (cosetEmb ι hι (3 • g₂)) := nsmul_map_cosetEmb hι 3 g₂ I₂
  have hmk_map : ∀ (g₀ : G) (S : Finset (ZMod k)) (z : G),
      z ∈ S.map (cosetEmb ι hι g₀) → mk z = mk g₀ := by
    intro g₀ S z hz; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    change mk (g₀ + ι j) = mk g₀; rw [map_add, hmk_ι j, add_zero]
  let q₁ := mk g₁; let q₂ := mk g₂; let δ := q₁ - q₂
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hq₁₂
  have hQ_nsmul_δ : (6 * (Fintype.card Q / 6) + 1) • δ = 0 := by
    rw [show 6 * (Fintype.card Q / 6) + 1 = Fintype.card Q by omega]
    exact card_nsmul_eq_zero_of_fintype δ
  have h2δ_ne : 2 • δ ≠ 0 := fun h2 ↦ hδ_ne <| by
    have h := congrArg (· + δ) (congrArg ((3 * (Fintype.card Q / 6)) • ·) h2)
    rw [smul_zero, zero_add, ← mul_nsmul', ← succ_nsmul,
      show 3 * (Fintype.card Q / 6) * 2 + 1 = 6 * (Fintype.card Q / 6) + 1 by ring, hQ_nsmul_δ] at h
    exact h.symm
  have h3δ_ne : 3 • δ ≠ 0 := fun h3 ↦ hδ_ne <| by
    have h := congrArg (· + δ) (congrArg ((2 * (Fintype.card Q / 6)) • ·) h3)
    rw [smul_zero, zero_add, ← mul_nsmul', ← succ_nsmul,
      show 2 * (Fintype.card Q / 6) * 3 + 1 = 6 * (Fintype.card Q / 6) + 1 by ring, hQ_nsmul_δ] at h
    exact h.symm
  let c₀ : Q := 3 • q₁; let c₁ : Q := 2 • q₁ + q₂
  let c₂ : Q := q₁ + 2 • q₂; let c₃ : Q := 3 • q₂
  have hc₀₁ : c₀ ≠ c₁ := fun h ↦ hδ_ne <| by
    rw [show δ = c₀ - c₁ by dsimp [c₀, c₁, δ]; rw [succ_nsmul q₁ 2]; abel, sub_eq_zero.mpr h]
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ hδ_ne <| by
    rw [show δ = c₁ - c₂ by dsimp [c₁, c₂, δ]; rw [two_nsmul, two_nsmul]; abel, sub_eq_zero.mpr h]
  have hc₂₃ : c₂ ≠ c₃ := fun h ↦ hδ_ne <| by
    rw [show δ = c₂ - c₃ by dsimp [c₂, c₃, δ]; rw [succ_nsmul q₂ 2]; abel, sub_eq_zero.mpr h]
  have hc₀₂ : c₀ ≠ c₂ := fun h ↦ h2δ_ne <| by
    rw [show 2 • δ = c₀ - c₂ by
      dsimp [c₀, c₂, δ]; rw [succ_nsmul q₁ 2, two_nsmul, two_nsmul, two_nsmul]; abel,
      sub_eq_zero.mpr h]
  have hc₁₃ : c₁ ≠ c₃ := fun h ↦ h2δ_ne <| by
    rw [show 2 • δ = c₁ - c₃ by
      dsimp [c₁, c₃, δ]; rw [succ_nsmul q₂ 2, two_nsmul, two_nsmul, two_nsmul]; abel,
      sub_eq_zero.mpr h]
  have hc₀₃ : c₀ ≠ c₃ := fun h ↦ h3δ_ne <| by
    rw [show 3 • δ = c₀ - c₃ by dsimp [c₀, c₃, δ]; rw [nsmul_sub], sub_eq_zero.mpr h]
  have hfilt_const : ∀ (X : Finset G) (c : Q), (∀ z ∈ X, mk z = c) →
      X.filter (fun g ↦ mk g = qstar) = if c = qstar then X else ∅ := by
    intro X c hX; split_ifs with hc
    · exact Finset.filter_true_of_mem fun z hz ↦ (hX z hz).trans hc
    · exact Finset.filter_false_of_mem fun z hz hq ↦ hc ((hX z hz).symm.trans hq)
  have hmk₀ : ∀ z ∈ C₀, mk z = c₀ := fun z hz ↦
    (hmk_map _ _ z (hC₀_eq ▸ hz)).trans (map_nsmul mk 3 g₁)
  have hmk₁ : ∀ z ∈ C₁, mk z = c₁ := fun z hz ↦
    (hmk_map _ _ z (hC₁_eq ▸ hz)).trans (by dsimp [c₁, q₁, q₂]; rw [map_add, map_nsmul])
  have hmk₂ : ∀ z ∈ C₂, mk z = c₂ := fun z hz ↦
    (hmk_map _ _ z (hC₂_eq ▸ hz)).trans (by dsimp [c₂, q₁, q₂]; rw [map_add, map_nsmul])
  have hmk₃ : ∀ z ∈ C₃, mk z = c₃ := fun z hz ↦
    (hmk_map _ _ z (hC₃_eq ▸ hz)).trans (map_nsmul mk 3 g₂)
  have hcard₀ : #C₀ = min k (3 * r₁ - 2) := by
    rw [hC₀_eq, Finset.card_map, card_three_nsmul_zmodInterval (by omega) a₁ hr₁_pos]
  have hcard₁ : #C₁ = min k (2 * r₁ + r₂ - 2) := by
    rw [hC₁_eq, Finset.card_map, two_nsmul,
      zmodInterval_add_zmodInterval k a₁ r₁ a₁ r₁ hr₁_pos hr₁_pos,
      card_zmodInterval_add_zmodInterval (by omega) (a₁ + a₁) (by omega) a₂ hr₂_pos]
    congr 1; omega
  have hcard₂ : #C₂ = min k (r₁ + 2 * r₂ - 2) := by
    rw [hC₂_eq, Finset.card_map, two_nsmul,
      zmodInterval_add_zmodInterval k a₂ r₂ a₂ r₂ hr₂_pos hr₂_pos,
      card_zmodInterval_add_zmodInterval (by omega) a₁ hr₁_pos (a₂ + a₂) (by omega)]
    congr 1; omega
  have hcard₃ : #C₃ = min k (3 * r₂ - 2) := by
    rw [hC₃_eq, Finset.card_map, card_three_nsmul_zmodInterval (by omega) a₂ hr₂_pos]
  have hr_cases : r₁ + r₂ = (k - 1) / 3 ∨ r₁ + r₂ = k + (k - 1) / 3 := by
    rcases lt_or_ge (r₁ + r₂) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hr_sum_mod; exact Or.inl hr_sum_mod
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hr_sum_mod; omega
  change #((3 • (A₁ ∪ A₂)).filter (fun g ↦ mk g = qstar)) = k - 2 at hR3
  rw [h3union, Finset.filter_union, Finset.filter_union, Finset.filter_union,
    hfilt_const C₀ c₀ hmk₀, hfilt_const C₁ c₁ hmk₁, hfilt_const C₂ c₂ hmk₂,
    hfilt_const C₃ c₃ hmk₃] at hR3
  by_cases h0 : c₀ = qstar
  · have h1 : c₁ ≠ qstar := h0 ▸ hc₀₁.symm
    have h2 : c₂ ≠ qstar := h0 ▸ hc₀₂.symm
    have h3 : c₃ ≠ qstar := h0 ▸ hc₀₃.symm
    simp only [h0, h1, h2, h3, ↓reduceIte, Finset.union_empty, hcard₀] at hR3; omega
  · by_cases h1 : c₁ = qstar
    · have h2 : c₂ ≠ qstar := h1 ▸ hc₁₂.symm
      have h3 : c₃ ≠ qstar := h1 ▸ hc₁₃.symm
      simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty,
        hcard₁] at hR3; omega
    · by_cases h2 : c₂ = qstar
      · have h3 : c₃ ≠ qstar := h2 ▸ hc₂₃.symm
        simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty,
          hcard₂] at hR3; omega
      · by_cases h3 : c₃ = qstar
        · simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, hcard₃] at hR3; omega
        · simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.card_empty] at hR3
          omega

/-- **Claim 3** in the proof of Theorem 4.4 (`arXiv:2211.13678`, lines 557–616): if `2 ≤ |G|`
and all divisors of `n = |G|` are congruent to `1 mod 3`, then `n - 2 ∉ S(G, 3)`. -/
theorem claim3_one_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hn2 : 2 ≤ Fintype.card G) (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    Fintype.card G - 2 ∉ maxHIncompleteSumsetSizes G 3 := by
  classical
  rintro hmem
  obtain ⟨A, hinc, hmax, h3A⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hmem
  have hn_mod6 : Fintype.card G % 6 = 1 := mod_six_eq_one_of_dvd hmod1 dvd_rfl
  have hcrit := hCriticalNumber_three_eq hmod1
  have hA_card : #A = (Fintype.card G - 1) / 3 := by omega
  obtain ⟨x, y, hxy, hcompl3A, hsdiff_le2⟩ :=
    exists_missing_pair_and_sdiff_le_two hn2 hmod1 hinc hmax h3A
  let ℓ := x - y
  have hℓ_ne : ℓ ≠ 0 := sub_ne_zero.mpr hxy
  set K := AddSubgroup.zmultiples ℓ; set k := Nat.card K
  obtain ⟨hk2, hk_dvd, hlag, ι, hι_inj, hι_one, hι_mem⟩ := exists_zmod_addHom_zmultiples hℓ_ne
  change 2 ≤ k at hk2; change k ∣ Fintype.card G at hk_dvd
  change Fintype.card G = Fintype.card (G ⧸ K) * k at hlag
  have hk_mod6 : k % 6 = 1 := mod_six_eq_one_of_dvd hmod1 hk_dvd
  have hk7 : 7 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  set Q := G ⧸ K; let mk : G →+ Q := QuotientAddGroup.mk' K
  have hker : ∀ g : G, mk g = 0 ↔ ∃ j : ZMod k, ι j = g := fun g ↦ by
    change QuotientAddGroup.mk' K g = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hι_mem g
  have hmk_ι : ∀ j : ZMod k, mk (ι j) = 0 := fun j ↦ (hker (ι j)).mpr ⟨j, rfl⟩
  have hQ_mod6 : Fintype.card Q % 6 = 1 := mod_six_eq_one_of_dvd hmod1 ⟨k, hlag⟩
  let qstar : Q := mk x
  have hmky : mk y = qstar := by
    have hxy_zero : mk (x - y) = 0 :=
      (hker (x - y)).mpr ((hι_mem ℓ).mp (AddSubgroup.mem_zmultiples ℓ))
    rw [map_sub] at hxy_zero; exact (sub_eq_zero.mp hxy_zero).symm
  have hfiber_card : ∀ g₀ : G, #(Finset.univ.filter (fun g : G ↦ mk g = mk g₀)) = k := by
    intro g₀
    rw [← cosetSlice_map_eq_filter mk hι_inj hker g₀ Finset.univ, Finset.card_map,
      show cosetSlice ι g₀ Finset.univ = Finset.univ by ext j; simp [cosetSlice],
      Finset.card_univ, ZMod.card]
  have hx_not_3A : x ∉ 3 • A :=
    (Finset.mem_sdiff.mp (hcompl3A ▸ Finset.mem_insert_self x {y})).2
  have hy_not_3A : y ∉ 3 • A :=
    (Finset.mem_sdiff.mp (hcompl3A ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
  have h3A_qstar_card : #((3 • A).filter (fun g ↦ mk g = qstar)) = k - 2 := by
    let Fstar := Finset.univ.filter (fun g : G ↦ mk g = qstar)
    have hsub : (3 • A).filter (fun g ↦ mk g = qstar) ⊆ Fstar :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hsdiff_eq : Fstar \ ((3 • A).filter (fun g ↦ mk g = qstar)) = {x, y} := by
      ext g
      simp only [Fstar, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hmk, hnot⟩ ↦ ?_, ?_⟩
      · have hg_compl : g ∈ Finset.univ \ (3 • A) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun hg3 ↦ hnot ⟨hg3, hmk⟩⟩
        rwa [hcompl3A, Finset.mem_insert, Finset.mem_singleton] at hg_compl
      · rintro (hgx | hgy)
        · rw [hgx]; exact ⟨rfl, fun ⟨hx3, _⟩ ↦ hx_not_3A hx3⟩
        · rw [hgy]; exact ⟨hmky, fun ⟨hy3, _⟩ ↦ hy_not_3A hy3⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff_eq, Finset.card_pair hxy, hfiber_card x] at hc; omega
  let Aq (q : Q) : Finset G := A.filter (fun g ↦ mk g = q)
  have hAq_le_k : ∀ q : Q, #(Aq q) ≤ k := fun q ↦ by
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (hfiber_card g₀).le
  let P : Finset Q := Finset.univ.filter (fun q : Q ↦ 0 < #(Aq q) ∧ #(Aq q) < k)
  let FullQ : Finset Q := Finset.univ.filter (fun q : Q ↦ #(Aq q) = k)
  let U : Finset G := FullQ.biUnion Aq; let R : Finset G := P.biUnion Aq
  have hmemU_iff : ∀ g : G, g ∈ U ↔ g ∈ A ∧ #(Aq (mk g)) = k := fun g ↦ by
    simp only [U, FullQ, Aq, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, heq, hgA, rfl⟩ ↦ ⟨hgA, heq⟩, fun ⟨hgA, heq⟩ ↦ ⟨mk g, heq, hgA, rfl⟩⟩
  have hmemR_iff : ∀ g : G, g ∈ R ↔ g ∈ A ∧ #(Aq (mk g)) < k := fun g ↦ by
    simp only [R, P, Aq, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨_, hlt⟩, hgA, rfl⟩ ↦ ⟨hgA, hlt⟩, fun ⟨hgA, hlt⟩ ↦
      ⟨mk g, ⟨Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hgA, rfl⟩⟩, hlt⟩, hgA, rfl⟩⟩
  have hU_inv : ∀ u ∈ U, ∀ z : G, mk z = 0 → u + z ∈ U := by
    intro u hu z hz0
    obtain ⟨_, hu_full⟩ := (hmemU_iff u).mp hu
    have hmk_uz : mk (u + z) = mk u := by rw [map_add, hz0, add_zero]
    have hfull_eq : Aq (mk u) = Finset.univ.filter (fun g : G ↦ mk g = mk u) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (by rw [hfiber_card u, hu_full])
    have huz_in_Aq : u + z ∈ Aq (mk u) :=
      hfull_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_uz⟩
    exact (hmemU_iff _).mpr ⟨(Finset.mem_filter.mp huz_in_Aq).1, by rw [hmk_uz, hu_full]⟩
  have h3R_qstar_eq : (3 • R).filter (fun g ↦ mk g = qstar) =
      (3 • A).filter (fun g ↦ mk g = qstar) := by
    have h3_exp : ∀ X : Finset G, (3 : ℕ) • X = (X + X) + X := fun X ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    have hR_sub_A : R ⊆ A := fun g hg ↦ ((hmemR_iff g).mp hg).1
    refine Finset.Subset.antisymm (Finset.filter_subset_filter _ ?_) fun w hw ↦ ?_
    · rw [h3_exp, h3_exp]
      exact Finset.add_subset_add (Finset.add_subset_add hR_sub_A hR_sub_A) hR_sub_A
    · obtain ⟨hw3A, hmkw⟩ := Finset.mem_filter.mp hw
      rw [h3_exp] at hw3A; simp only [Finset.mem_add] at hw3A
      obtain ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩ := hw3A
      have hz0 : mk (x - ((a₁ + a₂) + a₃)) = 0 := by rw [map_sub, hmkw, sub_self]
      have hnotU : ∀ b ∈ A, (∃ c₁ ∈ A, ∃ c₂ ∈ A, (b + c₁) + c₂ = (a₁ + a₂) + a₃) → b ∉ U := by
        rintro b _ ⟨c₁, hc₁, c₂, hc₂, hsum⟩ hbU
        apply hx_not_3A; rw [h3_exp]
        refine Finset.mem_add.mpr
          ⟨(b + (x - ((a₁ + a₂) + a₃))) + c₁,
            Finset.mem_add.mpr ⟨_, ((hmemU_iff _).mp (hU_inv b hbU _ hz0)).1, c₁, hc₁, rfl⟩,
            c₂, hc₂, ?_⟩
        calc ((b + (x - ((a₁ + a₂) + a₃))) + c₁) + c₂
            = ((b + c₁) + c₂) + (x - ((a₁ + a₂) + a₃)) := by abel
          _ = x := by rw [hsum, add_sub_cancel]
      have hmemR : ∀ b ∈ A, b ∉ U → b ∈ R := fun b hbA hbU ↦
        (hmemR_iff b).mpr ⟨hbA, lt_of_le_of_ne (hAq_le_k (mk b))
          (fun heq ↦ hbU ((hmemU_iff b).mpr ⟨hbA, heq⟩))⟩
      refine Finset.mem_filter.mpr ⟨?_, hmkw⟩; rw [h3_exp]
      exact Finset.mem_add.mpr ⟨a₁ + a₂, Finset.mem_add.mpr
        ⟨a₁, hmemR a₁ ha₁ (hnotU a₁ ha₁ ⟨a₂, ha₂, a₃, ha₃, rfl⟩),
          a₂, hmemR a₂ ha₂ (hnotU a₂ ha₂ ⟨a₁, ha₁, a₃, ha₃, by abel⟩), rfl⟩,
        a₃, hmemR a₃ ha₃ (hnotU a₃ ha₃ ⟨a₁, ha₁, a₂, ha₂, by abel⟩), rfl⟩
  have h3R_card : #((3 • R).filter (fun g ↦ mk g = qstar)) = k - 2 := by
    rw [h3R_qstar_eq, h3A_qstar_card]
  have hAq_disj : ∀ S : Finset Q, (S : Set Q).PairwiseDisjoint Aq := fun _ _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hg₁ hg₂ ↦
      hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  have hU_card : #U = #FullQ * k := by
    rw [Finset.card_biUnion (hAq_disj FullQ),
      Finset.sum_congr rfl (fun q hq ↦ (Finset.mem_filter.mp hq).2), Finset.sum_const, smul_eq_mul]
  have hA_eq_UR : #A = #U + #R := by
    have hunion : U ∪ R = A := by
      ext g; simp only [Finset.mem_union, hmemU_iff, hmemR_iff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hgA ↦ (lt_or_eq_of_le (hAq_le_k (mk g))).elim
        (fun hlt ↦ Or.inr ⟨hgA, hlt⟩) (fun heq ↦ Or.inl ⟨hgA, heq⟩)⟩
    have hdisj : Disjoint U R := Finset.disjoint_left.mpr fun g hgU hgR ↦ by
      have := ((hmemU_iff g).mp hgU).2; have := ((hmemR_iff g).mp hgR).2; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hR_mod_k : #R % k = (k - 1) / 3 := by
    let t := (Fintype.card Q - 1) / 3
    have hQ3 : Fintype.card Q = 3 * t + 1 := by dsimp [t]; omega
    have hG_exp : Fintype.card G = k + (3 * t) * k := by
      rw [hlag, hQ3]; ring
    have hA_decomp : #A = (k - 1) / 3 + t * k := by
      have hdiv3 : 3 * ((k - 1) / 3) = k - 1 := by omega
      have htk : 3 * (t * k) = (3 * t) * k := by ring
      have hmul : 3 * ((k - 1) / 3 + t * k) = Fintype.card G - 1 := by
        rw [mul_add, hdiv3, htk, hG_exp]; omega
      omega
    have hmodA : #A % k = (k - 1) / 3 := by
      rw [hA_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rwa [hA_eq_UR, hU_card, add_comm, Nat.add_mul_mod_self_right] at hmodA
  let sq (q : Q) : ℕ := #((A \ (ℓ +ᵥ A)).filter (fun g ↦ mk g = q))
  have hsum_sq_le2 : ∑ q ∈ P, sq q ≤ 2 := by
    calc ∑ q ∈ P, sq q ≤ ∑ q : Q, sq q := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = #(A \ (ℓ +ᵥ A)) :=
          (Finset.card_eq_sum_card_fiberwise fun g _ ↦ Finset.mem_univ (mk g)).symm
      _ ≤ 2 := hsdiff_le2
  choose rep hrep using (QuotientAddGroup.mk'_surjective K : ∀ q : Q, ∃ g₀ : G, mk g₀ = q)
  let Sq (q : Q) : Finset (ZMod k) := cosetSlice ι (rep q) A
  have hSq_map : ∀ q : Q, (Sq q).map (cosetEmb ι hι_inj (rep q)) = Aq q := fun q ↦ by
    have h := cosetSlice_map_eq_filter mk hι_inj hker (rep q) A
    rwa [hrep q] at h
  have hSq_card : ∀ q : Q, #(Sq q) = #(Aq q) := fun q ↦ by rw [← hSq_map q, Finset.card_map]
  have hSq_sdiff : ∀ q : Q, #(Sq q \ ((1 : ZMod k) +ᵥ Sq q)) = sq q := fun q ↦ by
    have h := card_sdiff_one_vadd_cosetSlice mk hι_inj hker (rep q) A
    rwa [hι_one, hrep q] at h
  have hsq_ge1 : ∀ q ∈ P, 1 ≤ sq q := by
    intro q hq; obtain ⟨_, hq_pos, hq_lt⟩ := Finset.mem_filter.mp hq
    by_contra h0
    have hsq0 : #(Sq q \ ((1 : ZMod k) +ᵥ Sq q)) = 0 := by rw [hSq_sdiff]; omega
    rcases eq_empty_or_univ_of_card_sdiff_one_vadd_eq_zero hsq0 with hemp | huniv
    · have hc := hSq_card q; rw [hemp, Finset.card_empty] at hc; omega
    · have hc := hSq_card q; rw [huniv, Finset.card_univ, ZMod.card] at hc; omega
  have hP_le2 : #P ≤ 2 :=
    (by simp : #P = ∑ _q ∈ P, 1).trans_le ((Finset.sum_le_sum hsq_ge1).trans hsum_sq_le2)
  rcases (show #P = 0 ∨ #P = 1 ∨ #P = 2 by omega) with hP0 | hP1 | hP2
  · have hR_emp : R = ∅ := by dsimp [R]; rw [Finset.card_eq_zero.mp hP0, Finset.biUnion_empty]
    rw [hR_emp, Finset.card_empty, Nat.zero_mod] at hR_mod_k; omega
  · obtain ⟨q₁, hP_eq⟩ := Finset.card_eq_one.mp hP1
    obtain ⟨_, _, hq₁_lt⟩ := Finset.mem_filter.mp (hP_eq ▸ Finset.mem_singleton_self q₁)
    have hR_eq : R = Aq q₁ := by dsimp [R]; rw [hP_eq, Finset.singleton_biUnion]
    have hAq₁_card : #(Aq q₁) = (k - 1) / 3 := by rwa [hR_eq, Nat.mod_eq_of_lt hq₁_lt] at hR_mod_k
    have hSq₁_sdiff : #(Sq q₁ \ ((1 : ZMod k) +ᵥ Sq q₁)) ≤ 2 := by
      rw [hSq_sdiff]; have : ∑ q ∈ P, sq q = sq q₁ := by rw [hP_eq, Finset.sum_singleton]
      omega
    have h3R_map : 3 • R = (3 • Sq q₁).map (cosetEmb ι hι_inj (3 • rep q₁)) := by
      rw [hR_eq, ← hSq_map q₁, nsmul_map_cosetEmb]
    have h3R_mk : ∀ g ∈ 3 • R, mk g = 3 • q₁ := by
      intro g hg; rw [h3R_map] at hg; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hg
      change mk (3 • rep q₁ + ι j) = 3 • q₁; rw [map_add, map_nsmul, hrep q₁, hmk_ι j, add_zero]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h3R_card.symm ▸ (by omega : 0 < k - 2))
    have hqstar_eq : qstar = 3 • q₁ :=
      (Finset.mem_filter.mp hw).2.symm.trans (h3R_mk w (Finset.mem_filter.mp hw).1)
    rw [Finset.filter_true_of_mem fun g hg ↦ (h3R_mk g hg).trans hqstar_eq.symm, h3R_map,
      Finset.card_map] at h3R_card
    exact card_three_nsmul_ne_sub_two_of_mod_six_eq_one hk7 hk_mod6
      ((hSq_card q₁).trans hAq₁_card) hSq₁_sdiff h3R_card
  · obtain ⟨q₁, q₂, hq₁₂, hP_eq⟩ := Finset.card_eq_two.mp hP2
    have hq₁_P : q₁ ∈ P := by rw [hP_eq]; simp
    have hq₂_P : q₂ ∈ P := by rw [hP_eq]; simp
    obtain ⟨_, hq₁_pos, hq₁_lt⟩ := Finset.mem_filter.mp hq₁_P
    obtain ⟨_, hq₂_pos, hq₂_lt⟩ := Finset.mem_filter.mp hq₂_P
    have hsq_sum : sq q₁ + sq q₂ ≤ 2 := by rwa [hP_eq, Finset.sum_pair hq₁₂] at hsum_sq_le2
    have hsq₁ := hsq_ge1 q₁ hq₁_P; have hsq₂ := hsq_ge1 q₂ hq₂_P
    obtain ⟨a₁, hSq₁_int⟩ := exists_zmodInterval_of_card_sdiff_one_vadd_eq_one hk2
      (by rw [hSq_sdiff]; omega : #(Sq q₁ \ ((1 : ZMod k) +ᵥ Sq q₁)) = 1)
    obtain ⟨a₂, hSq₂_int⟩ := exists_zmodInterval_of_card_sdiff_one_vadd_eq_one hk2
      (by rw [hSq_sdiff]; omega : #(Sq q₂ \ ((1 : ZMod k) +ᵥ Sq q₂)) = 1)
    let r₁ := #(Aq q₁); let r₂ := #(Aq q₂)
    have hSq₁_eq : Sq q₁ = zmodInterval k a₁ r₁ := by rwa [hSq_card q₁] at hSq₁_int
    have hSq₂_eq : Sq q₂ = zmodInterval k a₂ r₂ := by rwa [hSq_card q₂] at hSq₂_int
    have hR_eq : R = Aq q₁ ∪ Aq q₂ := by
      dsimp [R]; rw [hP_eq, Finset.biUnion_insert, Finset.singleton_biUnion]
    have hR_card : #R = r₁ + r₂ := by
      dsimp [R]; rw [Finset.card_biUnion (hAq_disj P), hP_eq, Finset.sum_pair hq₁₂]
    rw [hR_card] at hR_mod_k
    rw [hR_eq, ← hSq_map q₁, ← hSq_map q₂, hSq₁_eq, hSq₂_eq] at h3R_card
    exact two_partial_cosets_contradiction hQ_mod6 hk7 hk_mod6 mk hι_inj hmk_ι
      (by rwa [hrep q₁, hrep q₂]) hq₁_pos hq₁_lt hq₂_pos hq₂_lt hR_mod_k qstar h3R_card

/-- **Theorem 4.4**: If all divisors of the
order `n = Fintype.card G` of a finite additive abelian group `G` are congruent to `1 mod 3`, and
`G` is not an elementary abelian `7`-group, then
`maxHIncompleteSumsetSizes G 3 = {n - 3, n - 1}`. -/
theorem thm_three_sumset_all_divisors_one_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1)
    (hnot7 : ¬ IsElemAbelianPGroup 7 G) :
    maxHIncompleteSumsetSizes G 3 = {Fintype.card G - 3, Fintype.card G - 1} := by
  have hn2 : 2 ≤ Fintype.card G := card_ge_two_of_not_elemAbelian_seven hnot7
  have h1 := claim1_one_mod_three hn2 hmod1
  have h2 := claim2_one_mod_three hmod1 hnot7
  have h3 := claim3_one_mod_three hn2 hmod1
  refine Finset.Subset.antisymm (fun m hm ↦ ?_) h2
  have hm1 := h1 hm
  have hm_ne : m ≠ Fintype.card G - 2 := fun heq ↦ h3 (heq ▸ hm)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 ⊢
  rcases hm1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd rfl hm_ne
  · exact Or.inr rfl

end Claim3AndMainTheorem

end Papers.arxiv_2211_13678
