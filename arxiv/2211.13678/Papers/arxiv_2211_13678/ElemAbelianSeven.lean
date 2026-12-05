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

public import Papers.arxiv_2211_13678.ElemAbelianSevenFlats

/-!
# Structure Theorem and Sumset Spectrum for Elementary Abelian $7$-Groups

This module completes Section 4 of Béla Bajnok and Péter Pál Pach, *On sumsets of nonbases of
maximum size* (`arXiv:2211.13678`, lines 622–681), proving:

- **Theorem 4.5**: every subset $A \subseteq \mathbb{Z}_7^r$ ($r \ge 1$) of
  size $(7^r - 1) / 3$ with $0 \notin 3A$ admits an ascending flag of subgroups
  $\{0\} = H_0 < H_1 < \cdots < H_r = \mathbb{Z}_7^r$ and elements $a_0, a_0' \in H_1$
  ($a_0 \ne a_0'$), $a_k \in H_{k+1} \setminus H_k$ ($1 \le k \le r - 1$) such that
  $$A = \{a_0, a_0'\} \cup \bigcup_{k=1}^{r-1} (\{a_k, 2 a_k\} + H_k).$$
- **Corollary 4.6**: for every nontrivial finite elementary abelian $7$-group
  $G$ of order $n \ge 2$, $S(G, 3) = \{n - 3\}$.

## Main declarations

- `Papers.arxiv_2211_13678.thm_zmod_seven_pow_structure`: Theorem 4.5.
- `Papers.arxiv_2211_13678.card_three_nsmul_zmod_seven_pow_eq_sub_three`: exact size
  `#(3 • A) = 7 ^ r - 3` when `#A = (7 ^ r - 1) / 3` and `0 ∉ 3 • A`.
- `Papers.arxiv_2211_13678.cor_elem_abelian_seven`: Corollary 4.6.

## Source correspondence

- Section 4 (`arXiv:2211.13678`, lines 622–681): Theorem 4.5 and Corollary 4.6.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

local instance instFactPrimeSevenMain : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Subgroup-Finset & Injection Transport Helpers -/

section Helpers

private noncomputable def subFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G :=
  @Finset.filter G (· ∈ H) (Classical.decPred _) Finset.univ

private lemma mem_subFinset_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} {x : G} :
    x ∈ subFinset H ↔ x ∈ H := by
  simp [subFinset]

private lemma card_subFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) :
    #(subFinset H) = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun x hx ↦ ⟨x, (mem_subFinset_iff.mp hx)⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
  · intro y _; exact ⟨y.1, mem_subFinset_iff.mpr y.2, rfl⟩

private lemma injective_phi {r d : ℕ} {M : AddSubgroup (Fin r → ZMod 7)}
    (eM : M ≃+ (Fin d → ZMod 7)) :
    Function.Injective (M.subtype.comp eM.symm.toAddMonoidHom) :=
  Subtype.val_injective.comp eM.symm.injective

private lemma range_phi {r d : ℕ} {M : AddSubgroup (Fin r → ZMod 7)}
    (eM : M ≃+ (Fin d → ZMod 7)) :
    (M.subtype.comp eM.symm.toAddMonoidHom).range = M := by
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
    AddSubgroup.coe_subtype]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (eM.symm y).2, fun hx ↦ ⟨eM ⟨x, hx⟩, ?_⟩⟩
  simp

private lemma map_strictMono_of_injective {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {φ : U →+ V} (hφ : Function.Injective φ) {K₁ K₂ : AddSubgroup U} (hlt : K₁ < K₂) :
    K₁.map φ < K₂.map φ := by
  refine lt_of_le_of_ne (AddSubgroup.map_mono hlt.le) fun heq ↦ hlt.ne ?_
  ext x
  constructor
  · exact fun hx ↦ hlt.le hx
  · intro hx
    have hmem : φ x ∈ K₁.map φ := by
      rw [heq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hmem
    exact hφ hyx ▸ hy

private lemma natCard_map_of_injective {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {φ : U →+ V} (hφ : Function.Injective φ) (K : AddSubgroup U) :
    Nat.card (K.map φ) = Nat.card K := by
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
      invFun := fun k ↦ ⟨φ k.1, k.1, k.2, rfl⟩
      left_inv := fun z ↦ by
        ext
        exact (Classical.choose_spec z.2).2
      right_inv := fun k ↦ by
        ext
        exact hφ (Classical.choose_spec (⟨k.1, k.2, rfl⟩ : ∃ x ∈ K, φ x = φ k.1)).2 }

private lemma three_nsmul_eq_add3 {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Finset G) :
    (3 : ℕ) • S = S + S + S := by
  rw [succ_nsmul, succ_nsmul, one_nsmul]

private lemma smul_mem_zmod7 {r : ℕ} (H : AddSubgroup (Fin r → ZMod 7)) (t : ZMod 7)
    {x : Fin r → ZMod 7} (hx : x ∈ H) :
    t • x ∈ H :=
  mem_addSubgroupEquivSubmoduleZMod7.mp
    ((addSubgroupEquivSubmoduleZMod7 H).smul_mem t (mem_addSubgroupEquivSubmoduleZMod7.mpr hx))

private lemma coset_index_unique {r : ℕ} {M : AddSubgroup (Fin r → ZMod 7)}
    {c x : Fin r → ZMod 7} (hc : c ∉ M) {s t : ZMod 7}
    (hs : x - s • c ∈ M) (ht : x - t • c ∈ M) :
    s = t := by
  by_contra hne
  apply hc
  have hdiff : (t - s) • c ∈ M := by
    convert M.sub_mem hs ht using 1
    rw [sub_smul]
    abel
  have hinv := smul_mem_zmod7 M (t - s)⁻¹ hdiff
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul] at hinv

private lemma exists_coset_index_top {r : ℕ} {M : AddSubgroup (Fin r → ZMod 7)}
    (hM : Nat.card M = 7 ^ (r - 1)) (hr : 1 ≤ r) {c : Fin r → ZMod 7} (hc : c ∉ M)
    (x : Fin r → ZMod 7) :
    ∃ t : ZMod 7, x - t • c ∈ M := by
  let W := addSubgroupEquivSubmoduleZMod7 M
  have hfinW : Module.finrank (ZMod 7) W = r - 1 :=
    (nonempty_addEquiv_fin_zmod_seven_of_card hM).1
  have hcW : c ∉ W := fun h ↦ hc (mem_addSubgroupEquivSubmoduleZMod7.mp h)
  have hc0 : c ≠ 0 := fun h0 ↦ hc (h0 ▸ M.zero_mem)
  have hdisj : W ⊓ (ZMod 7 ∙ c) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzW, hzc⟩ := hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hzc
    by_cases ht0 : t = 0
    · simp [ht0]
    · exfalso
      have : c ∈ W := by
        have h1 := W.smul_mem t⁻¹ hzW
        rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h1
      exact hcW this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (ZMod 7 ∙ c)
  rw [hdisj, finrank_bot, add_zero, hfinW, finrank_span_singleton hc0] at hsum
  have htop_rk : Module.finrank (ZMod 7) (⊤ : Submodule (ZMod 7) (Fin r → ZMod 7)) = r := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsup_top : W ⊔ (ZMod 7 ∙ c) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by omega)
  have hx_mem : x ∈ W ⊔ (ZMod 7 ∙ c) := by rw [hsup_top]; trivial
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx_mem
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hwM : w ∈ M := mem_addSubgroupEquivSubmoduleZMod7.mp hw
  refine ⟨t, ?_⟩
  simpa using hwM

end Helpers

/-! ### 2. Theorem 4.5 -/

section StructureTheorem

private theorem thm_zmod_seven_pow_structure_succ (m : ℕ)
    {A : Finset (Fin (m + 1) → ZMod 7)} (hA : #A = (7 ^ (m + 1) - 1) / 3)
    (h0 : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • A) :
    ∃ (H : Fin (m + 2) → AddSubgroup (Fin (m + 1) → ZMod 7))
      (a₀ a₀' : Fin (m + 1) → ZMod 7)
      (a : Fin m → (Fin (m + 1) → ZMod 7)),
      H 0 = ⊥ ∧ H (Fin.last (m + 1)) = ⊤ ∧
      (∀ k : Fin (m + 1), H k.castSucc < H k.succ) ∧
      (∀ k : Fin (m + 2), Nat.card (H k) = 7 ^ k.1) ∧
      a₀ ∈ H ⟨1, by omega⟩ ∧ a₀' ∈ H ⟨1, by omega⟩ ∧ a₀ ≠ a₀' ∧
      (∀ k : Fin m,
        a k ∈ H ⟨k.1 + 2, by omega⟩ ∧ a k ∉ H ⟨k.1 + 1, by omega⟩) ∧
      A = ({a₀, a₀'} : Finset (Fin (m + 1) → ZMod 7)) ∪
        Finset.univ.biUnion (fun k : Fin m ↦
          ({a k, 2 • a k} : Finset (Fin (m + 1) → ZMod 7)) +
            @Finset.filter _ (· ∈ H ⟨k.1 + 1, by omega⟩) (Classical.decPred _) Finset.univ) := by
  induction m with
  | zero =>
    have hcard2 : #A = 2 := by simpa using hA
    obtain ⟨a₀, a₀', hne, hA_eq⟩ := Finset.card_eq_two.mp hcard2
    let H : Fin 2 → AddSubgroup (Fin 1 → ZMod 7) :=
      Fin.cases ⊥ (fun _ ↦ ⊤)
    refine ⟨H, a₀, a₀', Fin.elim0, rfl, rfl, ?_, ?_, trivial, trivial, hne,
      fun k ↦ Fin.elim0 k, ?_⟩
    · intro k
      fin_cases k
      change (⊥ : AddSubgroup (Fin 1 → ZMod 7)) < ⊤
      rw [lt_top_iff_ne_top]
      intro hbot
      have h1 : (fun _ : Fin 1 ↦ (1 : ZMod 7)) ∈ (⊤ : AddSubgroup (Fin 1 → ZMod 7)) := trivial
      rw [← hbot, AddSubgroup.mem_bot] at h1
      have := congrFun h1 0
      revert this; decide
    · intro k
      fin_cases k
      · simp [H]
      · classical
        change Nat.card (⊤ : AddSubgroup (Fin 1 → ZMod 7)) = 7
        rw [Nat.card_eq_fintype_card, Fintype.card_congr (AddSubgroup.topEquiv.toEquiv),
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rfl
    · simp [hA_eq]
  | succ m ih =>
    obtain ⟨M, c, hM_card, hc_not, hA_decomp⟩ :=
      exists_hyperplane_decomp_zmod_seven_pow (by omega : 2 ≤ m + 2) hA h0
    obtain ⟨_, ⟨eM⟩⟩ := nonempty_addEquiv_fin_zmod_seven_of_card hM_card
    let φ : (Fin (m + 1) → ZMod 7) →+ (Fin (m + 2) → ZMod 7) :=
      M.subtype.comp eM.symm.toAddMonoidHom
    have hφ_inj : Function.Injective φ := injective_phi eM
    have hφ_range : φ.range = M := range_phi eM
    let B : Finset (Fin (m + 1) → ZMod 7) := A.preimage φ hφ_inj.injOn
    have hB_map : B.map ⟨φ, hφ_inj⟩ = @Finset.filter _ (· ∈ M) (Classical.decPred _) A := by
      ext x
      simp only [B, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ hy, ?_⟩, fun ⟨hxA, hxM⟩ ↦ ?_⟩
      · rw [← hφ_range]; exact ⟨y, hyx⟩
      · rw [← hφ_range] at hxM
        obtain ⟨y, rfl⟩ := hxM
        exact ⟨y, hxA, rfl⟩
    have hB_card : #B = (7 ^ (m + 1) - 1) / 3 := by
      have h1 := congrArg Finset.card hB_map
      rw [Finset.card_map, card_filter_mem_addSubgroup_eq hA h0 M, hM_card] at h1
      exact h1
    have hB_zero : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • B := by
      intro h0B
      rw [three_nsmul_eq_add3] at h0B
      obtain ⟨u, hu, z, hz, huz⟩ := Finset.mem_add.mp h0B
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
      apply h0
      rw [three_nsmul_eq_add3]
      have hsum0 : φ x + φ y + φ z = 0 := by
        rw [← map_add, ← map_add, huz, map_zero]
      rw [← hsum0]
      exact Finset.add_mem_add
        (Finset.add_mem_add (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy))
        (Finset.mem_preimage.mp hz)
    obtain ⟨H', b₀, b₀', b, hH'0, hH'last, hH'lt, hH'card, hb₀, hb₀', hbne, hb, hB_eq⟩ :=
      ih hB_card hB_zero
    have hmap_last : (H' (Fin.last (m + 1))).map φ = M := by
      rw [hH'last, AddSubgroup.map_top, hφ_range]
    let H : Fin (m + 3) → AddSubgroup (Fin (m + 2) → ZMod 7) :=
      Fin.snoc (fun j : Fin (m + 2) ↦ (H' j).map φ) ⊤
    let a : Fin (m + 1) → (Fin (m + 2) → ZMod 7) :=
      Fin.snoc (fun k : Fin m ↦ φ (b k)) c
    have hH_cast : ∀ j : Fin (m + 2), H j.castSucc = (H' j).map φ := fun j ↦
      Fin.snoc_castSucc _ _ j
    have hH_zero : H 0 = ⊥ := by
      have h0eq : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [h0eq, hH_cast, hH'0, AddSubgroup.map_bot]
    have hH_last : H (Fin.last (m + 2)) = ⊤ := Fin.snoc_last _ _
    have hH_M : H ⟨m + 1, by omega⟩ = M := by
      have heq : (⟨m + 1, by omega⟩ : Fin (m + 3)) = (Fin.last (m + 1)).castSucc := rfl
      rw [heq, hH_cast, hmap_last]
    have hH_one : H ⟨1, by omega⟩ = (H' ⟨1, by omega⟩).map φ := by
      have h1eq : (⟨1, by omega⟩ : Fin (m + 3)) = (⟨1, by omega⟩ : Fin (m + 2)).castSucc := rfl
      rw [h1eq, hH_cast]
    refine ⟨H, φ b₀, φ b₀', a, hH_zero, hH_last, ?_, ?_, ?_, ?_,
      fun h ↦ hbne (hφ_inj h), ?_, ?_⟩
    · intro k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · have h1 : H i.castSucc.castSucc = (H' i.castSucc).map φ := hH_cast i.castSucc
        have h2 : H i.castSucc.succ = (H' i.succ).map φ := by
          have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
          rw [hs, hH_cast]
        rw [h1, h2]
        exact map_strictMono_of_injective hφ_inj (hH'lt i)
      · have hcs : (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) := rfl
        have hsc : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.ext rfl
        rw [hcs, hsc, hH_M, hH_last, lt_top_iff_ne_top]
        intro hMtop
        exact hc_not (hMtop ▸ trivial)
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [hH_cast, natCard_map_of_injective hφ_inj, hH'card i]
        rfl
      · classical
        rw [hH_last]
        change Nat.card (⊤ : AddSubgroup (Fin (m + 2) → ZMod 7)) = 7 ^ (m + 2)
        rw [Nat.card_eq_fintype_card, Fintype.card_congr AddSubgroup.topEquiv.toEquiv,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · rw [hH_one]; exact ⟨b₀, hb₀, rfl⟩
    · rw [hH_one]; exact ⟨b₀', hb₀', rfl⟩
    · intro k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · have ha_eq : a i.castSucc = φ (b i) := Fin.snoc_castSucc _ _ i
        have hH2 : H ⟨i.castSucc.1 + 2, by omega⟩ = (H' ⟨i.1 + 2, by omega⟩).map φ := by
          have heq : (⟨i.castSucc.1 + 2, by omega⟩ : Fin (m + 3)) =
              (⟨i.1 + 2, by omega⟩ : Fin (m + 2)).castSucc := rfl
          rw [heq, hH_cast]
        have hH1 : H ⟨i.castSucc.1 + 1, by omega⟩ = (H' ⟨i.1 + 1, by omega⟩).map φ := by
          have heq : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (m + 3)) =
              (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc := rfl
          rw [heq, hH_cast]
        rw [ha_eq, hH2, hH1]
        obtain ⟨hmem2, hnot1⟩ := hb i
        refine ⟨⟨_, hmem2, rfl⟩, ?_⟩
        rintro ⟨y, hy, hy_eq⟩
        exact hnot1 (hφ_inj hy_eq ▸ hy)
      · have ha_eq : a (Fin.last m) = c := Fin.snoc_last _ _
        have h2eq : (⟨(Fin.last m).1 + 2, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) :=
          Fin.ext rfl
        have h1eq : (⟨(Fin.last m).1 + 1, by omega⟩ : Fin (m + 3)) = ⟨m + 1, by omega⟩ :=
          Fin.ext rfl
        rw [ha_eq, h2eq, h1eq, hH_last, hH_M]
        exact ⟨trivial, hc_not⟩
    · have hmap_sub : ∀ (t : Fin (m + 2)),
          (@Finset.filter _ (· ∈ H' t) (Classical.decPred _) Finset.univ).map ⟨φ, hφ_inj⟩ =
            @Finset.filter _ (· ∈ H t.castSucc) (Classical.decPred _) Finset.univ := by
        intro t
        ext x
        rw [Finset.mem_map, @Finset.mem_filter _ _ (Classical.decPred _)]
        simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, hH_cast,
          AddSubgroup.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hy
          exact ⟨y, hy.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨y, ?_, rfl⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨Finset.mem_univ y, hy⟩
      have hterm_succ : ∀ i : Fin m,
          (({a i.castSucc, 2 • a i.castSucc} : Finset _) +
              @Finset.filter _ (· ∈ H ⟨i.1 + 1, by omega⟩) (Classical.decPred _) Finset.univ) =
            ((({b i, 2 • b i} : Finset _) +
              @Finset.filter _ (· ∈ H' ⟨i.1 + 1, by omega⟩)
                (Classical.decPred _) Finset.univ)).map ⟨φ, hφ_inj⟩ := by
        intro i
        have hai : a i.castSucc = φ (b i) := Fin.snoc_castSucc _ _ i
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) =
            (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc := rfl
        rw [hidx, ← hmap_sub ⟨i.1 + 1, by omega⟩, hai]
        ext x
        simp only [Finset.mem_add, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨u, rfl | rfl, v, ⟨w, hw, rfl⟩, rfl⟩
          · exact ⟨b i + w, ⟨b i, Or.inl rfl, w, hw, rfl⟩, map_add φ (b i) w⟩
          · refine ⟨2 • b i + w, ⟨2 • b i, Or.inr rfl, w, hw, rfl⟩, ?_⟩
            rw [map_add, map_nsmul]
        · rintro ⟨z, ⟨u, rfl | rfl, w, hw, rfl⟩, rfl⟩
          · exact ⟨φ (b i), Or.inl rfl, φ w, ⟨w, hw, rfl⟩, (map_add φ (b i) w).symm⟩
          · refine ⟨2 • φ (b i), Or.inr rfl, φ w, ⟨w, hw, rfl⟩, ?_⟩
            rw [map_add, map_nsmul]
      have hterm_last :
          (({a (Fin.last m), 2 • a (Fin.last m)} : Finset _) +
              @Finset.filter _ (· ∈ H ⟨(Fin.last m).1 + 1, by omega⟩)
                (Classical.decPred _) Finset.univ) =
            ({c, 2 • c} : Finset _) +
              @Finset.filter _ (· ∈ M) (Classical.decPred _) Finset.univ := by
        have halast : a (Fin.last m) = c := Fin.snoc_last _ _
        have hidx : (⟨(Fin.last m).1 + 1, by omega⟩ : Fin (m + 3)) = ⟨m + 1, by omega⟩ :=
          Fin.ext rfl
        rw [halast, hidx, hH_M]
      have hbiUnion_split :
          Finset.univ.biUnion (fun k : Fin (m + 1) ↦
            ({a k, 2 • a k} : Finset (Fin (m + 2) → ZMod 7)) +
              @Finset.filter _ (· ∈ H ⟨k.1 + 1, by omega⟩) (Classical.decPred _) Finset.univ) =
          (Finset.univ.biUnion (fun i : Fin m ↦
            ({a i.castSucc, 2 • a i.castSucc} : Finset _) +
              @Finset.filter _ (· ∈ H ⟨i.1 + 1, by omega⟩) (Classical.decPred _) Finset.univ)) ∪
          (({a (Fin.last m), 2 • a (Fin.last m)} : Finset _) +
            @Finset.filter _ (· ∈ H ⟨(Fin.last m).1 + 1, by omega⟩)
              (Classical.decPred _) Finset.univ) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨k, hk⟩
          rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
          · exact Or.inl ⟨i, hk⟩
          · exact Or.inr hk
        · rintro (⟨i, hi⟩ | hlast)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last m, hlast⟩
      have hB_mapped : B.map ⟨φ, hφ_inj⟩ =
          ({φ b₀, φ b₀'} : Finset (Fin (m + 2) → ZMod 7)) ∪
            Finset.univ.biUnion (fun i : Fin m ↦
              ({a i.castSucc, 2 • a i.castSucc} : Finset _) +
                @Finset.filter _ (· ∈ H ⟨i.1 + 1, by omega⟩)
                  (Classical.decPred _) Finset.univ) := by
        rw [hB_eq, Finset.map_union]
        congr 1
        · ext x
          simp
        · ext x
          simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨y, ⟨i, hi⟩, rfl⟩
            refine ⟨i, ?_⟩
            rw [hterm_succ i]
            exact Finset.mem_map.mpr ⟨y, hi, rfl⟩
          · rintro ⟨i, hx⟩
            rw [hterm_succ i] at hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
            exact ⟨y, ⟨i, hy⟩, rfl⟩
      rw [hA_decomp, ← hB_map, hB_mapped, hbiUnion_split, hterm_last, Finset.union_assoc]

/-- **Theorem 4.5**: Let `1 ≤ r` and let `A` be a subset of `Fin r → ZMod 7`
of size `(7 ^ r - 1) / 3` with `0 ∉ 3 • A`. Then there exist an ascending subgroup chain
`⊥ = H 0 < H 1 < ⋯ < H r = ⊤` (with `Nat.card (H k) = 7 ^ k`), distinct elements `a₀, a₀' ∈ H 1`,
and elements `a k ∈ H (k + 2) \ H (k + 1)` (`k : Fin (r - 1)`) such that
`A = {a₀, a₀'} ∪ ⋃ k, ({a k, 2 • a k} + H (k + 1))`. -/
theorem thm_zmod_seven_pow_structure {r : ℕ} (hr : 1 ≤ r)
    {A : Finset (Fin r → ZMod 7)} (hA : #A = (7 ^ r - 1) / 3)
    (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) :
    ∃ (H : Fin (r + 1) → AddSubgroup (Fin r → ZMod 7))
      (a₀ a₀' : Fin r → ZMod 7)
      (a : Fin (r - 1) → (Fin r → ZMod 7)),
      H 0 = ⊥ ∧ H (Fin.last r) = ⊤ ∧
      (∀ k : Fin r, H k.castSucc < H k.succ) ∧
      (∀ k : Fin (r + 1), Nat.card (H k) = 7 ^ k.1) ∧
      a₀ ∈ H ⟨1, by omega⟩ ∧ a₀' ∈ H ⟨1, by omega⟩ ∧ a₀ ≠ a₀' ∧
      (∀ k : Fin (r - 1),
        a k ∈ H ⟨k.1 + 2, by omega⟩ ∧ a k ∉ H ⟨k.1 + 1, by omega⟩) ∧
      A = ({a₀, a₀'} : Finset (Fin r → ZMod 7)) ∪
        Finset.univ.biUnion (fun k : Fin (r - 1) ↦
          ({a k, 2 • a k} : Finset (Fin r → ZMod 7)) +
            @Finset.filter _ (· ∈ H ⟨k.1 + 1, by omega⟩) (Classical.decPred _) Finset.univ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact thm_zmod_seven_pow_structure_succ m hA h0

end StructureTheorem

/-! ### 3. Exact Sumset Size and Corollary 4.6 -/

section CorollaryElemAbelianSeven

/-- For `1 ≤ r` and any `A : Finset (Fin r → ZMod 7)` with `#A = (7 ^ r - 1) / 3` and `0 ∉ 3 • A`,
the `3`-fold sumset `3 • A` has cardinality `7 ^ r - 3`. -/
theorem card_three_nsmul_zmod_seven_pow_eq_sub_three {r : ℕ} (hr : 1 ≤ r)
    {A : Finset (Fin r → ZMod 7)} (hA : #A = (7 ^ r - 1) / 3)
    (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) :
    #(3 • A) = 7 ^ r - 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction m with
  | zero =>
    have hcard2 : #A = 2 := by simpa using hA
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hdiff_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hsmul_ne : ∀ (t : ZMod 7), t ≠ 0 → t • (v - u) ≠ 0 := by
      intro t ht hzero
      apply hdiff_ne
      have := congrArg (t⁻¹ • ·) hzero
      simpa [smul_smul, inv_mul_cancel₀ ht] using this
    let f : Fin 4 → (Fin 1 → ZMod 7) := fun j ↦ (3 : ZMod 7) • u + (j.1 : ZMod 7) • (v - u)
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hsub : ((j.1 - i.1 : ℕ) : ZMod 7) • (v - u) = 0 := by
        have h1 : (j.1 : ZMod 7) • (v - u) = (i.1 : ZMod 7) • (v - u) :=
          add_left_cancel hij.symm
        have h2 : ((j.1 : ZMod 7) - (i.1 : ZMod 7)) • (v - u) = 0 := by
          rw [sub_smul, h1, sub_self]
        rwa [← Nat.cast_sub hlt.le] at h2
      have hcast_ne : ((j.1 - i.1 : ℕ) : ZMod 7) ≠ 0 := by
        have hd1 : 1 ≤ j.1 - i.1 := by omega
        have hd3 : j.1 - i.1 ≤ 3 := by omega
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff (j.1 - i.1) 7).mp hz
        omega
      exact hsmul_ne _ hcast_ne hsub
    have h3eq : (3 : ℕ) • ({u, v} : Finset (Fin 1 → ZMod 7)) =
        (Finset.univ : Finset (Fin 4)).map ⟨f, hf_inj⟩ := by
      ext x
      rw [three_nsmul_eq_add3, Finset.mem_add, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, hw, z, hz, rfl⟩
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Finset.mem_add.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂ hz
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hz with rfl | rfl
        · refine ⟨0, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨1, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨1, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨2, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨1, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨2, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨2, ?_⟩; dsimp [f]; ext i; simp; ring
        · refine ⟨3, ?_⟩; dsimp [f]; ext i; simp; ring
      · rintro ⟨j, rfl⟩
        fin_cases j
        · refine ⟨u + u, Finset.add_mem_add (by simp) (by simp), u, by simp, ?_⟩
          dsimp [f]; ext i; simp; ring
        · refine ⟨u + u, Finset.add_mem_add (by simp) (by simp), v, by simp, ?_⟩
          dsimp [f]; ext i; simp; ring
        · refine ⟨u + v, Finset.add_mem_add (by simp) (by simp), v, by simp, ?_⟩
          dsimp [f]; ext i; simp; ring
        · refine ⟨v + v, Finset.add_mem_add (by simp) (by simp), v, by simp, ?_⟩
          dsimp [f]; ext i; simp; ring
    rw [h3eq, Finset.card_map, Finset.card_fin]
    rfl
  | succ m ih =>
    obtain ⟨M, c, hM_card, hc_not, hA_decomp⟩ :=
      exists_hyperplane_decomp_zmod_seven_pow (by omega : 2 ≤ m + 2) hA h0
    obtain ⟨_, ⟨eM⟩⟩ := nonempty_addEquiv_fin_zmod_seven_of_card hM_card
    let φ : (Fin (m + 1) → ZMod 7) →+ (Fin (m + 2) → ZMod 7) :=
      M.subtype.comp eM.symm.toAddMonoidHom
    have hφ_inj : Function.Injective φ := injective_phi eM
    have hφ_range : φ.range = M := range_phi eM
    let A₀ : Finset (Fin (m + 2) → ZMod 7) :=
      @Finset.filter _ (· ∈ M) (Classical.decPred _) A
    let L : Finset (Fin (m + 2) → ZMod 7) := subFinset M
    have hA_eq : A = A₀ ∪ (({c, 2 • c} : Finset _) + L) := hA_decomp
    let B : Finset (Fin (m + 1) → ZMod 7) := A.preimage φ hφ_inj.injOn
    have hB_map : B.map ⟨φ, hφ_inj⟩ = A₀ := by
      ext x
      simp only [B, A₀, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ hy, ?_⟩, fun ⟨hxA, hxM⟩ ↦ ?_⟩
      · rw [← hφ_range]; exact ⟨y, hyx⟩
      · rw [← hφ_range] at hxM; obtain ⟨y, rfl⟩ := hxM; exact ⟨y, hxA, rfl⟩
    have hB_card : #B = (7 ^ (m + 1) - 1) / 3 := by
      have h1 := congrArg Finset.card hB_map
      rw [Finset.card_map, card_filter_mem_addSubgroup_eq hA h0 M, hM_card] at h1
      exact h1
    have hB_zero : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • B := by
      intro h0B
      rw [three_nsmul_eq_add3] at h0B
      obtain ⟨u, hu, z, hz, huz⟩ := Finset.mem_add.mp h0B
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
      apply h0
      rw [three_nsmul_eq_add3]
      have hsum0 : φ x + φ y + φ z = 0 := by rw [← map_add, ← map_add, huz, map_zero]
      rw [← hsum0]
      exact Finset.add_mem_add
        (Finset.add_mem_add (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy))
        (Finset.mem_preimage.mp hz)
    have h3A₀_card : #(3 • A₀) = 7 ^ (m + 1) - 3 := by
      have hmap3 : (3 • B).map ⟨φ, hφ_inj⟩ = 3 • A₀ := by
        rw [← hB_map, three_nsmul_eq_add3, three_nsmul_eq_add3]
        ext x
        simp only [Finset.mem_map, Finset.mem_add, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, ⟨u, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩, rfl⟩
          exact ⟨φ a₁ + φ a₂, ⟨φ a₁, ⟨a₁, ha₁, rfl⟩, φ a₂, ⟨a₂, ha₂, rfl⟩, rfl⟩,
            φ a₃, ⟨a₃, ha₃, rfl⟩, by simp [map_add]⟩
        · rintro ⟨u, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
          exact ⟨a₁ + a₂ + a₃, ⟨a₁ + a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩,
            by simp [map_add]⟩
      rw [← hmap3, Finset.card_map]
      exact ih hB_card hB_zero
    have hA₀_ne : A₀.Nonempty := by
      rw [← Finset.card_pos, ← hB_map, Finset.card_map, hB_card]
      have : 7 ≤ 7 ^ (m + 1) := le_self_pow₀ (by omega) (by omega)
      omega
    obtain ⟨x₀, hx₀⟩ := hA₀_ne
    have hx₀_M : x₀ ∈ M := by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx₀
      exact hx₀.2
    have hx₀_A : x₀ ∈ A := by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx₀
      exact hx₀.1
    have hc_mem : ∀ w ∈ M, c + w ∈ A := fun w hw ↦ by
      rw [hA_eq, Finset.mem_union]
      exact Or.inr (Finset.mem_add.mpr ⟨c, by simp, w, mem_subFinset_iff.mpr hw, rfl⟩)
    have h2c_mem : ∀ w ∈ M, (2 : ZMod 7) • c + w ∈ A := fun w hw ↦ by
      rw [hA_eq, Finset.mem_union]
      refine Or.inr (Finset.mem_add.mpr ⟨2 • c, by simp, w, mem_subFinset_iff.mpr hw, ?_⟩)
      rw [show (2 : ZMod 7) = 1 + 1 from rfl, add_smul, one_smul, two_nsmul]
    have hmem_idx : ∀ z ∈ A, ∃ s : ℕ, s ≤ 2 ∧ z - (s : ZMod 7) • c ∈ M := by
      intro z hz
      rw [hA_eq, Finset.mem_union] at hz
      rcases hz with hz0 | hz12
      · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hz0
        exact ⟨0, by omega, by simpa using hz0.2⟩
      · obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hz12
        have hwM : w ∈ M := mem_subFinset_iff.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨1, by omega, by simpa using hwM⟩
        · refine ⟨2, by omega, ?_⟩
          have h2 : (2 : ℕ) • c = ((2 : ℕ) : ZMod 7) • c := by
            rw [Nat.cast_ofNat, show (2 : ZMod 7) = 1 + 1 from rfl, add_smul, one_smul, two_nsmul]
          rw [h2]
          simpa using hwM
    let coset3A : ZMod 7 → Finset (Fin (m + 2) → ZMod 7) := fun t ↦
      @Finset.filter _ (fun z ↦ z - t • c ∈ M) (Classical.decPred _) (3 • A)
    have hpart3A : 3 • A = Finset.univ.biUnion coset3A := by
      ext z
      simp only [coset3A, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hz
        obtain ⟨t, ht⟩ := exists_coset_index_top hM_card (by omega) hc_not z
        exact ⟨t, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hz, ht⟩⟩
      · rintro ⟨t, hzt⟩
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hzt).1
    have hdisj :
        ((Finset.univ : Finset (ZMod 7)) : Set (ZMod 7)).PairwiseDisjoint coset3A := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hz₁ hz₂
      exact coset_index_unique hc_not hz₁.2 hz₂.2
    have hcoset0 : coset3A 0 = 3 • A₀ := by
      ext z
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      simp only [zero_smul, sub_zero]
      constructor
      · rintro ⟨hz3, hzM⟩
        rw [three_nsmul_eq_add3] at hz3 ⊢
        obtain ⟨u, hu, z₃, hz₃, rfl⟩ := Finset.mem_add.mp hz3
        obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hu
        obtain ⟨s₁, hs₁, hm₁⟩ := hmem_idx z₁ hz₁
        obtain ⟨s₂, hs₂, hm₂⟩ := hmem_idx z₂ hz₂
        obtain ⟨s₃, hs₃, hm₃⟩ := hmem_idx z₃ hz₃
        have hsum_mem : (z₁ + z₂ + z₃) - ((s₁ + s₂ + s₃ : ℕ) : ZMod 7) • c ∈ M := by
          convert M.add_mem (M.add_mem hm₁ hm₂) hm₃ using 1
          push_cast
          rw [add_smul, add_smul]
          abel
        have h0_mem : (z₁ + z₂ + z₃) - (0 : ZMod 7) • c ∈ M := by simpa using hzM
        have hcast0 : ((s₁ + s₂ + s₃ : ℕ) : ZMod 7) = 0 :=
          coset_index_unique hc_not hsum_mem h0_mem
        have hs_zero : s₁ + s₂ + s₃ = 0 := by
          by_contra hne0
          have hdvd := (ZMod.natCast_eq_zero_iff (s₁ + s₂ + s₃) 7).mp hcast0
          omega
        have hs1 : s₁ = 0 := by omega
        have hs2 : s₂ = 0 := by omega
        have hs3 : s₃ = 0 := by omega
        subst hs1 hs2 hs3
        simp only [Nat.cast_zero, zero_smul, sub_zero] at hm₁ hm₂ hm₃
        have hz₁0 : z₁ ∈ A₀ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hz₁, hm₁⟩
        have hz₂0 : z₂ ∈ A₀ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hz₂, hm₂⟩
        have hz₃0 : z₃ ∈ A₀ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hz₃, hm₃⟩
        exact Finset.add_mem_add (Finset.add_mem_add hz₁0 hz₂0) hz₃0
      · intro hz0
        have hsub0 : A₀ ⊆ A := fun w hw ↦
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).1
        rw [three_nsmul_eq_add3] at hz0 ⊢
        obtain ⟨u, hu, z₃, hz₃, rfl⟩ := Finset.mem_add.mp hz0
        obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hu
        have hm₁ : z₁ ∈ M := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz₁).2
        have hm₂ : z₂ ∈ M := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz₂).2
        have hm₃ : z₃ ∈ M := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz₃).2
        exact ⟨Finset.add_mem_add
          (Finset.add_mem_add (hsub0 hz₁) (hsub0 hz₂)) (hsub0 hz₃),
          M.add_mem (M.add_mem hm₁ hm₂) hm₃⟩
    have hcoset_ne0 : ∀ t : ZMod 7, t ≠ 0 → #(coset3A t) = 7 ^ (m + 1) := by
      intro t ht
      have heq : coset3A t = L.map ⟨fun w ↦ t • c + w, add_right_injective (t • c)⟩ := by
        ext z
        dsimp only [L]
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_map]
        simp only [Function.Embedding.coeFn_mk, mem_subFinset_iff]
        constructor
        · rintro ⟨_, hzM⟩
          exact ⟨z - t • c, hzM, add_sub_cancel _ _⟩
        · rintro ⟨w, hwM, rfl⟩
          refine ⟨?_, by simpa using hwM⟩
          rw [three_nsmul_eq_add3]
          have mem3 : ∀ a₁ a₂ a₃ : Fin (m + 2) → ZMod 7,
              a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₁ + a₂ + a₃ = t • c + w →
              t • c + w ∈ A + A + A := fun a₁ a₂ a₃ h₁ h₂ h₃ he ↦
            he ▸ Finset.add_mem_add (Finset.add_mem_add h₁ h₂) h₃
          fin_cases t
          · exact absurd rfl ht
          · refine mem3 x₀ x₀ (c + (w - x₀ - x₀)) hx₀_A hx₀_A
              (hc_mem _ (M.sub_mem (M.sub_mem hwM hx₀_M) hx₀_M)) ?_
            ext i; change x₀ i + x₀ i + (c i + (w i - x₀ i - x₀ i)) = 1 * c i + w i; ring
          · refine mem3 x₀ x₀ ((2 : ZMod 7) • c + (w - x₀ - x₀)) hx₀_A hx₀_A
              (h2c_mem _ (M.sub_mem (M.sub_mem hwM hx₀_M) hx₀_M)) ?_
            ext i; change x₀ i + x₀ i + (2 * c i + (w i - x₀ i - x₀ i)) = 2 * c i + w i; ring
          · refine mem3 x₀ (c + 0) ((2 : ZMod 7) • c + (w - x₀)) hx₀_A
              (hc_mem 0 M.zero_mem) (h2c_mem _ (M.sub_mem hwM hx₀_M)) ?_
            ext i; change x₀ i + (c i + 0) + (2 * c i + (w i - x₀ i)) = 3 * c i + w i; ring
          · refine mem3 x₀ ((2 : ZMod 7) • c + 0) ((2 : ZMod 7) • c + (w - x₀)) hx₀_A
              (h2c_mem 0 M.zero_mem) (h2c_mem _ (M.sub_mem hwM hx₀_M)) ?_
            ext i; change x₀ i + (2 * c i + 0) + (2 * c i + (w i - x₀ i)) = 4 * c i + w i; ring
          · refine mem3 (c + 0) ((2 : ZMod 7) • c + 0) ((2 : ZMod 7) • c + w)
              (hc_mem 0 M.zero_mem) (h2c_mem 0 M.zero_mem) (h2c_mem w hwM) ?_
            ext i; change (c i + 0) + (2 * c i + 0) + (2 * c i + w i) = 5 * c i + w i; ring
          · refine mem3 ((2 : ZMod 7) • c + 0) ((2 : ZMod 7) • c + 0) ((2 : ZMod 7) • c + w)
              (h2c_mem 0 M.zero_mem) (h2c_mem 0 M.zero_mem) (h2c_mem w hwM) ?_
            ext i; change (2 * c i + 0) + (2 * c i + 0) + (2 * c i + w i) = 6 * c i + w i; ring
      rw [heq, Finset.card_map, card_subFinset]
      simpa using hM_card
    rw [hpart3A, Finset.card_biUnion (fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj ht₁ ht₂ hne),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 7)),
      hcoset0, h3A₀_card]
    have hsum_rest : ∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0, #(coset3A t) =
        6 * 7 ^ (m + 1) := by
      have hcongr : ∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0, #(coset3A t) =
          ∑ _ ∈ (Finset.univ : Finset (ZMod 7)).erase 0, 7 ^ (m + 1) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        exact hcoset_ne0 t (Finset.ne_of_mem_erase ht)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 7)),
        Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [hsum_rest]
    have : 7 ≤ 7 ^ (m + 1) := le_self_pow₀ (by omega) (by omega)
    have : 7 ^ (m + 1 + 1) = 7 * 7 ^ (m + 1) := by ring
    omega

/-- **Corollary 4.6**: If `G` is a finite additive elementary abelian
`7`-group of order `n ≥ 2`, then `maxHIncompleteSumsetSizes G 3 = {n - 3}`. -/
theorem cor_elem_abelian_seven {G : Type*} [AddCommGroup G] [Fintype G]
    (hn2 : 2 ≤ Fintype.card G) (hG : IsElemAbelianPGroup 7 G) :
    maxHIncompleteSumsetSizes G 3 = {Fintype.card G - 3} := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_, r, hr, ⟨e⟩⟩ := (isElemAbelianPGroup_nontrivial_iff G).mp hG
  have hcard_eq : Fintype.card G = 7 ^ r := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [maxHIncompleteSumsetSizes_congr e 3, hcard_eq]
  have hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (Fin r → ZMod 7) → p % 3 ≠ 2 := by
    intro p hp hpd
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpd
    have hp7 : p = 7 :=
      ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.dvd_of_dvd_pow hpd)).resolve_left
        hp.ne_one)
    omega
  have hcrit : hCriticalNumber (Fin r → ZMod 7) 3 - 1 = (7 ^ r - 1) / 3 := by
    rw [hCriticalNumber_three_of_no_prime_two_mod_three hno2, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    have hmod : 7 ^ r % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have hsub : maxHIncompleteSumsetSizes (Fin r → ZMod 7) 3 ⊆ {7 ^ r - 3} := by
    intro m hm
    rw [mem_maxHIncompleteSumsetSizes_iff] at hm
    obtain ⟨B, hinc, hB_card, rfl⟩ := hm
    rw [hcrit] at hB_card
    obtain ⟨_, hne_univ⟩ := isHIncomplete_iff.mp hinc
    have hex_miss : ∃ x : Fin r → ZMod 7, x ∉ 3 • B := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := hex_miss
    let A : Finset (Fin r → ZMod 7) := (-(5 • x)) +ᵥ B
    have hA_card : #A = (7 ^ r - 1) / 3 := by
      rw [Finset.card_vadd_finset, hB_card]
    have h3_five : (3 : ℕ) • (-(5 • x)) = -x := by
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, Pi.natCast_apply, smul_neg,
        nsmul_eq_mul, ← mul_assoc]
      have h15 : ((3 : ℕ) : ZMod 7) * ((5 : ℕ) : ZMod 7) = 1 := by decide
      rw [h15, one_mul]
    have h0A : (0 : Fin r → ZMod 7) ∉ 3 • A := by
      rw [nsmul_vadd_finset, h3_five]
      intro hmem
      obtain ⟨y, hy, hy0⟩ := Finset.mem_vadd_finset.mp hmem
      have hyx : y = x := by
        change -x + y = 0 at hy0
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hy0)
      exact hx (hyx ▸ hy)
    rw [Finset.mem_singleton, ← card_nsmul_vadd_finset 3 (-(5 • x)) B]
    exact card_three_nsmul_zmod_seven_pow_eq_sub_three hr hA_card h0A
  have hne : (maxHIncompleteSumsetSizes (Fin r → ZMod 7) 3).Nonempty := by
    refine maxHIncompleteSumsetSizes_nonempty ?_ (by omega : 1 ≤ 3)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have : 7 ≤ 7 ^ r := le_self_pow₀ (by omega) (by omega)
    omega
  obtain ⟨y, hy⟩ := hne
  have hy_eq : y = 7 ^ r - 3 := Finset.mem_singleton.mp (hsub hy)
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hy_eq ▸ hy))

end CorollaryElemAbelianSeven

end Papers.arxiv_2211_13678
