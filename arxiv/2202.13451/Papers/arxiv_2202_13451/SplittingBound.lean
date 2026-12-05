module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Jardón Santos, "A note on infinite
   partitions of free products of Boolean algebras", arXiv:2202.13451,
   https://arxiv.org/abs/2202.13451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.ProductInvariants
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants

/-!
# Jardón's Splitting Lower Bound for Free-Product Partition Numbers

This module formalizes Mario Jardón Santos's splitting-number lower bound for the partition
number of a binary free product of homogeneous Boolean algebras (`\label{cota_s}` in
`main.tex`), together with the rectangle-partition reduction,
the Case 2 dichotomy claim, the comparison with the pseudointersection lower bound, and an
intended-domain witness on $\mathcal{P}(\omega)/\mathrm{fin}$.

## Main declarations

- `BooleanAlgebra.FreeProduct.exists_fin_disjoint_left_or_right_rect_eq`,
  `BooleanAlgebra.FreeProduct.exists_indexed_rect_partition_of_isPartition`,
  `BooleanAlgebra.FreeProduct.isPartition_range_rect_of_indexed`: finite disjoint-factor box
  normal forms and reduction of an infinite partition of `FreeProduct A B` to an equicardinal
  indexed family of nonzero rectangles.
- `BooleanAlgebra.splitting_lower_bound_claim`: the three-way combinatorial claim inside Case 2
  of Jardón's splitting lower bound.
- `BooleanAlgebra.jardon_splitting_partitionNumber_freeProduct_lower_bound`: for homogeneous
  Boolean algebras `A` and `B` with `ℵ₁ ≤ partitionNumber A` and `ℵ₁ ≤ partitionNumber B`,
  `min (min (partitionNumber A) (partitionNumber B))
  (max (splittingNumber A) (splittingNumber B)) ≤ partitionNumber (FreeProduct A B)`.
- `BooleanAlgebra.pseudointersectionNumber_le_splittingNumber_of_isHomogeneous`,
  `BooleanAlgebra.jardon_pseudointersection_lower_bound_le_splitting_lower_bound`: comparison
  showing Jardón's splitting lower bound dominates the general pseudointersection lower bound for
  homogeneous Boolean algebras.
- `BooleanAlgebra.pomegaFin_freeProduct_splitting_bound_witness`: concrete non-vacuity witness on
  `B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` verifying `IsHomogeneous B`,
  `ℵ₁ ≤ partitionNumber B`, and
  `min Cardinal.almostDisjointnessNumber Cardinal.splittingNumber ≤
    partitionNumber (FreeProduct B B)`.

## Source correspondence

- `main.tex` (Section 2, lines 85–131):
  - Lines 85–87 (rectangle normal forms and indexed partition reduction):
    `BooleanAlgebra.FreeProduct.exists_fin_disjoint_left_or_right_rect_eq`,
    `BooleanAlgebra.FreeProduct.exists_indexed_rect_partition_of_isPartition`,
    `BooleanAlgebra.FreeProduct.isPartition_range_rect_of_indexed`.
  - Lines 105–122 (Case 2 Claim):
    `BooleanAlgebra.splitting_lower_bound_claim` (generalized by omitting the unused partition
    covering hypothesis and disjoint-coordinate complement hypothesis, which are only needed
    outside the claim).
  - `\label{cota_s}` (lines 94–128):
    `BooleanAlgebra.jardon_splitting_partitionNumber_freeProduct_lower_bound`.
  - Line 130 (comparison with `\label{cota1}`):
    `BooleanAlgebra.pseudointersectionNumber_le_splittingNumber_of_isHomogeneous`,
    `BooleanAlgebra.jardon_pseudointersection_lower_bound_le_splitting_lower_bound`.

## Formalization notes

Note that `BooleanAlgebra.IsHomogeneous` (defined in
`PaperLib/Order/BooleanAlgebra/Homogeneous.lean`) includes the essential `a ≠ ⊥` guard omitted
in the informal definition in `main.tex` Section 1.
-/

@[expose] public section

universe u

open scoped Cardinal

namespace Papers.arxiv_2202_13451

namespace BooleanAlgebra

open _root_.BooleanAlgebra

private lemma mk_sigma_fin_le {α : Type u} (k : α → ℕ) (hinf : ℵ₀ ≤ #α) :
    #(Σ x : α, Fin (k x)) ≤ #α := by
  have hinj : Function.Injective (fun p : (Σ x : α, Fin (k x)) ↦ (p.1, (p.2 : ℕ))) := by
    rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
    obtain ⟨rfl, hi⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk x₁) (Fin.ext hi)
  calc
    #(Σ x : α, Fin (k x)) ≤ #(α × ℕ) := Cardinal.mk_le_of_injective hinj
    _ = #α * ℵ₀ := by simp [Cardinal.mk_prod]
    _ = #α := Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero

/-! ### Rectangle normal form and indexed partition reduction -/

section RectangleReduction

/-- Every element of `FreeProduct A B` admits both a left-disjoint finite rectangle decomposition
and a right-disjoint finite rectangle decomposition. -/
theorem FreeProduct.exists_fin_disjoint_left_or_right_rect_eq {A B : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] (c : FreeProduct A B) :
    (∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (a i) (a j)) ∧
      c = Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i)) ∧
    (∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (b i) (b j)) ∧
      c = Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i)) :=
  ⟨FreeProduct.exists_fin_disjoint_left_rect_eq c,
    FreeProduct.exists_fin_disjoint_right_rect_eq c⟩

/-- An indexed family of nonzero pairwise disjoint rectangles covering every nonzero element of
`FreeProduct A B` forms a partition of `FreeProduct A B`. -/
theorem FreeProduct.isPartition_range_rect_of_indexed {A B I : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] {a : I → A} {b : I → B}
    (hne : ∀ α : I, a α ≠ ⊥ ∧ b α ≠ ⊥)
    (hdisj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (a α) (b α)) (FreeProduct.rect (a β) (b β)))
    (hcover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (a α) (b α))) :
    IsPartition (Set.range fun α : I ↦ FreeProduct.rect (a α) (b α)) := by
  rw [isPartition_iff, isDisjointFamily_iff]
  refine ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · rintro ⟨α, hbot⟩
    exact FreeProduct.rect_ne_bot_iff.mpr (hne α) hbot
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne_r
    exact hdisj fun heq ↦ hne_r (congrArg (fun i ↦ FreeProduct.rect (a i) (b i)) heq)
  · obtain ⟨α, hα⟩ := hcover x hx
    exact ⟨FreeProduct.rect (a α) (b α), ⟨α, rfl⟩, fun hd ↦ hα hd.symm⟩

/-- Every infinite partition `P` of `FreeProduct A B` induces an equicardinal infinite index type
`I` and nonzero rectangles `FreeProduct.rect (a α) (b α)` (`α : I`) that are pairwise disjoint
and cover every nonzero element of `FreeProduct A B`. -/
theorem FreeProduct.exists_indexed_rect_partition_of_isPartition {A B : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B] {P : Set (FreeProduct A B)}
    (hP : IsPartition P) (hPinf : P.Infinite) :
    ∃ (I : Type u) (_ : Infinite I) (a : I → A) (b : I → B),
      #I = #P ∧
      (∀ α : I, a α ≠ ⊥ ∧ b α ≠ ⊥) ∧
      (Pairwise fun α β : I ↦
        Disjoint (FreeProduct.rect (a α) (b α)) (FreeProduct.rect (a β) (b β))) ∧
      (∀ x : FreeProduct A B, x ≠ ⊥ → ∃ α : I, ¬ Disjoint x (FreeProduct.rect (a α) (b α))) := by
  have hP_aleph0 : ℵ₀ ≤ #P := Cardinal.aleph0_le_mk_set.mpr hPinf
  have hdecomp : ∀ p : P, ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (a i) (a j)) ∧
      p.1 = Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i) :=
    fun p ↦ FreeProduct.exists_fin_disjoint_left_rect_eq p.1
  choose k a b hne hdisj hp_eq using hdecomp
  let I := Σ p : P, Fin (k p)
  let aI : I → A := fun α ↦ a α.1 α.2
  let bI : I → B := fun α ↦ b α.1 α.2
  have hk_pos : ∀ p : P, 0 < k p := fun p ↦ by
    by_contra h0
    have hkz : k p = 0 := Nat.eq_zero_of_not_pos h0
    have hp0 : p.1 = ⊥ := by
      rw [hp_eq p]
      exact le_bot_iff.mp (Finset.sup_le fun i _ ↦ by
        have hi : i.1 < 0 := hkz ▸ i.2
        exact False.elim (Nat.not_lt_zero _ hi))
    exact hP.1.1 (hp0 ▸ p.2)
  let emb : P → I := fun p ↦ ⟨p, ⟨0, hk_pos p⟩⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ congrArg Sigma.fst h
  have hP_inf_coe : Infinite P := Set.infinite_coe_iff.mpr hPinf
  have hI_inf : Infinite I := Infinite.of_injective emb hemb
  have hI_card : #I = #P := le_antisymm (mk_sigma_fin_le k hP_aleph0)
    (Cardinal.mk_le_of_injective hemb)
  have hI_hne : ∀ α : I, aI α ≠ ⊥ ∧ bI α ≠ ⊥ := fun α ↦ hne α.1 α.2
  have hI_disj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (aI α) (bI α)) (FreeProduct.rect (aI β) (bI β)) := by
    rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ hne_idx
    by_cases hp : p₁ = p₂
    · subst hp
      have hi : i₁ ≠ i₂ := fun heq ↦ hne_idx (congrArg (Sigma.mk p₁) heq)
      exact FreeProduct.disjoint_rect_iff.mpr (Or.inl (hdisj p₁ hi))
    · have hp_disj : Disjoint p₁.1 p₂.1 := hP.1.2 p₁.2 p₂.2 fun heq ↦ hp (Subtype.ext heq)
      have h1 : FreeProduct.rect (aI ⟨p₁, i₁⟩) (bI ⟨p₁, i₁⟩) ≤ p₁.1 := by
        rw [hp_eq p₁]
        exact Finset.le_sup (f := fun i ↦ FreeProduct.rect (a p₁ i) (b p₁ i)) (Finset.mem_univ i₁)
      have h2 : FreeProduct.rect (aI ⟨p₂, i₂⟩) (bI ⟨p₂, i₂⟩) ≤ p₂.1 := by
        rw [hp_eq p₂]
        exact Finset.le_sup (f := fun i ↦ FreeProduct.rect (a p₂ i) (b p₂ i)) (Finset.mem_univ i₂)
      exact hp_disj.mono h1 h2
  have hI_cover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (aI α) (bI α)) := fun x hx ↦ by
    obtain ⟨p, hpP, hpx⟩ := hP.2 x hx
    by_contra hno
    push Not at hno
    apply hpx
    have hpeq : p = Finset.univ.sup fun i ↦ FreeProduct.rect (a ⟨p, hpP⟩ i) (b ⟨p, hpP⟩ i) :=
      hp_eq ⟨p, hpP⟩
    rw [hpeq, Finset.disjoint_sup_left]
    intro i _
    exact (hno ⟨⟨p, hpP⟩, i⟩).symm
  exact ⟨I, hI_inf, aI, bI, hI_card, hI_hne, hI_disj, hI_cover⟩

end RectangleReduction

/-! ### Case 2 combinatorial claim and Jardón's splitting lower bound -/

section SplittingLowerBound

/-- Three-way dichotomy claim inside Case 2 of Jardón's splitting lower bound: given pairwise
disjoint nonzero rectangles `rect (a α) (b α)` indexed by an infinite type `I` with
`#I < partitionNumber A`, a dense family `C` in `A`, and `f : C → Finset I` with
`c.1 ≤ a α` for all `α ∈ f c`, either `∅ ∈ Set.range f`, or some `(E.sup b)ᶜ` is nonzero, or
some `insert β E` (`β ∉ E`) gives a centered subfamily of `a`. -/
theorem splitting_lower_bound_claim {A B I : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    [Infinite I] (a : I → A) (b : I → B)
    (hne : ∀ α : I, a α ≠ ⊥ ∧ b α ≠ ⊥)
    (hdisj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (a α) (b α)) (FreeProduct.rect (a β) (b β)))
    (hI_ltA : #I < partitionNumber A)
    (C : Set A)
    (hC_ne : ∀ c ∈ C, c ≠ ⊥)
    (hC_dense : ∀ x : A, x ≠ ⊥ → ∃ c ∈ C, c ≤ x)
    (f : C → Finset I)
    (hf_le : ∀ c : C, ∀ α ∈ f c, c.1 ≤ a α) :
    (∅ ∈ Set.range f) ∨
      (∃ E ∈ Set.range f, (E.sup b)ᶜ ≠ ⊥) ∨
      (∃ E ∈ Set.range f, ∃ β : I, β ∉ E ∧ IsCenteredFamily (a '' (insert β (E : Set I)))) := by
  classical
  have hA_inf : Infinite A :=
    infinite_of_zero_lt_partitionNumber ((zero_le (a := #I)).trans_lt hI_ltA)
  by_contra hcon
  push Not at hcon
  obtain ⟨-, h_sup_top, h_ncent⟩ := hcon
  let d : Finset I → A := fun E ↦ E.inf a
  have hd_ne : ∀ E ∈ Set.range f, d E ≠ ⊥ := by
    rintro E ⟨c, rfl⟩ hbot
    have hle : c.1 ≤ d (f c) := Finset.le_inf fun α hα ↦ hf_le c α hα
    rw [hbot, le_bot_iff] at hle
    exact hC_ne c.1 c.2 hle
  have hinsert_bot : ∀ E ∈ Set.range f, ∀ β : I, β ∉ E → (insert β E).inf a = ⊥ := by
    intro E hE β hβ
    have hnot := h_ncent E hE β hβ
    rw [isCenteredFamily_iff] at hnot
    push Not at hnot
    have hbot_nmem : (⊥ : A) ∉ a '' (insert β (E : Set I)) := by
      rintro ⟨α, -, hbot⟩
      exact (hne α).1 hbot
    obtain ⟨G, hG_sub, hG_ne, hG_bot⟩ := hnot hbot_nmem
    refine le_bot_iff.mp ((Finset.le_inf fun g hg ↦ ?_).trans hG_bot.le)
    obtain ⟨α, hα, rfl⟩ := hG_sub (Finset.mem_coe.mpr hg)
    rw [← Finset.coe_insert] at hα
    exact Finset.inf_le (f := a) (Finset.mem_coe.mp hα)
  have hd_disj : ∀ ⦃E₁ E₂ : Finset I⦄,
      E₁ ∈ Set.range f → E₂ ∈ Set.range f → E₁ ≠ E₂ → Disjoint (d E₁) (d E₂) := by
    intro E₁ E₂ hE₁ hE₂ hne_E
    have hnsub : ¬ (E₁ ⊆ E₂ ∧ E₂ ⊆ E₁) :=
      fun ⟨h1, h2⟩ ↦ hne_E (Finset.Subset.antisymm h1 h2)
    rw [not_and_or, Finset.not_subset, Finset.not_subset] at hnsub
    rcases hnsub with ⟨β, hβ1, hβ2⟩ | ⟨β, hβ2, hβ1⟩
    · refine disjoint_iff.mpr (le_bot_iff.mp ?_)
      have h1 : d E₁ ⊓ d E₂ ≤ a β ⊓ E₂.inf a :=
        inf_le_inf_right (d E₂) (Finset.inf_le hβ1)
      have h2 : a β ⊓ E₂.inf a = (insert β E₂).inf a := (Finset.inf_insert).symm
      rw [h2, hinsert_bot E₂ hE₂ β hβ2] at h1
      exact h1
    · refine disjoint_iff.mpr (le_bot_iff.mp ?_)
      have h1 : d E₁ ⊓ d E₂ ≤ E₁.inf a ⊓ a β :=
        inf_le_inf_left (d E₁) (Finset.inf_le hβ2)
      have h2 : E₁.inf a ⊓ a β = (insert β E₁).inf a := by rw [inf_comm, Finset.inf_insert]
      rw [h2, hinsert_bot E₁ hE₁ β hβ1] at h1
      exact h1
  have hd_injOn : (Set.range f).InjOn d := by
    intro E₁ hE₁ E₂ hE₂ heq
    by_contra hne_E
    have hd := hd_disj hE₁ hE₂ hne_E
    rw [heq, disjoint_self] at hd
    exact hd_ne E₂ hE₂ hd
  let D : Set A := d '' Set.range f
  have hD_disj : IsDisjointFamily D := by
    rw [isDisjointFamily_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨E, hE, hbot⟩
      exact hd_ne E hE hbot
    · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne_d
      exact hd_disj hE₁ hE₂ fun h ↦ hne_d (congrArg d h)
  have hfinset_le : #(Finset I) ≤ #I := by
    calc
      #(Finset I) ≤ #(List I) := Cardinal.mk_le_of_surjective List.toFinset_surjective
      _ ≤ max ℵ₀ #I := Cardinal.mk_list_le_max I
      _ = #I := max_eq_right (Cardinal.aleph0_le_mk I)
  have hD_le : #D ≤ #I :=
    Cardinal.mk_image_le.trans ((Cardinal.mk_set_le (Set.range f)).trans hfinset_le)
  have hex_x : ∃ x : A, x ≠ ⊥ ∧ ∀ y ∈ D, Disjoint y x := by
    by_cases hD_inf : D.Infinite
    · have hD_not : ¬ IsPartition D := fun hpart ↦
        (hD_le.trans_lt hI_ltA).not_ge (partitionNumber_le_of_isPartition hpart hD_inf)
      rw [isPartition_iff] at hD_not
      push Not at hD_not
      exact hD_not hD_disj
    · rw [Set.not_infinite] at hD_inf
      have hR_fin : (Set.range f).Finite := hD_inf.of_finite_image hd_injOn
      by_contra hno
      push Not at hno
      let F : Finset I := hR_fin.toFinset.biUnion id
      obtain ⟨γ, -, hγF⟩ := Set.infinite_univ.exists_notMem_finset F
      obtain ⟨y, ⟨E, hE, rfl⟩, hy⟩ := hno (a γ) (hne γ).1
      have hE_top : E.sup b = ⊤ := compl_eq_bot.mp (h_sup_top E hE)
      have hbγ_eq : b γ = E.sup fun α ↦ b γ ⊓ b α := by
        calc
          b γ = b γ ⊓ ⊤ := (inf_top_eq (b γ)).symm
          _ = b γ ⊓ E.sup b := by rw [hE_top]
          _ = E.sup fun α ↦ b γ ⊓ b α := Finset.sup_inf_distrib_left E b (b γ)
      have hex_α : ∃ α ∈ E, ¬ Disjoint (b α) (b γ) := by
        by_contra hall
        push Not at hall
        apply (hne γ).2
        rw [hbγ_eq]
        refine le_bot_iff.mp (Finset.sup_le fun α hα ↦ ?_)
        exact (disjoint_iff.mp (hall α hα).symm).le
      obtain ⟨α, hαE, hα_b⟩ := hex_α
      have hα_ne_γ : α ≠ γ := fun heq ↦
        hγF (heq ▸ Finset.mem_biUnion.mpr ⟨E, hR_fin.mem_toFinset.mpr hE, hαE⟩)
      have hα_a : ¬ Disjoint (a α) (a γ) := fun hda ↦
        hy (hda.mono_left (Finset.inf_le hαE))
      exact (FreeProduct.disjoint_rect_iff.mp (hdisj hα_ne_γ)).elim hα_a hα_b
  obtain ⟨x, hx_ne, hx_disj⟩ := hex_x
  obtain ⟨c, hcC, hcx⟩ := hC_dense x hx_ne
  have hcle : c ≤ d (f ⟨c, hcC⟩) := Finset.le_inf fun α hα ↦ hf_le ⟨c, hcC⟩ α hα
  have hdisj_cx : Disjoint (d (f ⟨c, hcC⟩)) x :=
    hx_disj (d (f ⟨c, hcC⟩)) ⟨f ⟨c, hcC⟩, ⟨⟨c, hcC⟩, rfl⟩, rfl⟩
  exact hC_ne c hcC (le_bot_iff.mp ((le_inf hcle hcx).trans hdisj_cx.le_bot))

private lemma exists_le_deciding_of_isHomogeneous {A I : Type u} [BooleanAlgebra A]
    [IsHomogeneous A] (a : I → A) (hcard : #I < splittingNumber A)
    {x : A} (hx : x ≠ ⊥) :
    ∃ c : A, c ≠ ⊥ ∧ c ≤ x ∧ ∀ α : I, c ≤ a α ∨ Disjoint c (a α) := by
  classical
  let e : Set.Iic x ≃o A := IsHomogeneous.orderIsoIic x hx
  have hsplit_eq : splittingNumber (Set.Iic x) = splittingNumber A := e.splittingNumber_eq
  let S : Set (Set.Iic x) := (Set.range fun α : I ↦ restrictIic x (a α)) \ {⊥}
  have hS_bot : (⊥ : Set.Iic x) ∉ S := fun h ↦ h.2 (Set.mem_singleton _)
  have hS_card : #S < splittingNumber (Set.Iic x) := by
    calc
      #S ≤ #(Set.range fun α : I ↦ restrictIic x (a α)) :=
        Cardinal.mk_le_mk_of_subset Set.sdiff_subset
      _ ≤ #I := Cardinal.mk_range_le
      _ < splittingNumber A := hcard
      _ = splittingNumber (Set.Iic x) := hsplit_eq.symm
  have hS_not : ¬ IsSplittingFamily S := fun hS ↦
    hS_card.not_ge (splittingNumber_le_of_isSplittingFamily hS)
  rw [isSplittingFamily_iff] at hS_not
  push Not at hS_not
  obtain ⟨u, hu_ne, hu_ns⟩ := hS_not hS_bot
  refine ⟨u.1, fun hbot ↦ hu_ne (Subtype.ext hbot), u.2, fun α ↦ ?_⟩
  by_cases hy0 : restrictIic x (a α) = ⊥
  · refine Or.inr (disjoint_iff.mpr (le_bot_iff.mp ?_))
    have hbot : a α ⊓ x = ⊥ := by
      simpa only [coe_restrictIic_apply, Set.Iic.coe_bot] using congrArg Subtype.val hy0
    calc
      u.1 ⊓ a α ≤ x ⊓ a α := inf_le_inf_right (a α) u.2
      _ = a α ⊓ x := inf_comm _ _
      _ = ⊥ := hbot
  · have hyS : restrictIic x (a α) ∈ S := ⟨⟨α, rfl⟩, hy0⟩
    have hnot := hu_ns (restrictIic x (a α)) hyS
    by_cases h1 : u ⊓ restrictIic x (a α) = ⊥
    · refine Or.inr (disjoint_iff.mpr ?_)
      have hval : u.1 ⊓ (a α ⊓ x) = ⊥ := by
        simpa only [Set.Iic.coe_inf, coe_restrictIic_apply, Set.Iic.coe_bot] using
          congrArg Subtype.val h1
      calc
        u.1 ⊓ a α = (u.1 ⊓ x) ⊓ a α := by rw [inf_eq_left.mpr u.2]
        _ = u.1 ⊓ (a α ⊓ x) := by rw [inf_assoc, inf_comm x (a α)]
        _ = ⊥ := hval
    · have h2 := hnot h1
      rw [← _root_.sdiff_eq, sdiff_eq_bot_iff] at h2
      have hle : u.1 ≤ (restrictIic x (a α)).1 := h2
      rw [coe_restrictIic_apply] at hle
      exact Or.inl (hle.trans inf_le_left)

private lemma min_partitionNumber_splittingNumber_le_partitionNumber_freeProduct
    {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B] [IsHomogeneous A] [IsHomogeneous B]
    (hA : ℵ₁ ≤ partitionNumber A) (hB : ℵ₁ ≤ partitionNumber B) :
    min (min (partitionNumber A) (partitionNumber B)) (splittingNumber A) ≤
      partitionNumber (FreeProduct A B) := by
  classical
  have hA_inf : Infinite A := infinite_of_aleph_one_le_partitionNumber hA
  have hB_inf : Infinite B := infinite_of_aleph_one_le_partitionNumber hB
  have hA_atomless : IsAtomless A := IsHomogeneous.isAtomless
  have hB_atomless : IsAtomless B := IsHomogeneous.isAtomless
  have hAB_inf : Infinite (FreeProduct A B) := FreeProduct.infinite_of_left
  rw [le_partitionNumber_iff]
  intro P hP hPinf
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI_inf, a, b, hI_card, hne, hdisj, hcover⟩ :=
    FreeProduct.exists_indexed_rect_partition_of_isPartition hP hPinf
  have hI_ltA : #I < partitionNumber A :=
    hI_card.symm ▸ (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hI_ltB : #I < partitionNumber B :=
    hI_card.symm ▸ (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hI_ltS : #I < splittingNumber A := hI_card.symm ▸ (hlt.trans_le (min_le_right _ _))
  by_cases hcase : ∃ E : Set I, E.Infinite ∧ IsCenteredFamily (a '' E)
  · obtain ⟨E, hE_inf, hE_cent⟩ := hcase
    let emb : ℕ ↪ E := hE_inf.natEmbedding
    let E₀ : Set I := Set.range fun n : ℕ ↦ (emb n).1
    have hE₀_sub : E₀ ⊆ E := by
      rintro _ ⟨n, rfl⟩
      exact (emb n).2
    have hE₀_inj : Function.Injective (fun n : ℕ ↦ (emb n).1) :=
      Subtype.val_injective.comp emb.injective
    have hE₀_inf : E₀.Infinite := Set.infinite_range_of_injective hE₀_inj
    have hE₀_cent : IsCenteredFamily (a '' E₀) := hE_cent.mono (Set.image_mono hE₀_sub)
    have hpA_gt : ℵ₀ < pseudointersectionNumber A := by
      refine lt_of_le_of_ne aleph0_le_pseudointersectionNumber ?_
      intro heq
      have hpart := partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr heq.symm
      exact (Cardinal.aleph0_lt_aleph_one.trans_le hA).ne' hpart
    have hE₀_card : #(a '' E₀) < pseudointersectionNumber A := by
      calc
        #(a '' E₀) ≤ #E₀ := Cardinal.mk_image_le
        _ ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)
        _ < pseudointersectionNumber A := hpA_gt
    obtain ⟨a', ha'_ne, ha'_le⟩ := hasPseudointersection_of_card_lt hE₀_cent hE₀_card
    obtain ⟨a₀, ha₀_ne, ha₀_le, ha₀_dec⟩ :=
      exists_le_deciding_of_isHomogeneous a hI_ltS ha'_ne
    let E₁ : Set I := {α : I | a₀ ≤ a α}
    have hE₀_E₁ : E₀ ⊆ E₁ := fun α hα ↦ ha₀_le.trans (ha'_le (a α) ⟨α, hα, rfl⟩)
    have hE₁_inf : E₁.Infinite := hE₀_inf.mono hE₀_E₁
    have hb_disj : E₁.Pairwise fun α β ↦ Disjoint (b α) (b β) := by
      intro α hα β hβ hne_ab
      have hna : ¬ Disjoint (a α) (a β) := fun hd ↦
        ha₀_ne (le_bot_iff.mp ((le_inf hα hβ).trans hd.le_bot))
      exact (FreeProduct.disjoint_rect_iff.mp (hdisj hne_ab)).resolve_left hna
    have hb_inj : E₁.InjOn b := by
      intro α hα β hβ heq
      by_contra hne_ab
      have hd := hb_disj hα hβ hne_ab
      dsimp only at hd
      rw [heq, disjoint_self] at hd
      exact (hne β).2 hd
    have hBE₁_disj : IsDisjointFamily (b '' E₁) := by
      rw [isDisjointFamily_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨α, -, hbot⟩
        exact (hne α).2 hbot
      · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne_b
        exact hb_disj hα hβ fun heq ↦ hne_b (congrArg b heq)
    have hBE₁_inf : (b '' E₁).Infinite := hE₁_inf.image hb_inj
    have hBE₁_not : ¬ IsPartition (b '' E₁) := by
      intro hpart
      have hle : partitionNumber B ≤ #(b '' E₁) := partitionNumber_le_of_isPartition hpart hBE₁_inf
      have hlt_B : #(b '' E₁) < partitionNumber B :=
        (Cardinal.mk_image_le.trans (Cardinal.mk_set_le E₁)).trans_lt hI_ltB
      exact hlt_B.not_ge hle
    rw [isPartition_iff] at hBE₁_not
    push Not at hBE₁_not
    obtain ⟨b₀, hb₀_ne, hb₀_disj⟩ := hBE₁_not hBE₁_disj
    have hrect_ne : FreeProduct.rect a₀ b₀ ≠ ⊥ :=
      FreeProduct.rect_ne_bot_iff.mpr ⟨ha₀_ne, hb₀_ne⟩
    obtain ⟨α, hα⟩ := hcover (FreeProduct.rect a₀ b₀) hrect_ne
    rw [FreeProduct.disjoint_rect_iff, not_or] at hα
    have hαE₁ : α ∈ E₁ := (ha₀_dec α).resolve_right fun hd ↦ hα.1 hd
    exact hα.2 (hb₀_disj (b α) ⟨α, hαE₁, rfl⟩).symm
  · push Not at hcase
    let C : Set A := {c : A | c ≠ ⊥ ∧ ∀ α : I, c ≤ a α ∨ Disjoint c (a α)}
    have hC_ne : ∀ c ∈ C, c ≠ ⊥ := fun _ hc ↦ hc.1
    have hC_dense : ∀ x : A, x ≠ ⊥ → ∃ c ∈ C, c ≤ x := fun x hx ↦ by
      obtain ⟨c, hc_ne, hcx, hc_dec⟩ := exists_le_deciding_of_isHomogeneous a hI_ltS hx
      exact ⟨c, ⟨hc_ne, hc_dec⟩, hcx⟩
    have hfin_set : ∀ c : C, {α : I | c.1 ≤ a α}.Finite := fun c ↦ by
      by_contra hinf
      rw [Set.not_finite] at hinf
      apply hcase {α : I | c.1 ≤ a α} hinf
      rw [isCenteredFamily_iff]
      refine ⟨?_, fun G hG hGn hbot ↦ ?_⟩
      · rintro ⟨α, hα, hbot⟩
        exact c.2.1 (le_bot_iff.mp (hbot ▸ hα))
      · have hcle : c.1 ≤ G.inf id := Finset.le_inf fun g hg ↦ by
          obtain ⟨α, hα, rfl⟩ := hG (Finset.mem_coe.mpr hg)
          exact hα
        rw [hbot, le_bot_iff] at hcle
        exact c.2.1 hcle
    let f : C → Finset I := fun c ↦ (hfin_set c).toFinset
    have hf_le : ∀ c : C, ∀ α ∈ f c, c.1 ≤ a α :=
      fun c α hα ↦ (hfin_set c).mem_toFinset.mp hα
    have hf_disj : ∀ c : C, ∀ α : I, α ∉ f c → Disjoint c.1 (a α) := fun c α hα ↦
      (c.2.2 α).resolve_left fun hle ↦ hα ((hfin_set c).mem_toFinset.mpr hle)
    rcases splitting_lower_bound_claim a b hne hdisj hI_ltA C hC_ne hC_dense f hf_le with
      ⟨c, hc⟩ | ⟨E, ⟨c, rfl⟩, hb_ne⟩ | ⟨E, ⟨c, rfl⟩, β, hβ_not, hcent⟩
    · have hrect_ne : FreeProduct.rect c.1 (⊤ : B) ≠ ⊥ :=
        FreeProduct.rect_ne_bot_iff.mpr ⟨c.2.1, top_ne_bot⟩
      obtain ⟨α, hα⟩ := hcover (FreeProduct.rect c.1 (⊤ : B)) hrect_ne
      rw [FreeProduct.disjoint_rect_iff, not_or] at hα
      have hα_nmem : α ∉ f c := by
        rw [hc]
        exact Finset.notMem_empty α
      exact hα.1 (hf_disj c α hα_nmem)
    · have hrect_ne : FreeProduct.rect c.1 ((f c).sup b)ᶜ ≠ ⊥ :=
        FreeProduct.rect_ne_bot_iff.mpr ⟨c.2.1, hb_ne⟩
      obtain ⟨α, hα⟩ := hcover (FreeProduct.rect c.1 ((f c).sup b)ᶜ) hrect_ne
      rw [FreeProduct.disjoint_rect_iff, not_or] at hα
      by_cases hα_mem : α ∈ f c
      · exact hα.2 (disjoint_compl_left.mono_right (Finset.le_sup hα_mem))
      · exact hα.1 (hf_disj c α hα_mem)
    · have hrect_ne : FreeProduct.rect c.1 (b β) ≠ ⊥ :=
        FreeProduct.rect_ne_bot_iff.mpr ⟨c.2.1, (hne β).2⟩
      obtain ⟨α, hα⟩ := hcover (FreeProduct.rect c.1 (b β)) hrect_ne
      rw [FreeProduct.disjoint_rect_iff, not_or] at hα
      by_cases hα_mem : α ∈ f c
      · have hne_βα : β ≠ α := fun heq ↦ hβ_not (heq ▸ hα_mem)
        have hda : Disjoint (a β) (a α) :=
          (FreeProduct.disjoint_rect_iff.mp (hdisj hne_βα)).resolve_right fun hdb ↦ hα.2 hdb
        have hG_sub : (({a β, a α} : Finset A) : Set A) ⊆ a '' (insert β ((f c : Set I))) := by
          intro x hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact ⟨β, Set.mem_insert β _, rfl⟩
          · exact ⟨α, Set.mem_insert_of_mem β (Finset.mem_coe.mpr hα_mem), rfl⟩
        have hG_ne : ({a β, a α} : Finset A).Nonempty := ⟨a β, Finset.mem_insert_self _ _⟩
        have hinf_ne : ({a β, a α} : Finset A).inf id ≠ ⊥ := hcent.2 {a β, a α} hG_sub hG_ne
        have hinf_eq : ({a β, a α} : Finset A).inf id = a β ⊓ a α := by
          rw [Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq]
        exact hinf_ne (hinf_eq.trans (disjoint_iff.mp hda))
      · exact hα.1 (hf_disj c α hα_mem)

/-- **Jardón's splitting lower bound** (`\label{cota_s}`): for homogeneous Boolean algebras `A`
and `B` with `ℵ₁ ≤ partitionNumber A` and `ℵ₁ ≤ partitionNumber B`,
`min (min (partitionNumber A) (partitionNumber B))
  (max (splittingNumber A) (splittingNumber B)) ≤ partitionNumber (FreeProduct A B)`. -/
theorem jardon_splitting_partitionNumber_freeProduct_lower_bound {A B : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B] [IsHomogeneous A] [IsHomogeneous B]
    (hA : ℵ₁ ≤ partitionNumber A) (hB : ℵ₁ ≤ partitionNumber B) :
    min (min (partitionNumber A) (partitionNumber B))
        (max (splittingNumber A) (splittingNumber B)) ≤
      partitionNumber (FreeProduct A B) := by
  have hleft : min (min (partitionNumber A) (partitionNumber B)) (splittingNumber A) ≤
      partitionNumber (FreeProduct A B) :=
    min_partitionNumber_splittingNumber_le_partitionNumber_freeProduct hA hB
  have hright : min (min (partitionNumber A) (partitionNumber B)) (splittingNumber B) ≤
      partitionNumber (FreeProduct A B) := by
    rw [(FreeProduct.comm (A := A) (B := B)).partitionNumber_eq, min_comm (partitionNumber A)]
    exact min_partitionNumber_splittingNumber_le_partitionNumber_freeProduct hB hA
  rcases le_total (splittingNumber A) (splittingNumber B) with hAB | hBA
  · rwa [max_eq_right hAB]
  · rwa [max_eq_left hBA]

end SplittingLowerBound

/-! ### Comparison with the pseudointersection lower bound and domain witness -/

section ComparisonAndWitness

/-- For every homogeneous Boolean algebra `B`,
`pseudointersectionNumber B ≤ splittingNumber B`. -/
theorem pseudointersectionNumber_le_splittingNumber_of_isHomogeneous {B : Type u}
    [BooleanAlgebra B] [IsHomogeneous B] :
    pseudointersectionNumber B ≤ splittingNumber B := by
  rcases finite_or_infinite B with hfin | hinf
  · rw [pseudointersectionNumber_eq_zero_of_finite]
    exact zero_le
  · have hAtom : IsAtomless B := IsHomogeneous.isAtomless
    exact pseudointersectionNumber_le_splittingNumber

/-- For homogeneous Boolean algebras `A` and `B`, Jardón's splitting lower bound dominates the
general pseudointersection lower bound. -/
theorem jardon_pseudointersection_lower_bound_le_splitting_lower_bound {A B : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B] [IsHomogeneous A] [IsHomogeneous B] :
    min (min (partitionNumber A) (partitionNumber B))
        (max (pseudointersectionNumber A) (pseudointersectionNumber B)) ≤
      min (min (partitionNumber A) (partitionNumber B))
        (max (splittingNumber A) (splittingNumber B)) :=
  min_le_min le_rfl (max_le_max
    pseudointersectionNumber_le_splittingNumber_of_isHomogeneous
    pseudointersectionNumber_le_splittingNumber_of_isHomogeneous)

/-- Intended-domain joint non-vacuity witness on
`B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient`: `B` is homogeneous, satisfies
`ℵ₁ ≤ partitionNumber B`, and Jardón's splitting lower bound yields
`min Cardinal.almostDisjointnessNumber Cardinal.splittingNumber ≤
  partitionNumber (FreeProduct B B)`. -/
theorem pomegaFin_freeProduct_splitting_bound_witness :
    IsHomogeneous (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      ℵ₁ ≤ partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      min Cardinal.almostDisjointnessNumber Cardinal.splittingNumber ≤
        partitionNumber (FreeProduct (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
          (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hhom : IsHomogeneous B := isHomogeneous_pomegaFin
  have hpart : ℵ₁ ≤ partitionNumber B := by
    rw [partitionNumber_pomegaFin_eq]
    exact Cardinal.aleph_one_le_almostDisjointnessNumber
  refine ⟨hhom, hpart, ?_⟩
  have hbound := jardon_splitting_partitionNumber_freeProduct_lower_bound (A := B) (B := B)
    hpart hpart
  dsimp only [B] at hbound
  simpa only [partitionNumber_pomegaFin_eq, splittingNumber_pomegaFin_eq, min_self, max_self]
    using hbound

end ComparisonAndWitness

end BooleanAlgebra

end Papers.arxiv_2202_13451
