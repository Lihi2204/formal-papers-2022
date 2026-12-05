module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujan Pal, Jyotirmoy Poddar, "A Study Of
   Some Generalized Central Sets Theorem Along Phulara's Way", arXiv:2207.01247 (v3),
   https://arxiv.org/abs/2207.01247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich
public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.StrongerTheorem
public import PaperLib.Combinatorics.CentralSet.OrderedWord
public import PaperLib.Combinatorics.CentralSet.CombinatorialWord
public import PaperLib.Combinatorics.CentralSet.JSetFilter
public import PaperLib.Combinatorics.CentralSet.CSetUltrafilter
public import Mathlib.Data.PNat.Basic

/-!
# Section 1–2 Background Ramsey and Central Sets Theorems

This module formalizes the background Ramsey and Central Sets results from Sections 1 and 2 of
Sujan Pal and Jyotirmoy Poddar, *"A Study Of Some Generalized Central Sets Theorem Along Phulara's
Way"* (`arXiv:2207.01247v3`, `main.tex`, lines 53–314):

1. **van der Waerden's Theorem (`van_der_waerden_theorem`, `van_der_waerden_theorem_pnat`)**:
   infinitary monochromatic arithmetic progressions of arbitrary length for finite colorings of
   `ℕ` and `ℕ+`.
2. **Furstenberg's Original Central Sets Theorem (`original_central_sets_theorem_pnat`,
   `original_central_sets_theorem`)**: multi-sequence central-set containment for `ℤ`-valued
   sequences on central subsets of `ℕ+` and `ℕ`.
3. **Algebraic central sets and commutative `J`-sets (`centralSet_iff_mem_minimalIdeal_idempotent`,
   `isAddJSet_comm_iff_nat`)**: Bergelson--Hindman minimal-idempotent characterization and the
   equivalence between semigroup `J`-sets and additive nonempty finite-sum `J`-sets for
   commutative semigroups.
4. **Phulara's Noncommutative `J(S)` Central Sets Theorem (`phulara_noncomm_jSet_central_sets`,
   `exists_phulara_noncomm_jSet_witness`)**: Phulara's 2015 theorem for sequences of sets
   belonging to an idempotent ultrafilter `r ∈ J(S)`, together with a non-vacuity witness on
   `Multiplicative ℕ+`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set PaperLib

/-! ### 1. van der Waerden's Theorem (Theorem 1.1) -/

section VanDerWaerden

/-- **Theorem 1.1** (`main.tex` lines 63–73, van der Waerden's Theorem on `ℕ`): for any `l r : ℕ`
and any `r`-coloring `c : ℕ → Fin r`, there exist `a d : ℕ` with `0 < a` and `0 < d` and a
color `i : Fin r` such that `c (a + u * d) = i` for all `u ≤ l`. -/
theorem van_der_waerden_theorem (l r : ℕ) (c : ℕ → Fin r) :
    ∃ (a d : ℕ) (i : Fin r), 0 < a ∧ 0 < d ∧ ∀ u ≤ l, c (a + u * d) = i := by
  let N := Nat.vanDerWaerden r (l + 1)
  obtain ⟨i, a₀, d, hd, hu⟩ := Nat.isArithProgRamsey_vanDerWaerden r (l + 1) (fun x ↦ c (x.1 + 1))
  refine ⟨a₀ + 1, d, i, Nat.succ_pos a₀, hd, fun u hul ↦ ?_⟩
  obtain ⟨_, hc⟩ := hu u (Nat.lt_succ_of_le hul)
  simpa [Nat.add_right_comm] using hc

/-- **Theorem 1.1** (`main.tex` lines 63–73, van der Waerden's Theorem on `ℕ+`): for any
`l r : ℕ` and any `r`-coloring `c : ℕ+ → Fin r`, there exist `a d : ℕ+` and a color `i : Fin r`
such that `c ⟨(a : ℕ) + u * (d : ℕ), _⟩ = i` for all `u ≤ l`. -/
theorem van_der_waerden_theorem_pnat (l r : ℕ) (c : ℕ+ → Fin r) :
    ∃ (a d : ℕ+) (i : Fin r),
      ∀ u ≤ l, c ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.pos _⟩ = i := by
  let c' : ℕ → Fin r := fun n ↦ if hn : 0 < n then c ⟨n, hn⟩ else c 1
  obtain ⟨a, d, i, ha, hd, hc⟩ := van_der_waerden_theorem l r c'
  refine ⟨⟨a, ha⟩, ⟨d, hd⟩, i, fun u hul ↦ ?_⟩
  have hpos : 0 < a + u * d := Nat.add_pos_left ha _
  have hval := hc u hul
  dsimp only [c'] at hval
  rwa [dite_eq_left hpos] at hval

end VanDerWaerden

/-! ### 2. Furstenberg's Original Central Sets Theorem (Theorem 1.2) -/

section OriginalCentralSets

/-- **Theorem 1.2** (`main.tex` lines 79–93, Furstenberg's Original Central Sets Theorem on `ℕ+`):
given an additively central subset `A ⊆ ℕ+` and `k` sequences `y : Fin k → ℕ → ℤ`, there exist
`a : ℕ → ℤ` and `H : ℕ → Finset ℕ` with `(H n).Nonempty` and `max H n < min H (n + 1)` such that
`∑ n ∈ F, (a n + ∑ t ∈ H n, y i t) ∈ ((↑) : ℕ+ → ℤ) '' A` for every `i : Fin k` and nonempty
`F : Finset ℕ`. -/
theorem original_central_sets_theorem_pnat {A : Set ℕ+} (hA : Set.IsAddCentralSet A)
    (k : ℕ) (y : Fin k → ℕ → ℤ) :
    ∃ (a : ℕ → ℤ) (H : ℕ → Finset ℕ),
      (∀ n : ℕ, (H n).Nonempty) ∧
      (∀ n : ℕ, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
      (∀ (i : Fin k) (F : Finset ℕ), F.Nonempty →
        (∑ n ∈ F, (a n + ∑ t ∈ H n, y i t)) ∈ ((↑) : ℕ+ → ℤ) '' A) := by
  classical
  let u : ℕ+ → ℕ+ := fun t ↦
    ⟨(Finset.univ.sup fun i : Fin k ↦ (y i ((t : ℕ) - 1)).natAbs) + 1, Nat.succ_pos _⟩
  have hu_ge : ∀ (i : Fin k) (t : ℕ+), (y i ((t : ℕ) - 1)).natAbs + 1 ≤ (u t : ℕ) :=
    fun i t ↦ Nat.succ_le_succ
      (Finset.le_sup (f := fun j : Fin k ↦ (y j ((t : ℕ) - 1)).natAbs) (Finset.mem_univ i))
  let v : Fin k → ℕ+ → ℕ+ := fun i t ↦
    ⟨(((u t : ℕ) : ℤ) + y i ((t : ℕ) - 1)).toNat,
      by have := hu_ge i t; exact Int.lt_toNat.mpr (by omega)⟩
  have hv_eq : ∀ (i : Fin k) (t : ℕ+),
      ((v i t : ℕ) : ℤ) = ((u t : ℕ) : ℤ) + y i ((t : ℕ) - 1) := fun i t ↦ by
    have := hu_ge i t; exact Int.toNat_of_nonneg (by omega)
  obtain ⟨b, K, hKne, hKlt, hsum⟩ := hA.exists_centralSetsTheorem k v
  let a : ℕ → ℤ := fun n ↦ ((b n.succPNat : ℕ) : ℤ) + ∑ s ∈ K n.succPNat, ((u s : ℕ) : ℤ)
  let H : ℕ → Finset ℕ := fun n ↦ (K n.succPNat).image (fun t : ℕ+ ↦ (t : ℕ) - 1)
  have hinj : Function.Injective (fun t : ℕ+ ↦ (t : ℕ) - 1) := fun t₁ t₂ h ↦
    PNat.eq (by have := t₁.pos; have := t₂.pos; dsimp only at h; omega)
  refine ⟨a, H, fun n ↦ (hKne n.succPNat).image _, fun n t₁ ht₁ t₂ ht₂ ↦ ?_, fun i F hF ↦ ?_⟩
  · rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hlt := lt_of_le_of_lt ((K n.succPNat).le_max' s₁ hs₁)
      (lt_of_lt_of_le (hKlt n.succPNat) ((K (n.succPNat + 1)).min'_le s₂ hs₂))
    have h1 := s₁.pos; have h2 := s₂.pos; have hlt' : (s₁ : ℕ) < (s₂ : ℕ) := hlt
    change (s₁ : ℕ) - 1 < (s₂ : ℕ) - 1; omega
  · let H₀ : Finset ℕ+ := F.image Nat.succPNat
    have hH₀ : H₀.Nonempty := hF.image Nat.succPNat
    have hterm : ∀ n : ℕ, a n + ∑ t ∈ H n, y i t =
        ((b n.succPNat + Finset.sortedAddSemigroupSum (K n.succPNat) (hKne n.succPNat)
          (v i) : ℕ+) : ℤ) := fun n ↦ by
      rw [PNat.add_coe, Nat.cast_add, PNat.coe_sortedAddSemigroupSum, Nat.cast_sum]
      simp only [a, H, Finset.sum_image (fun x _ y _ h ↦ hinj h), add_assoc]
      congr 1; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (hv_eq i s).symm
    have hFsum : (∑ n ∈ F, (a n + ∑ t ∈ H n, y i t)) =
        ((Finset.sortedAddSemigroupSum H₀ hH₀
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (v i)) : ℕ+) : ℤ) := by
      rw [PNat.coe_sortedAddSemigroupSum, Nat.cast_sum,
        Finset.sum_image (fun x _ y _ h ↦ Nat.succPNat_injective h)]
      exact Finset.sum_congr rfl fun n _ ↦ hterm n
    rw [hFsum]; exact ⟨_, hsum i H₀ hH₀, rfl⟩

/-- **Theorem 1.2** (`main.tex` lines 79–93, Furstenberg's Original Central Sets Theorem on `ℕ`):
given an additively central subset `C ⊆ ℕ` and `k` sequences `y : Fin k → ℕ → ℤ`, there exist
`a : ℕ → ℤ` and `H : ℕ → Finset ℕ` with `(H n).Nonempty` and `max H n < min H (n + 1)` such that
`∑ n ∈ F, (a n + ∑ t ∈ H n, y i t) ∈ ((↑) : ℕ → ℤ) '' C` for every `i : Fin k` and nonempty
`F : Finset ℕ`. -/
theorem original_central_sets_theorem {C : Set ℕ} (hC : Set.IsAddCentralSet C)
    (k : ℕ) (y : Fin k → ℕ → ℤ) :
    ∃ (a : ℕ → ℤ) (H : ℕ → Finset ℕ),
      (∀ n : ℕ, (H n).Nonempty) ∧
      (∀ n : ℕ, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
      (∀ (i : Fin k) (F : Finset ℕ), F.Nonempty →
        (∑ n ∈ F, (a n + ∑ t ∈ H n, y i t)) ∈ ((↑) : ℕ → ℤ) '' C) := by
  have hpre : Set.IsAddCentralSet (PNat.val ⁻¹' C) :=
    Set.isAddCentralSet_preimage_pnatVal_iff.mpr hC
  obtain ⟨a, H, hHne, hHlt, hmem⟩ := original_central_sets_theorem_pnat hpre k y
  refine ⟨a, H, hHne, hHlt, fun i F hF ↦ ?_⟩
  obtain ⟨x, hx, hxeq⟩ := hmem i F hF
  exact ⟨(x : ℕ), hx, hxeq⟩

end OriginalCentralSets

/-! ### 3. Algebraic Central Sets and Commutative `J`-Sets (Definitions 2.1–2.2) -/

section AlgebraicDefs

open scoped UltrafilterSemigroup

/-- **Definition 2.1** (`main.tex` lines 230–234): a subset `A ⊆ S` of a semigroup `S` is central
if and only if there exists a minimal idempotent `p ∈ K(β S)` with `A ∈ p`. -/
theorem centralSet_iff_mem_minimalIdeal_idempotent {S : Type*} [Semigroup S] {A : Set S} :
    Set.IsCentralSet A ↔
      ∃ p ∈ Semigroup.minimalIdeal (Ultrafilter S), IsIdempotentElem p ∧ A ∈ p :=
  Set.isCentralSet_iff_exists_mem_minimalIdeal_idempotent

/-- **Definition 2.2(6)–(7)** (`main.tex` lines 260–271): in a nonempty commutative additive
semigroup `(S, +)`, `Multiplicative.toAdd ⁻¹' A` is a semigroup `J`-set if and only if for every
nonempty finite family `F : Finset (ℕ → S)`, there exist `a : S` and a nonempty `H : Finset ℕ`
such that `a + H.nonemptyAddSum hH f ∈ A` for all `f ∈ F`. -/
theorem isAddJSet_comm_iff_nat {S : Type*} [AddCommSemigroup S] [Nonempty S] {A : Set S} :
    Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) ↔
      ∀ F : Finset (ℕ → S), F.Nonempty →
        ∃ (a : S) (H : Finset ℕ) (hH : H.Nonempty), ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A := by
  classical
  rw [Semigroup.isJSet_iff_nat]
  constructor
  · intro hJ F hF
    let G : Semigroup.NonemptyFinset (ℕ → Multiplicative S) :=
      Semigroup.NonemptyFinset.mk' (F.image fun f n ↦ Multiplicative.ofAdd (f n)) (hF.image _)
    obtain ⟨m, a, u, hu, hmem⟩ := hJ G
    have hfin_ne : (Finset.univ : Finset (Fin (m : ℕ))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, m.pos⟩⟩
    let eu : Fin (m : ℕ) ↪ ℕ := ⟨u, hu.injective⟩
    let H : Finset ℕ := Finset.univ.map eu
    have hH : H.Nonempty := hfin_ne.map
    let a₀ : S := (Semigroup.finProd m (fun i ↦ a i.castSucc) * a (Fin.last (m : ℕ))).toAdd
    refine ⟨a₀, H, hH, fun f hf ↦ ?_⟩
    have hg := hmem (fun n ↦ Multiplicative.ofAdd (f n)) (Finset.mem_image_of_mem _ hf)
    rw [Set.mem_preimage, Semigroup.finProd_mul_distrib, mul_right_comm, toAdd_mul] at hg
    have hsum :
        (Semigroup.finProd m (fun i ↦ Multiplicative.ofAdd (f (u i)))).toAdd =
          H.nonemptyAddSum hH f := by
      rw [Finset.nonemptyAddSum_map Finset.univ hfin_ne eu hH f]
      apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
      rw [ofAdd_toAdd, Semigroup.coe_finProd_comm, Finset.coe_ofAdd_nonemptyAddSum]; rfl
    rwa [← hsum]
  · intro hcomm G
    let s₀ : S := Classical.arbitrary S
    let shift : (ℕ → Multiplicative S) → (ℕ → S) := fun g n ↦ s₀ + (g n).toAdd
    obtain ⟨a₀, H, hH, hmem⟩ := hcomm ((G : Finset _).image shift) (G.nonempty.image shift)
    let m : ℕ+ := ⟨H.card, Finset.card_pos.mpr hH⟩
    let e : Fin (m : ℕ) ≃o H := H.orderIsoOfFin rfl
    let u : Fin (m : ℕ) → ℕ := fun i ↦ (e i).1
    have hu : StrictMono u := fun _ _ hij ↦ e.strictMono hij
    let a : Fin ((m : ℕ) + 1) → Multiplicative S :=
      Fin.snoc (fun _ : Fin (m : ℕ) ↦ Multiplicative.ofAdd s₀) (Multiplicative.ofAdd a₀)
    refine ⟨m, a, u, hu, fun g hg ↦ ?_⟩
    have hfin_ne : (Finset.univ : Finset (Fin (m : ℕ))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, m.pos⟩⟩
    let eu : Fin (m : ℕ) ↪ ℕ := ⟨u, hu.injective⟩
    have hmap : (Finset.univ : Finset (Fin (m : ℕ))).map eu = H := by
      ext t
      simp only [Finset.mem_map, Finset.mem_univ, true_and, eu, u]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ht ↦ ⟨e.symm ⟨t, ht⟩, ?_⟩⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
    have hprod_eq :
        ((Semigroup.finProd m fun i ↦ a i.castSucc * g (u i)) * a (Fin.last (m : ℕ))).toAdd =
          a₀ + H.nonemptyAddSum hH (shift g) := by
      have ha_last : a (Fin.last (m : ℕ)) = Multiplicative.ofAdd a₀ := Fin.snoc_last _ _
      have ha_cast : ∀ i : Fin (m : ℕ), a i.castSucc = Multiplicative.ofAdd s₀ :=
        fun i ↦ Fin.snoc_castSucc _ _ i
      rw [ha_last, toAdd_mul, toAdd_ofAdd, add_comm]
      have hsum_eq : H.nonemptyAddSum hH (shift g) =
          (Finset.univ : Finset (Fin (m : ℕ))).nonemptyAddSum hfin_ne (fun i ↦ shift g (u i)) :=
        (Finset.nonemptyAddSum_congr hmap.symm fun _ _ ↦ rfl).trans
          (Finset.nonemptyAddSum_map Finset.univ hfin_ne eu (hfin_ne.map (f := eu)) (shift g))
      congr 1; rw [hsum_eq]
      apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
      rw [ofAdd_toAdd, Semigroup.coe_finProd_comm, Finset.coe_ofAdd_nonemptyAddSum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ha_cast i]; simp [shift, u]
    rw [Set.mem_preimage, hprod_eq]
    exact hmem (shift g) (Finset.mem_image_of_mem shift hg)

end AlgebraicDefs

/-! ### 4. Phulara's Noncommutative `J(S)` Central Sets Theorem (Theorem 1.5) -/

section PhularaNoncommJSet

open scoped UltrafilterSemigroup

private lemma coe_combWord_eq_list_prod {S α : Type*} [Semigroup S] :
    ∀ (l : ℕ) (a : Fin (l + 1) → S) (t : Fin l → α) (f : α → S),
      WithOne.coe (Semigroup.combWord l a t f) =
        (List.ofFn (fun i : Fin l ↦ WithOne.coe (a i.castSucc * f (t i)))).prod *
          WithOne.coe (a (Fin.last l))
  | 0, a, _, _ => by simp [Semigroup.combWord_zero]
  | l + 1, a, t, f => by
    rw [Semigroup.combWord_succ, WithOne.coe_mul, WithOne.coe_mul,
      coe_combWord_eq_list_prod l (Fin.tail a) (Fin.tail t) f, List.ofFn_succ, List.prod_cons,
      ← WithOne.coe_mul, Fin.castSucc_zero]
    simp only [mul_assoc]; rfl

private lemma combWord_eq_finProd_mul {S α : Type*} [Semigroup S]
    (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : Fin (m : ℕ) → α) (f : α → S) :
    Semigroup.combWord (m : ℕ) a t f =
      (Semigroup.finProd m fun i ↦ a i.castSucc * f (t i)) * a (Fin.last (m : ℕ)) := by
  apply WithOne.coe_injective
  rw [coe_combWord_eq_list_prod, WithOne.coe_mul, Semigroup.coe_finProd_list]

private lemma isJSet_exists_combWord_gt_nat {S : Type*} [Semigroup S] {A : Set S}
    (hA : Semigroup.IsJSet A) (F : Finset (ℕ → S)) (hF : F.Nonempty) (bound : ℕ) :
    ∃ (l : ℕ) (hl : 0 < l) (a : Fin (l + 1) → S) (t : Fin l → ℕ),
      StrictMono t ∧ bound < t ⟨0, hl⟩ ∧ ∀ f ∈ F, Semigroup.combWord l a t f ∈ A := by
  classical
  let shift : (ℕ → S) → (ℕ → S) := fun f n ↦ f (n + bound + 1)
  let G : Semigroup.NonemptyFinset (ℕ → S) :=
    Semigroup.NonemptyFinset.mk' (F.image shift) (hF.image shift)
  obtain ⟨m, a, u, hu, hmem⟩ := Semigroup.isJSet_iff_nat.mp hA G
  let t : Fin (m : ℕ) → ℕ := fun i ↦ u i + bound + 1
  refine ⟨(m : ℕ), m.pos, a, t, fun i j hij ↦ by dsimp [t]; have := hu hij; omega,
    by dsimp [t]; omega, fun f hf ↦ ?_⟩
  rw [combWord_eq_finProd_mul m a t f]
  exact hmem (shift f) (Finset.mem_image_of_mem shift hf)

private lemma orderedProd_univ_fin_one {S : Type*} [Semigroup S] (n : ℕ) (hn : n = 1)
    (x : Fin n → S) (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    Semigroup.orderedProd x Finset.univ h = x ⟨0, by omega⟩ := by
  subst hn; exact Semigroup.orderedProd_univ_fin_pnat_one x h

private lemma orderedProd_univ_fin_succ {S : Type*} [Semigroup S] (n : ℕ) (hn : 1 < n)
    (x : Fin n → S) (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    Semigroup.orderedProd x Finset.univ h =
      Semigroup.orderedProd (fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩) Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) * x ⟨n - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact Semigroup.orderedProd_univ_fin_succ_right k x h

private structure TupleChoice (S : Type*) where
  len : ℕ
  len_pos : 0 < len
  coeffs : Fin (len + 1) → S
  indices : Fin len → ℕ
  strictMono : StrictMono indices

private def TupleChoice.last {S : Type*} (c : TupleChoice S) : ℕ :=
  c.indices ⟨c.len - 1, Nat.sub_lt c.len_pos Nat.one_pos⟩

private def TupleChoice.first {S : Type*} (c : TupleChoice S) : ℕ :=
  c.indices ⟨0, c.len_pos⟩

private def defaultTupleChoice {S : Type*} (s₀ : S) : TupleChoice S :=
  ⟨1, Nat.zero_lt_one, fun _ ↦ s₀, fun i ↦ i.1, fun _ _ h ↦ h⟩

private def evalChoice {S : Type*} [Semigroup S] (ch : Finset (ℕ → S) → TupleChoice S)
    (F : Finset (ℕ → S)) (f : ℕ → S) : S :=
  Semigroup.combWord (ch F).len (ch F).coeffs (ch F).indices f

private def chainProd {S : Type*} [Semigroup S] (ch : Finset (ℕ → S) → TupleChoice S)
    (s : ℕ) (hs : 0 < s) (G : Fin s → Finset (ℕ → S)) (f : Fin s → (ℕ → S)) : S :=
  Semigroup.orderedProd (fun i : Fin s ↦ evalChoice ch (G i) (f i))
    Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩)

private noncomputable def subNonemptyFinsets {S : Type*}
    (F : Finset (ℕ → S)) : Finset (Finset (ℕ → S)) := by
  classical
  exact F.powerset.filter fun G ↦ G.Nonempty ∧ G ⊂ F

private abbrev ChainPair {S : Type*} (F : Finset (ℕ → S)) (s : ℕ) :=
  {gf : (Fin s → subNonemptyFinsets F) × (Fin s → F) //
    StrictMono (fun i ↦ (gf.1 i).1) ∧ ∀ i, (gf.2 i).1 ∈ (gf.1 i).1}

private noncomputable def chainProdSet {S : Type*} [Semigroup S]
    (prev : Finset (ℕ → S) → TupleChoice S) (F : Finset (ℕ → S)) : Finset (S × ℕ) := by
  classical
  exact (Finset.Icc 1 F.card).attach.biUnion fun ⟨s, hsIcc⟩ ↦
    have hs : 0 < s := (Finset.mem_Icc.mp hsIcc).1
    Finset.univ.image fun c : ChainPair F s ↦
      (chainProd prev s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1),
       (c.1.1 ⟨0, hs⟩).1.card)

private noncomputable def stepChoice {S : Type*} [Semigroup S] (r : Ultrafilter S)
    (hrJ : r ∈ Semigroup.jSetUltrafilters S) (Cstar : ℕ → Set S) (s₀ : S)
    (prev : Finset (ℕ → S) → TupleChoice S) (F : Finset (ℕ → S)) : TupleChoice S := by
  classical
  by_cases hF : F.Nonempty
  · let bound : ℕ := (subNonemptyFinsets F).sup fun G ↦ (prev G).last
    let B : Set S :=
      Cstar F.card ∩ ⋂ yr ∈ chainProdSet prev F, Set.leftPreimageSet yr.1 (Cstar yr.2)
    by_cases hB : B ∈ r
    · have hex := isJSet_exists_combWord_gt_nat
        (Semigroup.mem_jSetUltrafilters_iff.mp hrJ B hB) F hF bound
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    · exact defaultTupleChoice s₀
  · exact defaultTupleChoice s₀

private noncomputable def choiceRec {S : Type*} [Semigroup S] (r : Ultrafilter S)
    (hrJ : r ∈ Semigroup.jSetUltrafilters S) (Cstar : ℕ → Set S) (s₀ : S) :
    Finset (ℕ → S) → TupleChoice S :=
  WellFounded.fix (InvImage.wf Finset.card Nat.lt_wfRel.wf) fun F ih ↦
    stepChoice r hrJ Cstar s₀
      (fun G ↦ if hlt : G.card < F.card then ih G hlt else defaultTupleChoice s₀) F

/-- **Theorem 1.5** (`main.tex` lines 157–178, Phulara 2015 Theorem 3.6): given an arbitrary
semigroup `(S, *)`, an idempotent ultrafilter `r ∈ J(S)`, and a sequence `C : ℕ → Set S` of
members of `r`, there exist `(m, α, τ)` on finite families `F : Finset (ℕ → S)` with
`0 < m F`, `StrictMono (τ F)`, `τ G (m G - 1) < τ F 0` for nonempty `G ⊂ F`, and all ordered
products of `combWord (m (G i)) (α (G i)) (τ (G i)) (f i)` along strictly increasing chains
`G 0 ⊂ ... ⊂ G (n - 1)` belonging to `C (G 0).card`. -/
theorem phulara_noncomm_jSet_central_sets {S : Type*} [Semigroup S] (r : Ultrafilter S)
    (hrJ : r ∈ Semigroup.jSetUltrafilters S)
    (hr_idem : let _ := UltrafilterSemigroup.instSemigroup (S := S); r * r = r)
    (C : ℕ → Set S) (hC : ∀ n : ℕ, C n ∈ r) :
    ∃ (m : Finset (ℕ → S) → ℕ)
      (α : ∀ F : Finset (ℕ → S), Fin (m F + 1) → S)
      (τ : ∀ F : Finset (ℕ → S), Fin (m F) → ℕ),
      (∀ F : Finset (ℕ → S), F.Nonempty →
        ∃ hm : 0 < m F, StrictMono (τ F) ∧
          ∀ G : Finset (ℕ → S), G.Nonempty → G ⊂ F →
            ∃ hmG : 0 < m G,
              τ G ⟨m G - 1, Nat.sub_lt hmG Nat.one_pos⟩ < τ F ⟨0, hm⟩) ∧
      (∀ (n : ℕ) (hn : 0 < n) (G : Fin n → Finset (ℕ → S)) (f : Fin n → (ℕ → S)),
        StrictMono G → (∀ i, (G i).Nonempty) → (∀ i, f i ∈ G i) →
        Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.combWord (m (G i)) (α (G i)) (τ (G i)) (f i))
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) ∈ C (G ⟨0, hn⟩).card) := by
  classical
  obtain ⟨s₀, _⟩ := Ultrafilter.nonempty_of_mem (hC 0)
  let Cstar : ℕ → Set S := fun n ↦ Ultrafilter.betaStar r (C n)
  have hCstar_mem : ∀ n : ℕ, Cstar n ∈ r :=
    fun n ↦ Ultrafilter.betaStar_mem_of_isIdempotentElem hr_idem (hC n)
  have hCstar_sub : ∀ n : ℕ, Cstar n ⊆ C n := fun n ↦ Ultrafilter.betaStar_subset r (C n)
  let choice : Finset (ℕ → S) → TupleChoice S := choiceRec r hrJ Cstar s₀
  have hchoice_eq : ∀ F : Finset (ℕ → S),
      choice F = stepChoice r hrJ Cstar s₀
        (fun G ↦ if _ : G.card < F.card then choice G else defaultTupleChoice s₀) F :=
    fun F ↦ WellFounded.fix_eq (InvImage.wf Finset.card Nat.lt_wfRel.wf) _ F
  have hmain : ∀ k : ℕ,
      (∀ F : Finset (ℕ → S), F.card ≤ k → F.Nonempty →
        ∀ G : Finset (ℕ → S), G.Nonempty → G ⊂ F → (choice G).last < (choice F).first) ∧
      (∀ (n : ℕ) (hn : 0 < n) (G : Fin n → Finset (ℕ → S)) (f : Fin n → (ℕ → S)),
        StrictMono G → (∀ i, (G i).Nonempty) →
        (G ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card ≤ k → (∀ i, f i ∈ G i) →
        chainProd choice n hn G f ∈ Cstar (G ⟨0, hn⟩).card) := by
    intro k
    refine Nat.strong_induction_on k fun k ih ↦ ?_
    let prevF : Finset (ℕ → S) → Finset (ℕ → S) → TupleChoice S := fun F G ↦
      if _ : G.card < F.card then choice G else defaultTupleChoice s₀
    have hstep_props : ∀ F : Finset (ℕ → S), F.card = k → F.Nonempty →
        (∀ G ∈ subNonemptyFinsets F, (choice G).last < (choice F).first) ∧
        (∀ f ∈ F, evalChoice choice F f ∈ Cstar F.card ∩
          ⋂ yr ∈ chainProdSet (prevF F) F, Set.leftPreimageSet yr.1 (Cstar yr.2)) := by
      intro F hFcard hFne
      let bound : ℕ := (subNonemptyFinsets F).sup fun G ↦ (prevF F G).last
      let B : Set S :=
        Cstar F.card ∩ ⋂ yr ∈ chainProdSet (prevF F) F, Set.leftPreimageSet yr.1 (Cstar yr.2)
      have hB_mem : B ∈ r := by
        refine Filter.inter_mem (hCstar_mem F.card)
          ((Filter.biInter_finset_mem (chainProdSet (prevF F) F)).mpr ?_)
        intro yr hyr; unfold chainProdSet at hyr
        obtain ⟨⟨s, hsIcc⟩, _, hyr'⟩ := Finset.mem_biUnion.mp hyr
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hyr'
        have hs : 0 < s := (Finset.mem_Icc.mp hsIcc).1
        have hsub_props : ∀ i : Fin s, (c.1.1 i).1.Nonempty ∧ (c.1.1 i).1 ⊂ F := fun i ↦ by
          have hi := (c.1.1 i).2; unfold subNonemptyFinsets at hi; exact (Finset.mem_filter.mp hi).2
        have hltF : ∀ i : Fin s, (c.1.1 i).1.card < F.card :=
          fun i ↦ Finset.card_lt_card (hsub_props i).2
        have hprev_eq : ∀ i : Fin s, prevF F (c.1.1 i).1 = choice (c.1.1 i).1 :=
          fun i ↦ dite_eq_left (hltF i)
        have hlast_lt : (c.1.1 ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩).1.card < k :=
          hFcard ▸ hltF ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
        have hIH2 := (ih _ hlast_lt).2 s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1)
          c.2.1 (fun i ↦ (hsub_props i).1) le_rfl c.2.2
        have hprod_eq :
            chainProd (prevF F) s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1) =
            chainProd choice s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1) :=
          Semigroup.orderedProd_congr rfl fun i _ ↦ by
            dsimp only [evalChoice]; rw [hprev_eq i]
        rw [hprod_eq]; exact Ultrafilter.leftPreimageSet_betaStar_mem hr_idem hIH2
      have hBJ : Semigroup.IsJSet B := Semigroup.mem_jSetUltrafilters_iff.mp hrJ B hB_mem
      have hex := isJSet_exists_combWord_gt_nat hBJ F hFne bound
      have hchoice_unfold : choice F =
          ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
            hex.choose_spec.choose_spec.choose_spec.choose,
            hex.choose_spec.choose_spec.choose_spec.choose_spec.1⟩ := by
        rw [hchoice_eq F]; dsimp only [stepChoice]; rw [dite_eq_left hFne, dite_eq_left hB_mem]
      refine ⟨fun G hGsub ↦ ?_, fun f hfF ↦ ?_⟩
      · have hGsub' := hGsub; unfold subNonemptyFinsets at hGsub'
        have hprevG : prevF F G = choice G :=
          dite_eq_left (Finset.card_lt_card (Finset.mem_filter.mp hGsub').2.2)
        have hle_sup : (choice G).last ≤ bound :=
          hprevG ▸ Finset.le_sup (f := fun H ↦ (prevF F H).last) hGsub
        have hlt_bound :=
          lt_of_le_of_lt hle_sup hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        dsimp only [TupleChoice.first]; rw [hchoice_unfold]; exact hlt_bound
      · dsimp only [evalChoice]; rw [hchoice_unfold]
        exact hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2 f hfF
    refine ⟨fun F hFle hFne G hGne hGF ↦ ?_, fun n hn G f hGmono hGne hGle hfG ↦ ?_⟩
    · by_cases hFlt : F.card < k
      · exact (ih F.card hFlt).1 F le_rfl hFne G hGne hGF
      · have hFcard : F.card = k := by omega
        have hGsub : G ∈ subNonemptyFinsets F := by
          unfold subNonemptyFinsets
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hGF.subset, hGne, hGF⟩
        exact (hstep_props F hFcard hFne).1 G hGsub
    · let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      by_cases hlast_lt : (G ilast).card < k
      · exact (ih (G ilast).card hlast_lt).2 n hn G f hGmono hGne le_rfl hfG
      · have hFcard : (G ilast).card = k := by dsimp only [ilast] at hlast_lt ⊢; omega
        let F := G ilast
        by_cases hn1 : n = 1
        · have h0 : (⟨0, hn⟩ : Fin n) = ilast := Fin.ext (by simp [ilast, hn1])
          have hmemB := (hstep_props F hFcard (hGne ilast)).2 (f ilast) (hfG ilast)
          dsimp only [chainProd]
          rw [orderedProd_univ_fin_one n hn1, h0]; exact hmemB.1
        · have hn_gt : 1 < n := by omega
          let s := n - 1; have hs : 0 < s := by omega
          have hs_le : s ≤ F.card := by
            have hcard_mono : StrictMono (fun i : Fin n ↦ (G i).card) :=
              fun i j hij ↦ Finset.card_lt_card (hGmono hij)
            have hle_idx : ∀ (m : ℕ) (hm : m < n), m ≤ (G ⟨m, hm⟩).card := by
              intro m; induction m with
              | zero => intro _; exact Nat.zero_le _
              | succ m ihm =>
                intro hm
                exact Nat.succ_le_of_lt (lt_of_le_of_lt (ihm (by omega))
                  (hcard_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
            have hle_card : n - 1 ≤ (G ilast).card := hle_idx (n - 1) (Nat.sub_lt hn Nat.one_pos)
            dsimp [s, F] at *; omega
          have hGi_sub : ∀ i : Fin s, G ⟨i.1, by omega⟩ ∈ subNonemptyFinsets F := fun i ↦ by
            have hssub : G ⟨i.1, by omega⟩ ⊂ F := hGmono (by simp only [Fin.lt_def, ilast]; omega)
            unfold subNonemptyFinsets
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hssub.subset, hGne _, hssub⟩
          have hGi_sub_sset : ∀ i : Fin s, G ⟨i.1, by omega⟩ ⊂ F := fun i ↦ by
            have hi := hGi_sub i; unfold subNonemptyFinsets at hi
            exact (Finset.mem_filter.mp hi).2.2
          let c : ChainPair F s :=
            ⟨(fun i ↦ ⟨G ⟨i.1, by omega⟩, hGi_sub i⟩,
              fun i ↦ ⟨f ⟨i.1, by omega⟩, (hGi_sub_sset i).subset (hfG _)⟩),
             fun i j hij ↦ hGmono (by simp only [Fin.lt_def] at hij ⊢; exact hij), fun i ↦ hfG _⟩
          have hyr_mem :
              (chainProd (prevF F) s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1),
               (G ⟨0, hn⟩).card) ∈ chainProdSet (prevF F) F := by
            unfold chainProdSet
            exact Finset.mem_biUnion.mpr ⟨⟨s, Finset.mem_Icc.mpr ⟨hs, hs_le⟩⟩,
              Finset.mem_attach _ _, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩
          have hmemB := (hstep_props F hFcard (hGne ilast)).2 (f ilast) (hfG ilast)
          have hleft := Set.mem_iInter₂.mp hmemB.2 _ hyr_mem
          rw [Set.mem_leftPreimageSet_iff] at hleft
          have hprev_eq : ∀ i : Fin s, prevF F (c.1.1 i).1 = choice (G ⟨i.1, by omega⟩) :=
            fun i ↦ dite_eq_left (Finset.card_lt_card (hGi_sub_sset i))
          have hprod_split :
              chainProd choice n hn G f =
                chainProd (prevF F) s hs (fun i ↦ (c.1.1 i).1) (fun i ↦ (c.1.2 i).1) *
                  evalChoice choice F (f ilast) := by
            dsimp only [chainProd]; rw [orderedProd_univ_fin_succ n hn_gt]; congr 1
            refine Semigroup.orderedProd_congr rfl fun i _ ↦ ?_
            dsimp only [evalChoice]; rw [hprev_eq i]
          rw [hprod_split]; exact hleft
  refine ⟨fun F ↦ (choice F).len, fun F ↦ (choice F).coeffs, fun F ↦ (choice F).indices,
    fun F hFne ↦ ⟨(choice F).len_pos, (choice F).strictMono,
      fun G hGne hGF ↦ ⟨(choice G).len_pos, (hmain F.card).1 F le_rfl hFne G hGne hGF⟩⟩,
    fun n hn G f hGmono hGne hfG ↦ hCstar_sub _
      ((hmain (G ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card).2 n hn G f hGmono hGne le_rfl hfG)⟩

/-- Non-vacuity witness for `phulara_noncomm_jSet_central_sets` on `Multiplicative ℕ+`, showing
that `Semigroup.exists_idempotent_jSet_Ici_three_pnat_add` yields an idempotent `r ∈ J(S)`
containing the nontrivial shrinking tail sets `{x : Multiplicative ℕ+ | n + 3 ≤ (x.toAdd : ℕ)}`
and realizing the full Phulara chain-product conclusion. -/
theorem exists_phulara_noncomm_jSet_witness :
    ∃ (r : Ultrafilter (Multiplicative ℕ+)),
      r ∈ Semigroup.jSetUltrafilters (Multiplicative ℕ+) ∧
      (let _ := UltrafilterSemigroup.instSemigroup (S := Multiplicative ℕ+); r * r = r) ∧
      (∀ n : ℕ, { x : Multiplicative ℕ+ | n + 3 ≤ (x.toAdd : ℕ) } ∈ r ∧
        { x : Multiplicative ℕ+ | n + 3 ≤ (x.toAdd : ℕ) } ≠ Set.univ) ∧
      ∃ (m : Finset (ℕ → Multiplicative ℕ+) → ℕ)
        (α : ∀ F : Finset (ℕ → Multiplicative ℕ+), Fin (m F + 1) → Multiplicative ℕ+)
        (τ : ∀ F : Finset (ℕ → Multiplicative ℕ+), Fin (m F) → ℕ),
        (∀ F : Finset (ℕ → Multiplicative ℕ+), F.Nonempty →
          ∃ hm : 0 < m F, StrictMono (τ F) ∧
            ∀ G : Finset (ℕ → Multiplicative ℕ+), G.Nonempty → G ⊂ F →
              ∃ hmG : 0 < m G,
                τ G ⟨m G - 1, Nat.sub_lt hmG Nat.one_pos⟩ < τ F ⟨0, hm⟩) ∧
        (∀ (n : ℕ) (hn : 0 < n) (G : Fin n → Finset (ℕ → Multiplicative ℕ+))
          (f : Fin n → (ℕ → Multiplicative ℕ+)),
          StrictMono G → (∀ i, (G i).Nonempty) → (∀ i, f i ∈ G i) →
          Semigroup.orderedProd (fun i : Fin n ↦
            Semigroup.combWord (m (G i)) (α (G i)) (τ (G i)) (f i))
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) ∈
              { x : Multiplicative ℕ+ | (G ⟨0, hn⟩).card + 3 ≤ (x.toAdd : ℕ) }) := by
  obtain ⟨r, hrJ, hr_idem, _⟩ := Semigroup.exists_idempotent_jSet_Ici_three_pnat_add
  let C : ℕ → Set (Multiplicative ℕ+) := fun n ↦ { x | n + 3 ≤ (x.toAdd : ℕ) }
  have hC : ∀ n : ℕ, C n ∈ r := fun n ↦ by
    by_contra hnot
    have hcomp : (C n)ᶜ ∈ r := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    have hfin : (C n)ᶜ.Finite := by
      have hinj : Function.Injective (fun x : Multiplicative ℕ+ ↦ (x.toAdd : ℕ)) :=
        fun x y hxy ↦ Multiplicative.toAdd.injective (PNat.coe_injective hxy)
      have hset : (C n)ᶜ = (fun x : Multiplicative ℕ+ ↦ (x.toAdd : ℕ)) ⁻¹' {i : ℕ | i < n + 3} := by
        ext x; simp [C]
      rw [hset]; exact (Set.finite_lt_nat (n + 3)).preimage hinj.injOn
    obtain ⟨x₀, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hcomp
    have hmul : x₀ * x₀ = x₀ := Ultrafilter.pure_injective (by
      simpa only [Ultrafilter.pure_mul_pure] using hr_idem.eq)
    have hadd : (x₀.toAdd : ℕ) + (x₀.toAdd : ℕ) = (x₀.toAdd : ℕ) := by
      have := congrArg (fun z : Multiplicative ℕ+ ↦ (z.toAdd : ℕ)) hmul
      simp [toAdd_mul, PNat.add_coe] at this
    have hpos : 0 < (x₀.toAdd : ℕ) := x₀.toAdd.pos
    omega
  have hne_univ : ∀ n : ℕ, C n ≠ Set.univ := fun n heq ↦ by
    have hmem : Multiplicative.ofAdd (1 : ℕ+) ∈ C n := by rw [heq]; trivial
    change n + 3 ≤ ((1 : ℕ+) : ℕ) at hmem; simp at hmem
  obtain ⟨m, α, τ, h1, h2⟩ := phulara_noncomm_jSet_central_sets r hrJ hr_idem.eq C hC
  exact ⟨r, hrJ, hr_idem.eq, fun n ↦ ⟨hC n, hne_univ n⟩, m, α, τ, h1, h2⟩

end PhularaNoncommJSet

end Papers.arxiv_2207_01247
