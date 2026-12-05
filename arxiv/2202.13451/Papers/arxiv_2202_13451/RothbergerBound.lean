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

public import PaperLib.SetTheory.Cardinal.ContinuumInvariants

import Papers.arxiv_2202_13451.SplittingBound

/-!
# Jardón's Rothberger-Gap Lower Bound for Free-Product Partition Numbers

This module formalizes Mario Jardón Santos's infinite-partition dichotomy lemma and Rothberger-gap
lower bound for the partition number of a binary free product of Boolean algebras
(`\label{caso_infinito}` and `\label{cota_b}` in `main.tex`),
together with an intended-domain joint non-vacuity witness on $\mathcal{P}(\omega)/\mathrm{fin}$:

1. **Countable centered coordinate sequence (`\label{caso_infinito}`)**: in any infinite indexed
   partition `{FreeProduct.rect (a α) (b α) | α : I}` of `FreeProduct A B` with nonzero coordinates,
   there exists an injective sequence `α : ℕ → I` such that either `range (a ∘ α)` is centered in
   `A` or `range (b ∘ α)` is centered in `B`. The proof uses finite maximal centered extensions and
   pigeonhole over infinite fibers, valid at every infinite cardinality `#I` without regularity.
2. **Jardón's Rothberger-gap lower bound (`\label{cota_b}`)**: whenever `ℵ₁ ≤ partitionNumber A`
   and `ℵ₁ ≤ partitionNumber B`, `min (rothbergerGapNumber A) (rothbergerGapNumber B) ≤
   partitionNumber (FreeProduct A B)`. When the countable centered sequence lies on the left, the
   right coordinates form a countably infinite disjoint family `𝒜`, and any unseparated index set
   `E` gives a Rothberger gap `(𝒜, b '' E)` once guarded for `(b '' E).Nonempty` versus `E = ∅`;
   when the sequence lies on the right, swapping factors via `FreeProduct.comm` reduces to the left
   case.
3. **Intended-domain joint non-vacuity witness**:
   `pomegaFin_freeProduct_rothbergerGap_bound_witness` verifies on
   `B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathrm{fin}$)
   that `ℵ₁ ≤ partitionNumber B`, `HasRothbergerGap B`, `rothbergerGapNumber B =
   Cardinal.boundingNumber`, and `Cardinal.boundingNumber ≤ partitionNumber (FreeProduct B B)`.

## Main declarations

- `BooleanAlgebra.exists_countable_centered_of_indexed_rect_partition`: countable centered
  coordinate sequence extracted from an infinite indexed rectangle partition of `FreeProduct A B`.
- `BooleanAlgebra.jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound`: Jardón's
  Rothberger-gap lower bound `min (rothbergerGapNumber A) (rothbergerGapNumber B) ≤
  partitionNumber (FreeProduct A B)` under `ℵ₁ ≤ partitionNumber A` and `ℵ₁ ≤ partitionNumber B`.
- `BooleanAlgebra.pomegaFin_freeProduct_rothbergerGap_bound_witness`: intended-domain joint
  non-vacuity witness on `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`.

## Source correspondence

- `main.tex` (Section 2, lines 133–166):
  - `\label{caso_infinito}` (lines 133–153):
    `BooleanAlgebra.exists_countable_centered_of_indexed_rect_partition`.
  - `\label{cota_b}` (lines 156–165):
    `BooleanAlgebra.jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound`.

## Formalization notes

Note two minor details in the informal proofs in `main.tex`:
- In the proof of `\label{caso_infinito}` (lines 143–151), there are minor index-letter typos
  (`n_0` for `k_0`, `k` for `n`, and `H_k^i` / `H_{k-1}` for `H_n^i` / `H_{n-1}`), and the
  pigeonhole step uses finite coverings of an infinite set directly without requiring regularity of
  `#I`.
- In the proof of `\label{cota_b}` (line 163), the informal argument applies `< \mathfrak{b}(B)` to
  `E` directly; because `BooleanAlgebra.IsRothbergerGap` requires the right side `ℬ` to be
  nonempty (see `Papers/arxiv_2202_13451/Preliminaries.lean`), the formalization handles
  `(b '' E).Nonempty` via `rothbergerGapNumber_le_of_isRothbergerGap` and `E = ∅` by testing `𝒜`
  directly.
-/

@[expose] public section

universe u

open scoped Cardinal

namespace Papers.arxiv_2202_13451

namespace BooleanAlgebra

open _root_.BooleanAlgebra

/-! ### Countable centered sequence from an indexed rectangle partition -/

section InfiniteRectangleDichotomy

private lemma exists_maximal_centered_finset {A I : Type u} [BooleanAlgebra A]
    {a : I → A} (hne : ∀ α : I, a α ≠ ⊥)
    (hno : ¬ ∃ α : ℕ → I, Function.Injective α ∧
      IsCenteredFamily (Set.range fun n ↦ a (α n)))
    (β₀ : I) :
    ∃ E : Finset I, β₀ ∈ E ∧ IsCenteredFamily (a '' (E : Set I)) ∧
      ∀ γ : I, γ ∉ E → ¬ IsCenteredFamily (a '' insert γ (E : Set I)) := by
  classical
  have hcent_fin : ∀ E : Set I, IsCenteredFamily (a '' E) → E.Finite := by
    intro E hE_cent
    by_contra hE_inf
    rw [Set.not_finite] at hE_inf
    let f : ℕ ↪ E := hE_inf.natEmbedding
    let seq : ℕ → I := fun n ↦ (f n).1
    have hseq_inj : Function.Injective seq := Subtype.val_injective.comp f.injective
    have hseq_sub : (Set.range fun n ↦ a (seq n)) ⊆ a '' E := by
      rintro _ ⟨n, rfl⟩
      exact ⟨seq n, (f n).2, rfl⟩
    exact hno ⟨seq, hseq_inj, hE_cent.mono hseq_sub⟩
  let Coll : Set (Set I) := {T : Set I | β₀ ∈ T ∧ IsCenteredFamily (a '' T)}
  have hchain : ∀ c ⊆ Coll, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Coll, ∀ s ∈ c, s ⊆ ub := by
    rintro c hcColl hc ⟨T₀, hT₀⟩
    refine ⟨⋃₀ c, ⟨Set.mem_sUnion_of_mem (hcColl hT₀).1 hT₀, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rw [isCenteredFamily_iff]
    refine ⟨?_, fun G hGU hGn ↦ ?_⟩
    · rintro ⟨γ, -, hbot⟩
      exact hne γ hbot
    · have hexT : ∀ G₀ : Finset A,
          (G₀ : Set A) ⊆ a '' ⋃₀ c → ∃ T ∈ c, (G₀ : Set A) ⊆ a '' T := by
        intro G₀ hG₀U
        induction G₀ using Finset.induction_on with
        | empty => exact ⟨T₀, hT₀, by simp⟩
        | @insert x G' _ ih =>
          have hG'U : (G' : Set A) ⊆ a '' ⋃₀ c := fun y hy ↦ hG₀U (by simp [hy])
          obtain ⟨T₁, hT₁c, hG'T₁⟩ := ih hG'U
          obtain ⟨γ, ⟨T₂, hT₂c, hγT₂⟩, rfl⟩ :=
            hG₀U (Finset.mem_coe.mpr (Finset.mem_insert_self x G'))
          rcases hc.total hT₁c hT₂c with h12 | h21
          · refine ⟨T₂, hT₂c, ?_⟩
            intro y hy
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyG'
            · exact ⟨γ, hγT₂, rfl⟩
            · exact Set.image_mono h12 (hG'T₁ hyG')
          · refine ⟨T₁, hT₁c, ?_⟩
            intro y hy
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyG'
            · exact ⟨γ, h21 hγT₂, rfl⟩
            · exact hG'T₁ hyG'
      obtain ⟨T, hTc, hGT⟩ := hexT G hGU
      exact ((isCenteredFamily_iff _).mp (hcColl hTc).2).2 G hGT hGn
  have hsingle : ({β₀} : Set I) ∈ Coll := by
    refine ⟨Set.mem_singleton β₀, ?_⟩
    rw [isCenteredFamily_iff]
    refine ⟨?_, fun G hG hGn ↦ ?_⟩
    · rintro ⟨γ, -, hbot⟩
      exact hne γ hbot
    · obtain ⟨x₀, hx₀⟩ := hGn
      obtain ⟨γ₀, hγ₀, hx₀_eq⟩ := hG (Finset.mem_coe.mpr hx₀)
      rw [Set.mem_singleton_iff] at hγ₀
      rw [hγ₀] at hx₀_eq
      have heq : G.inf id = a β₀ := by
        refine le_antisymm (hx₀_eq ▸ Finset.inf_le hx₀) (Finset.le_inf fun x hx ↦ ?_)
        obtain ⟨γ, hγ, rfl⟩ := hG (Finset.mem_coe.mpr hx)
        rw [Set.mem_singleton_iff] at hγ
        rw [hγ]
        exact le_rfl
      rw [heq]
      exact hne β₀
  obtain ⟨M, -, hMmax⟩ := zorn_subset_nonempty Coll hchain {β₀} hsingle
  have hM_fin : M.Finite := hcent_fin M hMmax.prop.2
  refine ⟨hM_fin.toFinset, hM_fin.mem_toFinset.mpr hMmax.prop.1, ?_, fun γ hγ hcent ↦ ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hMmax.prop.2
  · have hcent_M : IsCenteredFamily (a '' insert γ M) := by
      simpa only [Set.Finite.coe_toFinset] using hcent
    have hins_eq : insert γ M = M :=
      (hMmax.eq_of_le ⟨Set.mem_insert_of_mem γ hMmax.prop.1, hcent_M⟩
        (Set.subset_insert γ M)).symm
    exact hγ (hM_fin.mem_toFinset.mpr (hins_eq ▸ Set.mem_insert γ M))

private lemma finset_sup_eq_top_of_maximal_centered {A B I : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B]
    {a : I → A} {b : I → B}
    (hne : ∀ α : I, a α ≠ ⊥)
    (hcover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (a α) (b α)))
    {E : Finset I} (hE_ne : E.Nonempty)
    (hE_cent : IsCenteredFamily (a '' (E : Set I)))
    (hE_max : ∀ γ : I, γ ∉ E → ¬ IsCenteredFamily (a '' insert γ (E : Set I))) :
    E.sup b = ⊤ := by
  classical
  have hinf_ne : E.inf a ≠ ⊥ := by
    let G : Finset A := E.image a
    have hGE : (G : Set A) ⊆ a '' (E : Set I) := by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨α, Finset.mem_coe.mpr hα, rfl⟩
    have hG_ne : G.Nonempty := hE_ne.image a
    have hG_inf : G.inf id = E.inf a := by
      change (E.image a).inf id = E.inf a
      rw [Finset.inf_image]
      rfl
    exact hG_inf ▸ ((isCenteredFamily_iff _).mp hE_cent).2 G hGE hG_ne
  have hdisj_out : ∀ γ : I, γ ∉ E → Disjoint (E.inf a) (a γ) := by
    intro γ hγ
    have hnot := hE_max γ hγ
    rw [isCenteredFamily_iff] at hnot
    push Not at hnot
    have hbot_nmem : (⊥ : A) ∉ a '' insert γ (E : Set I) := by
      rintro ⟨α, -, hbot⟩
      exact hne α hbot
    obtain ⟨G, hG_sub, _, hG_bot⟩ := hnot hbot_nmem
    have hle_bot : (insert γ E).inf a ≤ ⊥ := by
      refine (Finset.le_inf fun x hx ↦ ?_).trans hG_bot.le
      obtain ⟨α, hα, rfl⟩ := hG_sub (Finset.mem_coe.mpr hx)
      rw [← Finset.coe_insert] at hα
      exact Finset.inf_le (f := a) (Finset.mem_coe.mp hα)
    rw [Finset.inf_insert, inf_comm] at hle_bot
    exact disjoint_iff.mpr (le_bot_iff.mp hle_bot)
  by_contra htop
  have hcb_ne : (E.sup b)ᶜ ≠ ⊥ := mt compl_eq_bot.mp htop
  have hrect_ne : FreeProduct.rect (E.inf a) (E.sup b)ᶜ ≠ ⊥ :=
    FreeProduct.rect_ne_bot_iff.mpr ⟨hinf_ne, hcb_ne⟩
  obtain ⟨γ, hγ⟩ := hcover (FreeProduct.rect (E.inf a) (E.sup b)ᶜ) hrect_ne
  rw [FreeProduct.disjoint_rect_iff, not_or] at hγ
  by_cases hγE : γ ∈ E
  · exact hγ.2 (disjoint_compl_left.mono_right (Finset.le_sup hγE))
  · exact hγ.1 (hdisj_out γ hγE)

/-- **Infinite rectangle partition dichotomy** (`\label{caso_infinito}`): given an infinite
indexed family of pairwise disjoint nonzero rectangles `FreeProduct.rect (a α) (b α)` covering every
nonzero element of `FreeProduct A B`, there exists an injective sequence `α : ℕ → I` such that
either `Set.range fun n ↦ a (α n)` is centered in `A` or `Set.range fun n ↦ b (α n)` is centered
in `B`. -/
theorem exists_countable_centered_of_indexed_rect_partition
    {A B I : Type u} [BooleanAlgebra A] [BooleanAlgebra B] [Infinite I]
    {a : I → A} {b : I → B}
    (hne : ∀ α : I, a α ≠ ⊥ ∧ b α ≠ ⊥)
    (hdisj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (a α) (b α)) (FreeProduct.rect (a β) (b β)))
    (hcover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (a α) (b α))) :
    ∃ α : ℕ → I, Function.Injective α ∧
      (IsCenteredFamily (Set.range fun n ↦ a (α n)) ∨
        IsCenteredFamily (Set.range fun n ↦ b (α n))) := by
  classical
  by_cases hleft : ∃ α : ℕ → I, Function.Injective α ∧
      IsCenteredFamily (Set.range fun n ↦ a (α n))
  · obtain ⟨α, hα_inj, hα_cent⟩ := hleft
    exact ⟨α, hα_inj, Or.inl hα_cent⟩
  · have hmax_cent : ∀ β₀ : I, ∃ E : Finset I,
        β₀ ∈ E ∧ IsCenteredFamily (a '' (E : Set I)) ∧
          ∀ γ : I, γ ∉ E → ¬ IsCenteredFamily (a '' insert γ (E : Set I)) :=
      exists_maximal_centered_finset (fun α ↦ (hne α).1) hleft
    have hmax_sup : ∀ E : Finset I, E.Nonempty → IsCenteredFamily (a '' (E : Set I)) →
        (∀ γ : I, γ ∉ E → ¬ IsCenteredFamily (a '' insert γ (E : Set I))) →
        E.sup b = ⊤ :=
      fun _ hE_ne hE_cent hE_max ↦
        finset_sup_eq_top_of_maximal_centered (fun α ↦ (hne α).1) hcover hE_ne hE_cent hE_max
    obtain ⟨ι₀⟩ := (inferInstance : Nonempty I)
    have hB_nontriv : Nontrivial B := nontrivial_of_ne (b ι₀) ⊥ (hne ι₀).2
    let prodB : List I → B := fun l ↦ l.foldr (fun α x ↦ b α ⊓ x) ⊤
    let Hset : B → Set I := fun y ↦ {γ : I | ¬ Disjoint (b γ) y}
    let State := {l : List I // l.Nodup ∧ prodB l ≠ ⊥ ∧ (Hset (prodB l)).Infinite}
    have hprod_nil : prodB [] = ⊤ := rfl
    have hH_nil : Hset (prodB []) = Set.univ := by
      ext γ
      simp only [Hset, hprod_nil, disjoint_top, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hne γ).2
    let init : State :=
      ⟨[], List.nodup_nil, hprod_nil.symm ▸ top_ne_bot, hH_nil.symm ▸ Set.infinite_univ⟩
    have hprod_le : ∀ (xs : List I) (x : I), x ∈ xs → prodB xs ≤ b x := by
      intro xs
      induction xs with
      | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
      | cons hd tl ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_tl
        · exact inf_le_left
        · exact inf_le_right.trans (ih x hx_tl)
    have hstep : ∀ st : State, ∃ α : I, α ∉ st.1 ∧
        b α ⊓ prodB st.1 ≠ ⊥ ∧ (Hset (b α ⊓ prodB st.1)).Infinite := by
      intro ⟨l, _, _, hl_inf⟩
      have hdiff_inf : (Hset (prodB l) \ (l.toFinset : Set I)).Infinite :=
        hl_inf.sdiff (Finset.finite_toSet l.toFinset)
      obtain ⟨β₀, hβ₀_H, hβ₀_not_fin⟩ := hdiff_inf.nonempty
      have hβ₀_not_l : β₀ ∉ l := fun hmem ↦ hβ₀_not_fin (List.mem_toFinset.mpr hmem)
      obtain ⟨E, hβ₀E, hE_cent, hE_max⟩ := hmax_cent β₀
      have hE_sup : E.sup b = ⊤ := hmax_sup E ⟨β₀, hβ₀E⟩ hE_cent hE_max
      have hH_sub : Hset (prodB l) ⊆ ⋃ α ∈ (E : Set I), Hset (b α ⊓ prodB l) := by
        intro γ hγ
        by_contra hno_cov
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, not_exists, not_and] at hno_cov
        have hdisj_all : ∀ α ∈ E, Disjoint (b γ) (b α ⊓ prodB l) := fun α hα ↦ by
          by_contra hnd
          exact hno_cov α hα hnd
        have hbot : b γ ⊓ prodB l = ⊥ := by
          calc
            b γ ⊓ prodB l = (b γ ⊓ prodB l) ⊓ ⊤ := (inf_top_eq _).symm
            _ = (b γ ⊓ prodB l) ⊓ E.sup b := by rw [hE_sup]
            _ = E.sup fun α ↦ (b γ ⊓ prodB l) ⊓ b α := Finset.sup_inf_distrib_left E b _
            _ = ⊥ := le_bot_iff.mp (Finset.sup_le fun α hα ↦ by
              have hd := disjoint_iff.mp (hdisj_all α hα)
              calc
                (b γ ⊓ prodB l) ⊓ b α = b γ ⊓ (b α ⊓ prodB l) := by ac_rfl
                _ = ⊥ := hd
                _ ≤ ⊥ := le_rfl)
        exact hγ (disjoint_iff.mpr hbot)
      have hex_α : ∃ α ∈ E, (Hset (b α ⊓ prodB l)).Infinite := by
        by_contra hall_fin
        push Not at hall_fin
        have hfin_uni : (⋃ α ∈ (E : Set I), Hset (b α ⊓ prodB l)).Finite :=
          E.finite_toSet.biUnion fun α hα ↦ hall_fin α (Finset.mem_coe.mp hα)
        exact hl_inf (hfin_uni.subset hH_sub)
      obtain ⟨α, hαE, hα_inf⟩ := hex_α
      have hα_ne : b α ⊓ prodB l ≠ ⊥ := by
        obtain ⟨γ, hγ⟩ := hα_inf.nonempty
        intro hbot
        apply hγ
        rw [hbot]
        exact disjoint_bot_right
      have hα_not_l : α ∉ l := by
        intro hmem
        have hne_αβ : α ≠ β₀ := fun heq ↦ hβ₀_not_l (heq ▸ hmem)
        have hna : ¬ Disjoint (a α) (a β₀) := by
          have hG_sub : (({a α, a β₀} : Finset A) : Set A) ⊆ a '' (E : Set I) := by
            intro x hx
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact ⟨α, Finset.mem_coe.mpr hαE, rfl⟩
            · exact ⟨β₀, Finset.mem_coe.mpr hβ₀E, rfl⟩
          have hG_ne : ({a α, a β₀} : Finset A).Nonempty := ⟨a α, Finset.mem_insert_self _ _⟩
          have hinf_ne := ((isCenteredFamily_iff _).mp hE_cent).2 {a α, a β₀} hG_sub hG_ne
          rw [Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq] at hinf_ne
          exact fun hd ↦ hinf_ne (disjoint_iff.mp hd)
        have hdb : Disjoint (b α) (b β₀) :=
          (FreeProduct.disjoint_rect_iff.mp (hdisj hne_αβ)).resolve_left hna
        exact hβ₀_H (hdb.mono_left (hprod_le l α hmem)).symm
      exact ⟨α, hα_not_l, hα_ne, hα_inf⟩
    choose nextAlpha hnext_not_mem hnext_ne hnext_inf using hstep
    let nextSt : State → State := fun st ↦
      ⟨nextAlpha st :: st.1, List.nodup_cons.mpr ⟨hnext_not_mem st, st.2.1⟩,
        hnext_ne st, hnext_inf st⟩
    let states : ℕ → State := fun n ↦ Nat.rec init (fun _ st ↦ nextSt st) n
    let seq : ℕ → I := fun n ↦ nextAlpha (states n)
    have hmem_succ : ∀ k : ℕ, seq k ∈ (states (k + 1)).1 := fun k ↦ List.mem_cons_self
    have hmem_mono : ∀ {k n : ℕ}, k ≤ n → ∀ x ∈ (states k).1, x ∈ (states n).1 := by
      intro k n hkn
      induction hkn with
      | refl => exact fun _ hx ↦ hx
      | @step m _ ih => exact fun x hx ↦ List.mem_cons_of_mem _ (ih x hx)
    have hseq_lt : ∀ {m n : ℕ}, m < n → seq m ≠ seq n := fun {m _} hmn heq ↦
      hnext_not_mem (states _) (heq ▸ hmem_mono hmn (seq m) (hmem_succ m))
    have hseq_inj : Function.Injective seq := by
      intro m n heq
      by_contra hne_mn
      rcases lt_or_gt_of_ne hne_mn with hlt | hgt
      · exact hseq_lt hlt heq
      · exact hseq_lt hgt heq.symm
    have hseq_cent : IsCenteredFamily (Set.range fun n ↦ b (seq n)) := by
      rw [isCenteredFamily_iff]
      refine ⟨?_, fun G hG _ ↦ ?_⟩
      · rintro ⟨n, hn⟩
        exact (hne (seq n)).2 hn
      · have hbound : ∀ F : Finset B, (F : Set B) ⊆ (Set.range fun n ↦ b (seq n)) →
            ∃ N : ℕ, ∀ x ∈ F, ∃ k ≤ N, b (seq k) = x := by
          intro F hF
          induction F using Finset.induction_on with
          | empty => exact ⟨0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
          | @insert x s _ ih =>
            obtain ⟨k₀, hk₀⟩ := hF (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
            obtain ⟨N, hN⟩ := ih (fun y hy ↦ hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy)))
            refine ⟨max k₀ N, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact ⟨k₀, le_max_left _ _, hk₀⟩
            · obtain ⟨k, hkN, hky⟩ := hN y hys
              exact ⟨k, hkN.trans (le_max_right _ _), hky⟩
        obtain ⟨N, hN⟩ := hbound G hG
        have hle_inf : prodB (states (N + 1)).1 ≤ G.inf id := Finset.le_inf fun x hx ↦ by
          obtain ⟨k, hkN, rfl⟩ := hN x hx
          exact hprod_le (states (N + 1)).1 (seq k)
            (hmem_mono (Nat.succ_le_succ hkN) (seq k) (hmem_succ k))
        intro hbot
        rw [hbot, le_bot_iff] at hle_inf
        exact (states (N + 1)).2.2.1 hle_inf
    exact ⟨seq, hseq_inj, Or.inr hseq_cent⟩

end InfiniteRectangleDichotomy

/-! ### Jardón's Rothberger-gap lower bound (`cota_b`) -/

section RothbergerLowerBound

private lemma aleph0_lt_pseudointersectionNumber_of_aleph_one_le_partitionNumber
    {B : Type u} [BooleanAlgebra B] (hB : ℵ₁ ≤ partitionNumber B) :
    ℵ₀ < pseudointersectionNumber B := by
  have hB_inf : Infinite B := infinite_of_aleph_one_le_partitionNumber hB
  refine lt_of_le_of_ne aleph0_le_pseudointersectionNumber ?_
  intro heq
  have hpart := partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr heq.symm
  exact (Cardinal.aleph0_lt_aleph_one.trans_le hB).ne' hpart

private lemma false_of_indexed_rect_partition_left_centered
    {A B I : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (hA : ℵ₁ ≤ partitionNumber A) (hB : ℵ₁ ≤ partitionNumber B)
    {a : I → A} {b : I → B}
    (hne : ∀ α : I, a α ≠ ⊥ ∧ b α ≠ ⊥)
    (hdisj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (a α) (b α)) (FreeProduct.rect (a β) (b β)))
    (hcover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (a α) (b α)))
    (hI_ltB : #I < rothbergerGapNumber B)
    {seq : ℕ → I} (hseq_inj : Function.Injective seq)
    (hseq_cent : IsCenteredFamily (Set.range fun n ↦ a (seq n))) :
    False := by
  have hB_inf : Infinite B := infinite_of_aleph_one_le_partitionNumber hB
  have hpA_gt : ℵ₀ < pseudointersectionNumber A :=
    aleph0_lt_pseudointersectionNumber_of_aleph_one_le_partitionNumber hA
  have hcard_range : #(Set.range fun n ↦ a (seq n)) < pseudointersectionNumber A :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)).trans_lt hpA_gt
  obtain ⟨a₀, ha₀_ne, ha₀_le⟩ := hasPseudointersection_of_card_lt hseq_cent hcard_range
  have hb_disj : Pairwise fun m n : ℕ ↦ Disjoint (b (seq m)) (b (seq n)) := by
    intro m n hmn
    have hna : ¬ Disjoint (a (seq m)) (a (seq n)) := fun hd ↦ by
      have hm : a₀ ≤ a (seq m) := ha₀_le _ ⟨m, rfl⟩
      have hn : a₀ ≤ a (seq n) := ha₀_le _ ⟨n, rfl⟩
      exact ha₀_ne (le_bot_iff.mp ((le_inf hm hn).trans hd.le_bot))
    exact (FreeProduct.disjoint_rect_iff.mp (hdisj (hseq_inj.ne hmn))).resolve_left hna
  have hb_inj : Function.Injective fun n : ℕ ↦ b (seq n) := by
    intro m n heq
    by_contra hmn
    have hd := hb_disj hmn
    dsimp only at hd heq
    rw [heq, disjoint_self] at hd
    exact (hne (seq n)).2 hd
  let 𝒜 : Set B := Set.range fun n : ℕ ↦ b (seq n)
  have h𝒜_bot : ⊥ ∉ 𝒜 := by
    rintro ⟨n, hn⟩
    exact (hne (seq n)).2 hn
  have h𝒜_disj : IsDisjointFamily 𝒜 := by
    rw [isDisjointFamily_iff]
    refine ⟨h𝒜_bot, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne_b
    exact hb_disj fun heq ↦ hne_b (congrArg (fun k ↦ b (seq k)) heq)
  have h𝒜_card : #𝒜 = ℵ₀ := by
    have hlift := Cardinal.mk_range_eq_of_injective hb_inj
    have h1 : Cardinal.lift.{0} #𝒜 = ℵ₀ := by
      simpa only [Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0] using hlift
    simpa only [Cardinal.lift_eq_aleph0] using h1
  have h𝒜_inf : 𝒜.Infinite := Cardinal.aleph0_le_mk_set.mp h𝒜_card.ge
  let E : Set I := {α : I | (∀ n : ℕ, α ≠ seq n) ∧ ¬ Disjoint a₀ (a α)}
  let ℬ : Set B := b '' E
  have hℬ_bot : ⊥ ∉ ℬ := by
    rintro ⟨α, -, hbot⟩
    exact (hne α).2 hbot
  have hℬ_disj : ∀ x ∈ 𝒜, ∀ y ∈ ℬ, Disjoint x y := by
    rintro _ ⟨n, rfl⟩ _ ⟨α, hαE, rfl⟩
    have hna : ¬ Disjoint (a (seq n)) (a α) := fun hd ↦
      hαE.2 (hd.mono_left (ha₀_le _ ⟨n, rfl⟩))
    exact (FreeProduct.disjoint_rect_iff.mp (hdisj (hαE.1 n).symm)).resolve_left hna
  have hℬ_card : #ℬ < rothbergerGapNumber B :=
    (Cardinal.mk_image_le.trans (Cardinal.mk_set_le E)).trans_lt hI_ltB
  have hwitness :
      ∃ b₀ : B, b₀ ≠ ⊥ ∧ (∀ x ∈ 𝒜, Disjoint x b₀) ∧ (∀ y ∈ ℬ, Disjoint y b₀) := by
    by_cases hℬ_ne : ℬ.Nonempty
    · have hsep : ∃ c : B, c ≠ ⊥ ∧ (∀ x ∈ 𝒜, Disjoint x c) ∧ (∀ y ∈ ℬ, y ≤ c) := by
        by_contra hno_sep
        have hgap : IsRothbergerGap 𝒜 ℬ :=
          (isRothbergerGap_iff 𝒜 ℬ).mpr ⟨h𝒜_bot, hℬ_bot, h𝒜_card, hℬ_ne, hℬ_disj, hno_sep⟩
        exact hℬ_card.not_ge (rothbergerGapNumber_le_of_isRothbergerGap hgap)
      obtain ⟨c, hc0, hca, hcb⟩ := hsep
      let Q : Set B := insert c 𝒜
      have hQ_disj : IsDisjointFamily Q := by
        rw [isDisjointFamily_iff]
        refine ⟨?_, ?_⟩
        · change ⊥ ∉ insert c 𝒜
          rw [Set.mem_insert_iff, not_or]
          exact ⟨hc0.symm, h𝒜_bot⟩
        · rw [Set.pairwise_insert_of_symm]
          exact ⟨((isDisjointFamily_iff 𝒜).mp h𝒜_disj).2, fun x hx _ ↦ (hca x hx).symm⟩
      have hQ_inf : Q.Infinite := h𝒜_inf.mono (Set.subset_insert c 𝒜)
      have hQ_card : #Q ≤ ℵ₀ := by
        calc
          #Q ≤ #𝒜 + 1 := Cardinal.mk_insert_le
          _ = ℵ₀ + 1 := by rw [h𝒜_card]
          _ = ℵ₀ := Cardinal.add_one_eq le_rfl
      have hQ_not : ¬ IsPartition Q := fun hpart ↦
        (Cardinal.aleph0_lt_aleph_one.trans_le hB).not_ge
          ((partitionNumber_le_of_isPartition hpart hQ_inf).trans hQ_card)
      rw [isPartition_iff] at hQ_not
      push Not at hQ_not
      obtain ⟨b₀, hb₀_ne, hb₀_disj⟩ := hQ_not hQ_disj
      refine ⟨b₀, hb₀_ne, fun x hx ↦ hb₀_disj x (Set.mem_insert_of_mem c hx),
        fun y hy ↦ (hb₀_disj c (Set.mem_insert c 𝒜)).mono_left (hcb y hy)⟩
    · have h𝒜_not : ¬ IsPartition 𝒜 := fun hpart ↦
        (Cardinal.aleph0_lt_aleph_one.trans_le hB).not_ge
          ((partitionNumber_le_of_isPartition hpart h𝒜_inf).trans h𝒜_card.le)
      rw [isPartition_iff] at h𝒜_not
      push Not at h𝒜_not
      obtain ⟨b₀, hb₀_ne, hb₀_disj⟩ := h𝒜_not h𝒜_disj
      refine ⟨b₀, hb₀_ne, hb₀_disj, fun y hy ↦ False.elim (hℬ_ne ⟨y, hy⟩)⟩
  obtain ⟨b₀, hb₀_ne, hb₀_𝒜, hb₀_ℬ⟩ := hwitness
  obtain ⟨α, hα⟩ := hcover (FreeProduct.rect a₀ b₀)
    (FreeProduct.rect_ne_bot_iff.mpr ⟨ha₀_ne, hb₀_ne⟩)
  rw [FreeProduct.disjoint_rect_iff, not_or] at hα
  by_cases hseq_mem : ∃ n : ℕ, α = seq n
  · obtain ⟨n, rfl⟩ := hseq_mem
    exact hα.2 (hb₀_𝒜 (b (seq n)) ⟨n, rfl⟩).symm
  · push Not at hseq_mem
    have hαE : α ∈ E := ⟨hseq_mem, hα.1⟩
    exact hα.2 (hb₀_ℬ (b α) ⟨α, hαE, rfl⟩).symm

/-- **Jardón's Rothberger-gap lower bound** (`\label{cota_b}`): for Boolean algebras `A` and `B`
with `ℵ₁ ≤ partitionNumber A` and `ℵ₁ ≤ partitionNumber B`,
`min (rothbergerGapNumber A) (rothbergerGapNumber B) ≤ partitionNumber (FreeProduct A B)`. -/
theorem jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound
    {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (hA : ℵ₁ ≤ partitionNumber A) (hB : ℵ₁ ≤ partitionNumber B) :
    min (rothbergerGapNumber A) (rothbergerGapNumber B) ≤ partitionNumber (FreeProduct A B) := by
  have hA_inf : Infinite A := infinite_of_aleph_one_le_partitionNumber hA
  have hB_inf : Infinite B := infinite_of_aleph_one_le_partitionNumber hB
  have hAB_inf : Infinite (FreeProduct A B) := FreeProduct.infinite_of_left
  rw [le_partitionNumber_iff]
  intro P hP hPinf
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI_inf, a, b, hI_card, hne, hdisj, hcover⟩ :=
    FreeProduct.exists_indexed_rect_partition_of_isPartition hP hPinf
  have hI_ltA : #I < rothbergerGapNumber A :=
    hI_card.symm ▸ hlt.trans_le (min_le_left _ _)
  have hI_ltB : #I < rothbergerGapNumber B :=
    hI_card.symm ▸ hlt.trans_le (min_le_right _ _)
  obtain ⟨seq, hseq_inj, hcent | hcent⟩ :=
    exists_countable_centered_of_indexed_rect_partition hne hdisj hcover
  · exact false_of_indexed_rect_partition_left_centered hA hB hne hdisj hcover hI_ltB
      hseq_inj hcent
  · have hne' : ∀ α : I, b α ≠ ⊥ ∧ a α ≠ ⊥ := fun α ↦ (hne α).symm
    have hdisj' : Pairwise fun α β : I ↦
        Disjoint (FreeProduct.rect (b α) (a α)) (FreeProduct.rect (b β) (a β)) := by
      intro α β hne_ab
      rw [FreeProduct.disjoint_rect_iff, or_comm, ← FreeProduct.disjoint_rect_iff]
      exact hdisj hne_ab
    have hcover' : ∀ y : FreeProduct B A, y ≠ ⊥ →
        ∃ α : I, ¬ Disjoint y (FreeProduct.rect (b α) (a α)) := by
      intro y hy
      have hcomm_ne : FreeProduct.comm y ≠ ⊥ := by
        intro hbot
        exact hy (FreeProduct.comm.injective (hbot.trans (map_bot FreeProduct.comm).symm))
      obtain ⟨α, hα⟩ := hcover (FreeProduct.comm y) hcomm_ne
      refine ⟨α, fun hd ↦ hα ?_⟩
      rw [disjoint_iff, ← FreeProduct.comm_rect (b α) (a α), ← map_inf, disjoint_iff.mp hd,
        map_bot]
    exact false_of_indexed_rect_partition_left_centered hB hA hne' hdisj' hcover' hI_ltA
      hseq_inj hcent

end RothbergerLowerBound

/-! ### Intended-domain joint non-vacuity witness -/

section IntendedDomainWitness

/-- Intended-domain joint non-vacuity witness on
`B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathrm{fin}$):
`B` satisfies `ℵ₁ ≤ partitionNumber B`, `HasRothbergerGap B`,
`rothbergerGapNumber B = Cardinal.boundingNumber`, and Jardón's Rothberger-gap lower bound yields
`Cardinal.boundingNumber ≤ partitionNumber (FreeProduct B B)`. -/
theorem pomegaFin_freeProduct_rothbergerGap_bound_witness :
    ℵ₁ ≤ partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      HasRothbergerGap (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      rothbergerGapNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient =
        Cardinal.boundingNumber ∧
      Cardinal.boundingNumber ≤
        partitionNumber (FreeProduct (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
          (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hpart : ℵ₁ ≤ partitionNumber B := by
    rw [partitionNumber_pomegaFin_eq]
    exact Cardinal.aleph_one_le_almostDisjointnessNumber
  have hgap : HasRothbergerGap B := hasRothbergerGap_pomegaFin
  have hroth : rothbergerGapNumber B = Cardinal.boundingNumber := rothbergerGapNumber_pomegaFin_eq
  refine ⟨hpart, hgap, hroth, ?_⟩
  have hbound := jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound (A := B) (B := B)
    hpart hpart
  dsimp only [B] at hbound hroth
  simpa only [hroth, min_self] using hbound

end IntendedDomainWitness

end BooleanAlgebra

end Papers.arxiv_2202_13451
