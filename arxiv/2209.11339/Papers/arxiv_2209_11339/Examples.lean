module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter F. Faul, Graham Manuell, "Machine
   Space I: Weak exponentials and quantification over compact spaces", arXiv:2209.11339,
   https://arxiv.org/abs/2209.11339, DOI: https://doi.org/10.46298/lmcs-22(2:2)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11339.Compactness
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.List.Infix

/-!
# Concrete Compact Space Examples: Cantor Space, Prefix Poset, and Closed Interval

Formalizes the concrete examples of Section 4 of Faul and Manuell's *Machine Space I: Weak
exponentials and quantification over compact spaces* (`arXiv:2209.11339`, lines 641–656 and
746–777) under standard Lean axioms:

1. **Cantor space (`ex:cantor` and `ex:cantor_embedding`)**:
   `CantorGen`, `cantorRel`, `cantorClosureRel`, `cantor_isFiniteCover_iff`,
   `isCompactElement_top_cantorPresentation`, `cantorClosedSet`, `isClosed_cantorClosedSet`,
   `cantorPartialOrderIso`, and `cantorSection`.
2. **Prefix poset presentation of Cantor space (`ex:cantor_prefix`)**:
   `BinaryPrefix`, `prefixCantorRel`, `prefixCantorClosureRel`,
   `prefixCantor_finiteCover_iff`, `prefixTest`, and `prefixTest_iff`.
3. **Closed unit interval `[0, 1]` (`ex:closed_interval`)**:
   `RatOpenInterval`, `ratIntervalOpen`, `ratIntervalEmbed`, `continuous_ratIntervalEmbed`,
   `injective_ratIntervalEmbed`, `isCompactElement_top_opens_Icc_zero_one`, and
   `ratIntervalPrincipalPoint`.

## Main declarations

- `Papers.arxiv_2209_11339.CantorGen`, `Papers.arxiv_2209_11339.cantorRel`,
  `Papers.arxiv_2209_11339.cantorClosureRel`,
  `Papers.arxiv_2209_11339.cantor_isFiniteCover_iff`,
  `Papers.arxiv_2209_11339.isCompactElement_top_cantorPresentation`,
  `Papers.arxiv_2209_11339.cantorClosedSet`, `Papers.arxiv_2209_11339.isClosed_cantorClosedSet`,
  `Papers.arxiv_2209_11339.cantorPartialOrderIso`, `Papers.arxiv_2209_11339.cantorSection`.
- `Papers.arxiv_2209_11339.BinaryPrefix`, `Papers.arxiv_2209_11339.prefixCantorRel`,
  `Papers.arxiv_2209_11339.prefixCantorClosureRel`,
  `Papers.arxiv_2209_11339.prefixCantor_finiteCover_iff`,
  `Papers.arxiv_2209_11339.prefixTest`, `Papers.arxiv_2209_11339.prefixTest_iff`.
- `Papers.arxiv_2209_11339.RatOpenInterval`, `Papers.arxiv_2209_11339.ratIntervalOpen`,
  `Papers.arxiv_2209_11339.ratIntervalEmbed`,
  `Papers.arxiv_2209_11339.continuous_ratIntervalEmbed`,
  `Papers.arxiv_2209_11339.injective_ratIntervalEmbed`,
  `Papers.arxiv_2209_11339.isCompactElement_top_opens_Icc_zero_one`,
  `Papers.arxiv_2209_11339.ratIntervalPrincipalPoint`.

## Source correspondence

- `main.tex` (`arXiv:2209.11339`):
  - Section 4.1, `\label{ex:cantor}` & closed interval (lines 641–656):
    `CantorGen`, `cantorRel`, `cantor_isFiniteCover_iff`, `RatOpenInterval`, `ratIntervalEmbed`,
    `ratIntervalPrincipalPoint`.
  - Section 4.3, `\label{ex:cantor_embedding}` & prefix poset (lines 746–777):
    `cantorClosureRel`, `cantorClosedSet`, `isClosed_cantorClosedSet`, `cantorPartialOrderIso`,
    `cantorSection`, `BinaryPrefix`, `prefixCantorRel`, `prefixCantorClosureRel`,
    `prefixCantor_finiteCover_iff`, `prefixTest`, `prefixTest_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11339

open Order Topology TopologicalSpace

/-! ### Section 4.3: Cantor space (`ex:cantor` and `ex:cantor_embedding`) -/

/-- Generators `{z_n | n ∈ ℕ} ⊔ {u_n | n ∈ ℕ}` for Cantor space $2^\mathbb{N}$. -/
abbrev CantorGen : Type := ℕ ⊕ ℕ

/-- Presentation relations for Cantor space $2^\mathbb{N}$:
$z_n \wedge u_n = 0$ and $z_n \vee u_n = 1$ for every $n \in \mathbb{N}$. -/
def cantorRel : Set (Order.FreeFrame CantorGen × Order.FreeFrame CantorGen) :=
  {p | ∃ n : ℕ,
    p = (Order.FreeFrame.of (Sum.inl n) ⊓ Order.FreeFrame.of (Sum.inr n), ⊥) ∨
    p = (Order.FreeFrame.of (Sum.inl n) ⊔ Order.FreeFrame.of (Sum.inr n), ⊤)}

/-- Presentation relations for the closure of Cantor space in $\Sigma^G$:
$z_n \wedge u_n = 0$ for every $n \in \mathbb{N}$. -/
def cantorClosureRel : Set (Order.FreeFrame CantorGen × Order.FreeFrame CantorGen) :=
  {p | ∃ n : ℕ, p = (Order.FreeFrame.of (Sum.inl n) ⊓ Order.FreeFrame.of (Sum.inr n), ⊥)}

/-- Basic clopen cylinder in `ℕ → Bool` associated to a generator `g : CantorGen`. -/
def cantorGenOpen : CantorGen → TopologicalSpace.Opens (ℕ → Bool)
  | Sum.inl n => ⟨(fun x : ℕ → Bool ↦ x n) ⁻¹' {false},
      (isOpen_discrete _).preimage (continuous_apply n)⟩
  | Sum.inr n => ⟨(fun x : ℕ → Bool ↦ x n) ⁻¹' {true},
      (isOpen_discrete _).preimage (continuous_apply n)⟩

/-- Evaluation frame homomorphism `Order.FramePresentation CantorGen cantorRel → Opens (ℕ → Bool)`.
-/
noncomputable def cantorEvalHom :
    FrameHom (Order.FramePresentation CantorGen cantorRel) (TopologicalSpace.Opens (ℕ → Bool)) :=
  Order.FramePresentation.lift cantorGenOpen <| by
    rintro p ⟨n, rfl | rfl⟩
    · ext x
      simp only [map_inf, Order.FreeFrame.lift_of, cantorGenOpen, map_bot]
      change x n = false ∧ x n = true ↔ False
      exact ⟨fun ⟨hf, ht⟩ ↦ Bool.noConfusion (hf.symm.trans ht), False.elim⟩
    · ext x
      simp only [map_sup, Order.FreeFrame.lift_of, cantorGenOpen, map_top]
      change x n = false ∨ x n = true ↔ True
      cases x n <;> simp

private def CantorGen.flip : CantorGen → CantorGen
  | Sum.inl n => Sum.inr n
  | Sum.inr n => Sum.inl n

private lemma cantor_of_sup_flip (g : CantorGen) :
    Order.FramePresentation.of (R := cantorRel) g ⊔
      Order.FramePresentation.of (R := cantorRel) g.flip = ⊤ := by
  cases g with
  | inl n =>
    dsimp [CantorGen.flip]
    rw [Order.FramePresentation.of_def, Order.FramePresentation.of_def, ← map_sup,
      Order.FramePresentation.rel_eq (R := cantorRel) ⟨n, Or.inr rfl⟩, map_top]
  | inr n =>
    dsimp [CantorGen.flip]
    rw [sup_comm, Order.FramePresentation.of_def, Order.FramePresentation.of_def, ← map_sup,
      Order.FramePresentation.rel_eq (R := cantorRel) ⟨n, Or.inr rfl⟩, map_top]

private lemma cantor_isFiniteCover_of_choice (S : Finset (Finset CantorGen))
    (hchoice : ∀ c : ↥S → CantorGen, (∀ F : ↥S, c F ∈ F.1) →
      ∃ n : ℕ, (∃ F : ↥S, c F = Sum.inl n) ∧ (∃ F : ↥S, c F = Sum.inr n)) :
    IsFiniteCover cantorRel S := by
  classical
  let q := Order.FramePresentation.quotHom CantorGen cantorRel
  rw [isFiniteCover_iff]
  suffices hstrong : ∀ (k : ℕ) (S' : Finset (Finset CantorGen)), S'.card = k →
      (∀ c : ↥S' → CantorGen, (∀ F : ↥S', c F ∈ F.1) →
        ∃ n : ℕ, (∃ F : ↥S', c F = Sum.inl n) ∧ (∃ F : ↥S', c F = Sum.inr n)) →
      q (⨆ F ∈ S', Order.FreeFrame.principal F) = ⊤ from hstrong S.card S rfl hchoice
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S' hcard hchoice'
    by_cases hSempty : S' = ∅
    · subst hSempty
      obtain ⟨_, ⟨⟨F, hF⟩, _⟩, _⟩ := hchoice' (fun F ↦ False.elim (Finset.notMem_empty F.1 F.2))
        (fun F ↦ False.elim (Finset.notMem_empty F.1 F.2))
      exact False.elim (Finset.notMem_empty F hF)
    · obtain ⟨F, hFS'⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      let T : Finset (Finset CantorGen) := S'.erase F
      have hTcard : T.card < k := hcard ▸ Finset.card_erase_lt_of_mem hFS'
      have hsup_eq : q (⨆ F' ∈ S', Order.FreeFrame.principal F') =
          q (Order.FreeFrame.principal F) ⊔ q (⨆ F' ∈ T, Order.FreeFrame.principal F') := by
        rw [← Finset.insert_erase hFS', ← map_sup]; congr 1
        apply Order.FreeFrame.ext; intro G'
        simp only [Order.FreeFrame.mem_sup, Order.FreeFrame.mem_iSup, Finset.mem_insert,
          exists_prop, exists_eq_or_imp, T]
      rw [hsup_eq]
      have haux : ∀ E : Finset CantorGen,
          (∀ g ∈ E, ∀ c' : ↥T → CantorGen, (∀ F' : ↥T, c' F' ∈ F'.1) →
            (∃ F' : ↥T, c' F' = g.flip) ∨
              ∃ n : ℕ, (∃ F' : ↥T, c' F' = Sum.inl n) ∧ (∃ F' : ↥T, c' F' = Sum.inr n)) →
          q (Order.FreeFrame.principal E) ⊔ q (⨆ F' ∈ T, Order.FreeFrame.principal F') = ⊤ := by
        intro E
        induction E using Finset.induction_on with
        | empty => intro _; simp
        | @insert g E' _ ihE =>
          intro hE
          rw [← Finset.singleton_union, Order.FreeFrame.principal_union, map_inf, sup_inf_right,
            inf_eq_top_iff]
          refine ⟨?_, ihE fun g' hg' c' hc' ↦ hE g' (Finset.mem_insert_of_mem hg') c' hc'⟩
          let T' : Finset (Finset CantorGen) := T.image fun F' ↦ F'.erase g.flip
          have hT'top : q (⨆ H ∈ T', Order.FreeFrame.principal H) = ⊤ := by
            refine ih T'.card (Finset.card_image_le.trans_lt hTcard) T' rfl fun d hd ↦ ?_
            let c' : ↥T → CantorGen := fun F' ↦
              d ⟨F'.1.erase g.flip, Finset.mem_image_of_mem _ F'.2⟩
            have hc' : ∀ F' : ↥T, c' F' ∈ F'.1 := fun F' ↦
              Finset.mem_of_mem_erase (hd ⟨F'.1.erase g.flip, Finset.mem_image_of_mem _ F'.2⟩)
            rcases hE g (Finset.mem_insert_self g E') c' hc' with
              ⟨F', hF'b⟩ | ⟨n, ⟨F₁, h1⟩, ⟨F₂, h2⟩⟩
            · exact False.elim ((Finset.ne_of_mem_erase
                (hd ⟨F'.1.erase g.flip, Finset.mem_image_of_mem _ F'.2⟩)) hF'b)
            · exact ⟨n, ⟨⟨F₁.1.erase g.flip, Finset.mem_image_of_mem _ F₁.2⟩, h1⟩,
                ⟨⟨F₂.1.erase g.flip, Finset.mem_image_of_mem _ F₂.2⟩, h2⟩⟩
          refine top_unique (hT'top.symm.trans_le (le_sup_right.trans (sup_le le_sup_left ?_)))
          rw [Order.FreeFrame.principal_singleton, ← Order.FramePresentation.of_def, map_iSup]
          refine iSup_le fun H ↦ ?_
          rw [map_iSup]
          refine iSup_le fun hHT' ↦ ?_
          obtain ⟨F', hF'T, rfl⟩ := Finset.mem_image.mp hHT'
          have hsub : F' ⊆ insert g.flip (F'.erase g.flip) := fun x hx ↦ by
            by_cases hxb : x = g.flip
            · subst hxb; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx⟩)
          have hprin : Order.FramePresentation.of (R := cantorRel) g.flip ⊓
              q (Order.FreeFrame.principal (F'.erase g.flip)) ≤
              q (Order.FreeFrame.principal F') := by
            rw [Order.FramePresentation.of_def, ← Order.FreeFrame.principal_singleton, ← map_inf,
              ← Order.FreeFrame.principal_union, Finset.singleton_union]
            exact OrderHomClass.mono q (Order.FreeFrame.principal_antitone hsub)
          calc q (Order.FreeFrame.principal (F'.erase g.flip))
            _ ≤ Order.FramePresentation.of (R := cantorRel) g ⊔
                  q (Order.FreeFrame.principal (F'.erase g.flip)) := le_sup_right
            _ = (Order.FramePresentation.of (R := cantorRel) g ⊔
                  Order.FramePresentation.of (R := cantorRel) g.flip) ⊓
                (Order.FramePresentation.of (R := cantorRel) g ⊔
                  q (Order.FreeFrame.principal (F'.erase g.flip))) := by
                  rw [cantor_of_sup_flip g, top_inf_eq]
            _ = Order.FramePresentation.of (R := cantorRel) g ⊔
                  (Order.FramePresentation.of (R := cantorRel) g.flip ⊓
                    q (Order.FreeFrame.principal (F'.erase g.flip))) := (sup_inf_left _ _ _).symm
            _ ≤ Order.FramePresentation.of (R := cantorRel) g ⊔
                  q (⨆ F'' ∈ T, Order.FreeFrame.principal F'') :=
                sup_le_sup_left (hprin.trans (OrderHomClass.mono q
                  (le_iSup₂ (f := fun F'' (_ : F'' ∈ T) ↦ Order.FreeFrame.principal F'')
                    F' hF'T))) _
      refine haux F fun g hgF c' hc' ↦ ?_
      let c : ↥S' → CantorGen := fun F' ↦
        if hF' : F'.1 = F then g else c' ⟨F'.1, Finset.mem_erase.mpr ⟨hF', F'.2⟩⟩
      have hc : ∀ F' : ↥S', c F' ∈ F'.1 := fun F' ↦ by
        dsimp [c]; split_ifs with hF'
        · rwa [hF']
        · exact hc' ⟨F'.1, Finset.mem_erase.mpr ⟨hF', F'.2⟩⟩
      obtain ⟨n, ⟨F₁, h1⟩, ⟨F₂, h2⟩⟩ := hchoice' c hc
      by_cases hF₁ : F₁.1 = F <;> by_cases hF₂ : F₂.1 = F
      · have h1' : g = Sum.inl n := by simpa [c, hF₁] using h1
        have h2' : g = Sum.inr n := by simpa [c, hF₂] using h2
        rw [h1'] at h2'; cases h2'
      · have h1' : g = Sum.inl n := by simpa [c, hF₁] using h1
        have h2' : c' ⟨F₂.1, Finset.mem_erase.mpr ⟨hF₂, F₂.2⟩⟩ = Sum.inr n := by
          simpa [c, hF₂] using h2
        cases g with
        | inl m => cases h1'; exact Or.inl ⟨⟨F₂.1, Finset.mem_erase.mpr ⟨hF₂, F₂.2⟩⟩, h2'⟩
        | inr m => cases h1'
      · have h1' : c' ⟨F₁.1, Finset.mem_erase.mpr ⟨hF₁, F₁.2⟩⟩ = Sum.inl n := by
          simpa [c, hF₁] using h1
        have h2' : g = Sum.inr n := by simpa [c, hF₂] using h2
        cases g with
        | inl m => cases h2'
        | inr m => cases h2'; exact Or.inl ⟨⟨F₁.1, Finset.mem_erase.mpr ⟨hF₁, F₁.2⟩⟩, h1'⟩
      · have h1' : c' ⟨F₁.1, Finset.mem_erase.mpr ⟨hF₁, F₁.2⟩⟩ = Sum.inl n := by
          simpa [c, hF₁] using h1
        have h2' : c' ⟨F₂.1, Finset.mem_erase.mpr ⟨hF₂, F₂.2⟩⟩ = Sum.inr n := by
          simpa [c, hF₂] using h2
        exact Or.inr ⟨n, ⟨⟨F₁.1, Finset.mem_erase.mpr ⟨hF₁, F₁.2⟩⟩, h1'⟩,
          ⟨⟨F₂.1, Finset.mem_erase.mpr ⟨hF₂, F₂.2⟩⟩, h2'⟩⟩

private lemma not_cantor_eval_cover (S : Finset (Finset CantorGen))
    (c : ↥S → CantorGen) (hc : ∀ F : ↥S, c F ∈ F.1)
    (hno : ∀ n : ℕ, (∃ F : ↥S, c F = Sum.inl n) → ∀ F : ↥S, c F ≠ Sum.inr n)
    (F : ↥S) :
    (fun n : ℕ ↦ if ∃ F : ↥S, c F = Sum.inl n then true else false) ∉
      cantorEvalHom (Order.FramePresentation.quotHom CantorGen cantorRel
        (Order.FreeFrame.principal F.1)) := by
  intro hxF
  have hle : Order.FreeFrame.principal F.1 ≤ Order.FreeFrame.of (c F) :=
    Order.FreeFrame.principal_le_iff.mpr ((Order.FreeFrame.mem_of_iff (c F) F.1).mpr (hc F))
  have hmem : (fun n : ℕ ↦ if ∃ F : ↥S, c F = Sum.inl n then true else false) ∈
      cantorEvalHom (Order.FramePresentation.quotHom CantorGen cantorRel
        (Order.FreeFrame.of (c F))) :=
    OrderHomClass.mono cantorEvalHom
      (OrderHomClass.mono (Order.FramePresentation.quotHom CantorGen cantorRel) hle) hxF
  dsimp [cantorEvalHom] at hmem
  rw [Order.FramePresentation.lift_quotHom, Order.FreeFrame.lift_of] at hmem
  cases hcg : c F with
  | inl n =>
    rw [hcg] at hmem
    have hxf : (if ∃ F : ↥S, c F = Sum.inl n then true else false) = false := hmem
    exact Bool.noConfusion (hxf.symm.trans (ite_eq_left_iff.mpr fun hn ↦ absurd ⟨F, hcg⟩ hn))
  | inr n =>
    rw [hcg] at hmem
    have hxt : (if ∃ F : ↥S, c F = Sum.inl n then true else false) = true := hmem
    exact Bool.noConfusion ((ite_eq_right_iff.mpr fun hex ↦
      False.elim (hno n hex F hcg)).symm.trans hxt)

private lemma exists_finset_ub_of_directedOn {α : Type*} [Preorder α] {𝒮 : Set α}
    (h𝒮ne : 𝒮.Nonempty) (h𝒮dir : DirectedOn (· ≤ ·) 𝒮) (T : Finset ↥𝒮) :
    ∃ s₀ ∈ 𝒮, ∀ t ∈ T, t.1 ≤ s₀ := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨s₀, hs₀⟩ := h𝒮ne; exact ⟨s₀, hs₀, by simp⟩
  | @insert t T' _ ih =>
    obtain ⟨s₁, hs₁, hT'⟩ := ih
    obtain ⟨s₀, hs₀, hs₁₀, ht₀⟩ := h𝒮dir s₁ hs₁ t.1 t.2
    refine ⟨s₀, hs₀, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ht₀
    · exact (hT' a ha').trans hs₁₀

/-- **Finite cover criterion for Cantor space (`ex:cantor`)**: a finite join
$\bigvee_{F \in S} \bigwedge_{g \in F} g$ covers $2^\mathbb{N}$ iff every distributed conjunct
contains both `Sum.inl n` ($z_n$) and `Sum.inr n` ($u_n$) for some `n : ℕ`. -/
theorem cantor_isFiniteCover_iff (S : Finset (Finset CantorGen)) :
    IsFiniteCover cantorRel S ↔
      ∀ c : ↥S → CantorGen, (∀ F : ↥S, c F ∈ F.1) →
        ∃ n : ℕ, (∃ F : ↥S, c F = Sum.inl n) ∧ (∃ F : ↥S, c F = Sum.inr n) := by
  classical
  refine ⟨fun hcov c hc ↦ ?_, cantor_isFiniteCover_of_choice S⟩
  by_contra! hno
  let x : ℕ → Bool := fun n ↦ if ∃ F : ↥S, c F = Sum.inl n then true else false
  have hx : x ∈ cantorEvalHom (Order.FramePresentation.quotHom CantorGen cantorRel
      (⨆ F ∈ S, Order.FreeFrame.principal F)) := by
    rw [(isFiniteCover_iff cantorRel S).mp hcov, map_top]; trivial
  rw [← FrameHom.comp_apply, map_iSup₂, Opens.mem_iSup] at hx; obtain ⟨F, hxF⟩ := hx
  rw [Opens.mem_iSup] at hxF; obtain ⟨hFS, hxprin⟩ := hxF
  exact not_cantor_eval_cover S c hc hno ⟨F, hFS⟩ hxprin

/-- `IsCompactElement (⊤ : Order.FramePresentation CantorGen cantorRel)`: compactness of the Cantor
space locale $2^\mathbb{N}$ via its finite cover criterion and Tychonoff compactness of `ℕ → Bool`.
-/
theorem isCompactElement_top_cantorPresentation :
    IsCompactElement (⊤ : Order.FramePresentation CantorGen cantorRel) := by
  classical
  intro 𝒮 u h𝒮ne h𝒮dir h𝒮lub htu
  have hcov_univ : (Set.univ : Set (ℕ → Bool)) ⊆
      ⋃ (s : 𝒮), (cantorEvalHom s.1 : Set (ℕ → Bool)) := fun x _ ↦ by
    have hxu : x ∈ cantorEvalHom u := by rw [top_unique htu, map_top]; trivial
    rw [← h𝒮lub.sSup_eq, map_sSup, Opens.mem_sSup] at hxu
    obtain ⟨_, ⟨s, hs𝒮, rfl⟩, hxs⟩ := hxu
    exact Set.mem_iUnion.mpr ⟨⟨s, hs𝒮⟩, hxs⟩
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover
    (fun s : 𝒮 ↦ (cantorEvalHom s.1 : Set (ℕ → Bool)))
    (fun s ↦ (cantorEvalHom s.1).isOpen) hcov_univ
  obtain ⟨s₀, hs₀𝒮, hs₀ub⟩ := exists_finset_ub_of_directedOn h𝒮ne h𝒮dir T
  refine ⟨s₀, hs₀𝒮, ?_⟩
  obtain ⟨U₀, hU₀s₀⟩ := quotHom_surjective CantorGen cantorRel s₀
  let evalF : Finset CantorGen → Set (ℕ → Bool) := fun F ↦
    (cantorEvalHom (Order.FramePresentation.quotHom CantorGen cantorRel
      (Order.FreeFrame.principal F)) : Set (ℕ → Bool))
  have hcover_eval : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ F ∈ (U₀ : Set (Finset CantorGen)), evalF F :=
    fun x _ ↦ by
      have hxt' := hTcov (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hxt'
      obtain ⟨t, htT, hxt⟩ := hxt'
      have hxs₀ : x ∈ cantorEvalHom s₀ := OrderHomClass.mono cantorEvalHom (hs₀ub t htT) hxt
      rw [← hU₀s₀, Order.FreeFrame.eq_sSup_principal U₀, map_sSup, map_sSup, Opens.mem_sSup] at hxs₀
      obtain ⟨_, ⟨_, ⟨_, ⟨F, hFU₀, rfl⟩, rfl⟩, rfl⟩, hxF⟩ := hxs₀
      exact Set.mem_iUnion₂.mpr ⟨F, hFU₀, hxF⟩
  obtain ⟨Sset, hSU₀, hSfin, hScov_set⟩ := isCompact_univ.elim_finite_subcover_image
    (fun F _ ↦ (cantorEvalHom (Order.FramePresentation.quotHom CantorGen cantorRel
      (Order.FreeFrame.principal F))).isOpen) hcover_eval
  let S : Finset (Finset CantorGen) := hSfin.toFinset
  have hScov : IsFiniteCover cantorRel S := by
    refine (cantor_isFiniteCover_iff S).mpr fun c hc ↦ ?_
    by_contra! hno
    have hxS := hScov_set (Set.mem_univ
      (fun n : ℕ ↦ if ∃ F : ↥S, c F = Sum.inl n then true else false))
    simp only [Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨F, hFS, hxF⟩ := hxS
    exact not_cantor_eval_cover S c hc hno ⟨F, hSfin.mem_toFinset.mpr hFS⟩ hxF
  have hle_U₀ : (⨆ F ∈ S, Order.FreeFrame.principal F) ≤ U₀ :=
    iSup₂_le fun F hFS ↦ Order.FreeFrame.principal_le_iff.mpr (hSU₀ (hSfin.mem_toFinset.mp hFS))
  have hle_q : Order.FramePresentation.quotHom CantorGen cantorRel
      (⨆ F ∈ S, Order.FreeFrame.principal F) ≤ s₀ := by
    rw [← hU₀s₀]
    exact OrderHomClass.mono (Order.FramePresentation.quotHom CantorGen cantorRel) hle_U₀
  have htopS := (isFiniteCover_iff cantorRel S).mp hScov
  have htop_le : (⊤ : Order.FramePresentation CantorGen cantorRel) ≤ s₀ :=
    Eq.subst (motive := fun x ↦ x ≤ s₀) htopS hle_q
  exact htop_le

/-- Flat partial truth value (`⊥`, `false`, `true`) for partial functions `ℕ ⇀ 2`
(`ex:cantor_embedding`). -/
inductive PartialBool : Type where
  | undef : PartialBool
  | ff : PartialBool
  | tt : PartialBool
  deriving DecidableEq

/-- Flat domain partial order on `PartialBool`: `undef ≤ x`, and `x ≤ y ↔ x = undef ∨ x = y`. -/
instance instPartialOrderPartialBool : PartialOrder PartialBool where
  le x y := x = .undef ∨ x = y
  lt x y := (x = .undef ∨ x = y) ∧ ¬ (y = .undef ∨ y = x)
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | rfl <;> rfl
    · rfl
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- The Scott-closed subset of `Topology.WithScott (Set CantorGen)` corresponding to partial
functions `ℕ → PartialBool`: sets not containing both `Sum.inl n` and `Sum.inr n` for any `n`. -/
def cantorClosedSet : Set (Topology.WithScott (Set CantorGen)) :=
  {S : Topology.WithScott (Set CantorGen) |
    ∀ n : ℕ, ¬ (Sum.inl n ∈ Topology.WithScott.ofScott S ∧
      Sum.inr n ∈ Topology.WithScott.ofScott S)}

/-- `cantorClosedSet` is Scott-closed in `Topology.WithScott (Set CantorGen)`. -/
theorem isClosed_cantorClosedSet : IsClosed cantorClosedSet := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed
    (α := Topology.WithScott (Set CantorGen))]
  refine ⟨fun S₁ S₂ h₁₂ hS₂ n ⟨hnl, hnr⟩ ↦ hS₂ n ⟨h₁₂ hnl, h₁₂ hnr⟩,
    fun D hDsub hDne hDdir S hDlub n ⟨hnl, hnr⟩ ↦ ?_⟩
  have hSe : Topology.WithScott.ofScott S = ⋃ d ∈ D, Topology.WithScott.ofScott d := by
    have hDlub' : IsLUB (Topology.WithScott.ofScott '' D) (Topology.WithScott.ofScott S) :=
      ⟨by rintro _ ⟨d, hdD, rfl⟩; exact hDlub.1 hdD,
       fun B hB ↦ hDlub.2 fun d hdD ↦ hB ⟨d, hdD, rfl⟩⟩
    rw [hDlub'.unique (isLUB_sSup _), Set.sSup_eq_sUnion, Set.sUnion_eq_biUnion, Set.biUnion_image]
  rw [hSe, Set.mem_iUnion₂] at hnl hnr
  obtain ⟨d₁, hd₁D, hd₁l⟩ := hnl
  obtain ⟨d₂, hd₂D, hd₂r⟩ := hnr
  obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
  exact hDsub hdD n ⟨hd₁d hd₁l, hd₂d hd₂r⟩

/-- Canonical order isomorphism identifying the partial-function dcpo `ℕ → PartialBool` with
`ClosedScottSubdcpo cantorClosedSet`. -/
noncomputable def cantorPartialOrderIso :
    (ℕ → PartialBool) ≃o ClosedScottSubdcpo cantorClosedSet where
  toFun f :=
    ⟨Topology.WithScott.toScott ({g : CantorGen | match g with
      | Sum.inl n => f n = .ff
      | Sum.inr n => f n = .tt} : Set CantorGen),
     fun n ⟨hnl, hnr⟩ ↦ by
       simp only [Topology.WithScott.ofScott_toScott, Set.mem_ofPred_eq] at hnl hnr
       rw [hnl] at hnr; cases hnr⟩
  invFun y n := by
    classical
    exact if Sum.inl n ∈ Topology.WithScott.ofScott y.1 then .ff
      else if Sum.inr n ∈ Topology.WithScott.ofScott y.1 then .tt
      else .undef
  left_inv f := by
    classical
    refine funext fun n ↦ ?_
    dsimp only
    simp only [Topology.WithScott.ofScott_toScott, Set.mem_ofPred_eq]
    by_cases h0 : f n = .ff
    · simp [h0]
    · by_cases h1 : f n = .tt
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte]
        rcases hfn : f n with _ | _ | _
        · rfl
        · exact False.elim (h0 hfn)
        · exact False.elim (h1 hfn)
  right_inv y := by
    classical
    refine Subtype.ext ?_
    dsimp only
    rw [← Topology.WithScott.toScott_ofScott y.1]
    congr 1
    apply Set.ext; intro x
    simp only [Set.mem_ofPred_eq]
    cases x with
    | inl n =>
      dsimp only
      simp only [Topology.WithScott.ofScott_toScott]
      by_cases hl : Sum.inl n ∈ Topology.WithScott.ofScott y.1
      · simp [hl]
      · by_cases hr : Sum.inr n ∈ Topology.WithScott.ofScott y.1 <;> simp [hl, hr]
    | inr n =>
      dsimp only
      simp only [Topology.WithScott.ofScott_toScott]
      by_cases hl : Sum.inl n ∈ Topology.WithScott.ofScott y.1
      · simp only [hl, ↓reduceIte]
        exact ⟨fun h ↦ (by cases h), fun hr ↦ False.elim (y.2 n ⟨hl, hr⟩)⟩
      · by_cases hr : Sum.inr n ∈ Topology.WithScott.ofScott y.1 <;> simp [hl, hr]
  map_rel_iff' {f g} := by
    refine ⟨fun hfg n ↦ ?_, fun hfg x hx ↦ ?_⟩
    · change f n = .undef ∨ f n = g n
      rcases hfn : f n with _ | _ | _
      · exact Or.inl rfl
      · right
        have hmem : Sum.inl n ∈ Topology.WithScott.ofScott (Topology.WithScott.toScott
            ({g : CantorGen | match g with
              | Sum.inl m => f m = .ff
              | Sum.inr m => f m = .tt} : Set CantorGen)) := hfn
        have hmem' : g n = .ff := hfg hmem
        exact hmem'.symm
      · right
        have hmem : Sum.inr n ∈ Topology.WithScott.ofScott (Topology.WithScott.toScott
            ({g : CantorGen | match g with
              | Sum.inl m => f m = .ff
              | Sum.inr m => f m = .tt} : Set CantorGen)) := hfn
        have hmem' : g n = .tt := hfg hmem
        exact hmem'.symm
    · cases x with
      | inl n =>
        change f n = .ff at hx
        change g n = .ff
        rcases hfg n with h0 | heq
        · rw [h0] at hx; cases hx
        · rwa [← heq]
      | inr n =>
        change f n = .tt at hx
        change g n = .tt
        rcases hfg n with h0 | heq
        · rw [h0] at hx; cases hx
        · rwa [← heq]

/-- Consistency predicate on `F : Finset CantorGen`: `F` does not contain both `Sum.inl n` and
`Sum.inr n` for any `n : ℕ`. -/
def IsConsistentCantorFinset (F : Finset CantorGen) : Prop :=
  ∀ n : ℕ, ¬ (Sum.inl n ∈ F ∧ Sum.inr n ∈ F)

/-- Finite partial function `f_E : ℕ → PartialBool` associated to `E : Finset CantorGen`. -/
def cantorFinsetToPartial (E : Finset CantorGen) : ℕ → PartialBool :=
  fun n ↦ if Sum.inl n ∈ E then .ff else if Sum.inr n ∈ E then .tt else .undef

private lemma toScott_cantorFinsetToPartial_mono {A B : Finset CantorGen} (hAB : A ⊆ B)
    (hBc : IsConsistentCantorFinset B) :
    Topology.WithScott.toScott (cantorFinsetToPartial A) ≤
      Topology.WithScott.toScott (cantorFinsetToPartial B) := by
  intro n
  change cantorFinsetToPartial A n = .undef ∨ cantorFinsetToPartial A n = cantorFinsetToPartial B n
  dsimp [cantorFinsetToPartial]
  by_cases hl₁ : Sum.inl n ∈ A <;> by_cases hr₁ : Sum.inr n ∈ A
  · exact False.elim (hBc n ⟨hAB hl₁, hAB hr₁⟩)
  · simp [hl₁, hAB hl₁]
  · have hr₂ : Sum.inr n ∈ B := hAB hr₁
    by_cases hl₂ : Sum.inl n ∈ B
    · exact False.elim (hBc n ⟨hl₂, hr₂⟩)
    · simp [hl₁, hr₁, hl₂, hr₂]
  · simp [hl₁, hr₁]

private lemma toScott_cantorFinsetToPartial_le_iff {E : Finset CantorGen}
    (hEc : IsConsistentCantorFinset E) (f : ℕ → PartialBool) :
    Topology.WithScott.toScott (cantorFinsetToPartial E) ≤ Topology.WithScott.toScott f ↔
      (E : Set CantorGen) ⊆ Topology.WithScott.ofScott (cantorPartialOrderIso f).1 := by
  refine ⟨fun hle g hgE ↦ ?_, fun hEf n ↦ ?_⟩
  · have hg := Finset.mem_coe.mp hgE
    cases g with
    | inl n =>
      have hn := hle n
      change cantorFinsetToPartial E n = .undef ∨ cantorFinsetToPartial E n = f n at hn
      have hev : cantorFinsetToPartial E n = .ff := by simp [cantorFinsetToPartial, hg]
      rw [hev] at hn
      rcases hn with h0 | heq
      · cases h0
      · exact heq.symm
    | inr n =>
      have hn := hle n
      change cantorFinsetToPartial E n = .undef ∨ cantorFinsetToPartial E n = f n at hn
      by_cases hln : Sum.inl n ∈ E
      · exact False.elim (hEc n ⟨hln, hg⟩)
      · have hev : cantorFinsetToPartial E n = .tt := by
          simp [cantorFinsetToPartial, hln, hg]
        rw [hev] at hn
        rcases hn with h0 | heq
        · cases h0
        · exact heq.symm
  · change cantorFinsetToPartial E n = .undef ∨ cantorFinsetToPartial E n = f n
    dsimp [cantorFinsetToPartial]
    split_ifs with hl hr
    · exact Or.inr (hEf (Finset.mem_coe.mpr hl)).symm
    · exact Or.inr (hEf (Finset.mem_coe.mpr hr)).symm
    · exact Or.inl rfl

/-- Section $s : \mathcal{O}(\mathbb{N} \to 2_\bot) \to \mathcal{O}(\Sigma^G)$ from
Example `ex:cantor_embedding`, testing `V` on finite partial functions `cantorFinsetToPartial E`
for all consistent subsets `E ⊆ F`. -/
def cantorSection (V : TopologicalSpace.Opens (Topology.WithScott (ℕ → PartialBool))) :
    IdealisedMachine CantorGen :=
  ({ carrier := {x : (Finset CantorGen)ᵒᵈ |
      ∃ E ∈ (OrderDual.ofDual x : Finset CantorGen).powerset,
        IsConsistentCantorFinset E ∧ Topology.WithScott.toScott (cantorFinsetToPartial E) ∈ V}
     lower' := fun _ _ hle ⟨E, hEF, hEcons, hEV⟩ ↦
      ⟨E, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hEF).trans
        (OrderDual.ofDual_le_ofDual.mp hle)), hEcons, hEV⟩ } :
    LowerSet (Finset CantorGen)ᵒᵈ)

/-- Membership characterization of `cantorSection V`. -/
@[simp, grind =] theorem mem_cantorSection_iff
    (V : TopologicalSpace.Opens (Topology.WithScott (ℕ → PartialBool)))
    (F : Finset CantorGen) :
    F ∈ cantorSection V ↔
      ∃ E ∈ F.powerset, IsConsistentCantorFinset E ∧
        Topology.WithScott.toScott (cantorFinsetToPartial E) ∈ V := by
  dsimp [cantorSection]; exact Iff.rfl

/-- On any consistent finite set `F : Finset CantorGen`, `test(s(V) ∈ ⊞ F)` reduces to
evaluating `V` at `cantorFinsetToPartial F`. -/
theorem mem_cantorSection_iff_of_consistent
    (V : TopologicalSpace.Opens (Topology.WithScott (ℕ → PartialBool)))
    {F : Finset CantorGen} (hF : IsConsistentCantorFinset F) :
    Topology.WithScott.toScott (cantorSection V) ∈ boxOpen (F : Set CantorGen) ↔
      Topology.WithScott.toScott (cantorFinsetToPartial F) ∈ V := by
  rw [mem_boxOpen_finset_iff, mem_cantorSection_iff]
  refine ⟨?_, fun hFV ↦ ⟨F, Finset.mem_powerset.mpr (Finset.Subset.refl F), hF, hFV⟩⟩
  rintro ⟨E, hEF, _, hEV⟩
  exact (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen)
    (toScott_cantorFinsetToPartial_mono (Finset.mem_powerset.mp hEF) hF) hEV

/-- `cantorSection` is a section of restriction along `cantorPartialOrderIso`. -/
theorem mem_iff_cantorPartialOrderIso_mem_domainQuot
    (V : TopologicalSpace.Opens (Topology.WithScott (ℕ → PartialBool))) (f : ℕ → PartialBool) :
    Topology.WithScott.toScott f ∈ V ↔
      cantorPartialOrderIso f ∈ domainQuot cantorClosedSet (cantorSection V) := by
  rw [mem_domainQuot_iff]
  refine ⟨fun hfV ↦ ?_, fun ⟨F, ⟨E, hEF, hEc, hEV⟩, hFf⟩ ↦
    (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen)
      ((toScott_cantorFinsetToPartial_le_iff hEc f).mpr
        ((Finset.coe_subset.mpr (Finset.mem_powerset.mp hEF)).trans hFf)) hEV⟩
  let D : Set (Topology.WithScott (ℕ → PartialBool)) :=
    {d | ∃ E : Finset CantorGen, IsConsistentCantorFinset E ∧
      (E : Set CantorGen) ⊆ Topology.WithScott.ofScott (cantorPartialOrderIso f).1 ∧
      Topology.WithScott.toScott (cantorFinsetToPartial E) = d}
  have hDne : D.Nonempty :=
    ⟨Topology.WithScott.toScott (cantorFinsetToPartial ∅), ∅, fun _ h ↦ by simp at h, by simp, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨E₁, _, hE₁f, rfl⟩ _ ⟨E₂, _, hE₂f, rfl⟩
    classical
    have hUsub : ((E₁ ∪ E₂ : Finset CantorGen) : Set CantorGen) ⊆
        Topology.WithScott.ofScott (cantorPartialOrderIso f).1 := by
      rw [Finset.coe_union]; exact Set.union_subset hE₁f hE₂f
    have hUcons : IsConsistentCantorFinset (E₁ ∪ E₂) := fun n ⟨hl, hr⟩ ↦
      (cantorPartialOrderIso f).2 n ⟨hUsub (Finset.mem_coe.mpr hl), hUsub (Finset.mem_coe.mpr hr)⟩
    exact ⟨Topology.WithScott.toScott (cantorFinsetToPartial (E₁ ∪ E₂)),
      ⟨E₁ ∪ E₂, hUcons, hUsub, rfl⟩,
      toScott_cantorFinsetToPartial_mono Finset.subset_union_left hUcons,
      toScott_cantorFinsetToPartial_mono Finset.subset_union_right hUcons⟩
  have hDlub : IsLUB D (Topology.WithScott.toScott f) := by
    refine ⟨by rintro _ ⟨E, hEc, hEf, rfl⟩
               exact (toScott_cantorFinsetToPartial_le_iff hEc f).mpr hEf,
      fun b hb n ↦ ?_⟩
    change f n = .undef ∨ f n = Topology.WithScott.ofScott b n
    cases hfn : f n
    · exact Or.inl rfl
    · have hle := hb ⟨{Sum.inl n}, fun _ ⟨_, hr⟩ ↦ by simp at hr,
        fun g hg ↦ by obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hg); exact hfn,
        rfl⟩ n
      change cantorFinsetToPartial {Sum.inl n} n = .undef ∨
        cantorFinsetToPartial {Sum.inl n} n = Topology.WithScott.ofScott b n at hle
      have hev : cantorFinsetToPartial {Sum.inl n} n = .ff := by
        simp [cantorFinsetToPartial]
      rw [hev] at hle
      rcases hle with h0 | heq
      · cases h0
      · exact Or.inr heq
    · have hle := hb ⟨{Sum.inr n}, fun _ ⟨hl, _⟩ ↦ by simp at hl,
        fun g hg ↦ by obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hg); exact hfn,
        rfl⟩ n
      change cantorFinsetToPartial {Sum.inr n} n = .undef ∨
        cantorFinsetToPartial {Sum.inr n} n = Topology.WithScott.ofScott b n at hle
      have hev : cantorFinsetToPartial {Sum.inr n} n = .tt := by
        simp [cantorFinsetToPartial]
      rw [hev] at hle
      rcases hle with h0 | heq
      · cases h0
      · exact Or.inr heq
  have hVboth :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp V.isOpen
  obtain ⟨_, ⟨E, hEc, hEf, rfl⟩, hEV⟩ := (dirSupInaccOn_univ.mp hVboth.2) hDne hDdir hDlub hfV
  exact ⟨E, ⟨E, Finset.mem_powerset.mpr (Finset.Subset.refl E), hEc, hEV⟩, hEf⟩

/-! ### Section 4.3: Prefix poset presentation (`ex:cantor_prefix`) -/

/-- Finite binary prefixes $2^* = \mathrm{List}\,\mathrm{Bool}$ equipped with the prefix order. -/
@[ext]
structure BinaryPrefix where
  /-- Underlying list of Boolean digits. -/
  bits : List Bool
  deriving DecidableEq

/-- Prefix partial order `p ≤ q ↔ p.bits <+: q.bits` on `BinaryPrefix` (so `BinaryPrefixᵒᵈ`
carries the reverse prefix order). -/
instance instPartialOrderBinaryPrefix : PartialOrder BinaryPrefix where
  le p q := p.bits <+: q.bits
  lt p q := p.bits <+: q.bits ∧ ¬ q.bits <+: p.bits
  le_refl p := List.prefix_refl p.bits
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ hpq hqp := BinaryPrefix.ext
    (List.IsPrefix.eq_of_length hpq (le_antisymm hpq.length_le hqp.length_le))
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Presentation relations on `Order.FreePosetFrame BinaryPrefixᵒᵈ` (`ex:cantor_prefix`):
incomparable prefixes meet to `⊥`, and $\ell_{p \# [false]} \vee \ell_{p \# [true]} = \ell_p$. -/
def prefixCantorRel :
    Set (Order.FreePosetFrame BinaryPrefixᵒᵈ × Order.FreePosetFrame BinaryPrefixᵒᵈ) :=
  {r | (∃ p q : BinaryPrefix, ¬ (p ≤ q) ∧ ¬ (q ≤ p) ∧
          r = (Order.FreePosetFrame.of (OrderDual.toDual p) ⊓
               Order.FreePosetFrame.of (OrderDual.toDual q), ⊥)) ∨
        (∃ p : BinaryPrefix,
          r = (Order.FreePosetFrame.of (OrderDual.toDual ⟨p.bits ++ [false]⟩) ⊔
               Order.FreePosetFrame.of (OrderDual.toDual ⟨p.bits ++ [true]⟩),
               Order.FreePosetFrame.of (OrderDual.toDual p)))}

/-- Closure presentation relations on `Order.FreePosetFrame BinaryPrefixᵒᵈ`:
incomparable prefixes meet to `⊥`. -/
def prefixCantorClosureRel :
    Set (Order.FreePosetFrame BinaryPrefixᵒᵈ × Order.FreePosetFrame BinaryPrefixᵒᵈ) :=
  {r | ∃ p q : BinaryPrefix, ¬ (p ≤ q) ∧ ¬ (q ≤ p) ∧
    r = (Order.FreePosetFrame.of (OrderDual.toDual p) ⊓
         Order.FreePosetFrame.of (OrderDual.toDual q), ⊥)}

/-- Basic clopen cylinder in `ℕ → Bool` of sequences beginning with prefix `p : BinaryPrefix`. -/
def prefixGenOpen (p : BinaryPrefix) : TopologicalSpace.Opens (ℕ → Bool) where
  carrier := {x : ℕ → Bool | ∀ (k : ℕ) (hk : k < p.bits.length), x k = p.bits[k]}
  is_open' := by
    have heq : {x : ℕ → Bool | ∀ (k : ℕ) (hk : k < p.bits.length), x k = p.bits[k]} =
        ⋂ (k : Fin p.bits.length), (fun x : ℕ → Bool ↦ x k.1) ⁻¹' {p.bits[k.1]} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1)

private lemma prefix_comparable_of_common_ext {p q : BinaryPrefix} {x : ℕ → Bool}
    (hp : ∀ (k : ℕ) (hk : k < p.bits.length), x k = p.bits[k])
    (hq : ∀ (k : ℕ) (hk : k < q.bits.length), x k = q.bits[k]) :
    p ≤ q ∨ q ≤ p := by
  by_cases hlen : p.bits.length ≤ q.bits.length
  · left; refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
    have hiq : i < q.bits.length := lt_of_lt_of_le hi hlen
    rw [List.getElem?_eq_getElem hiq]
    exact congrArg some ((hq i hiq).symm.trans (hp i hi))
  · right; refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
    have hip : i < p.bits.length := lt_of_lt_of_le hi (Nat.le_of_not_ge hlen)
    rw [List.getElem?_eq_getElem hip]
    exact congrArg some ((hp i hip).symm.trans (hq i hi))

private def prefixGenOrderHom : BinaryPrefixᵒᵈ →o TopologicalSpace.Opens (ℕ → Bool) where
  toFun p := prefixGenOpen (OrderDual.ofDual p)
  monotone' p q hpq x hx k hk := by
    have hpref : (OrderDual.ofDual q).bits <+: (OrderDual.ofDual p).bits := hpq
    rw [hx k (lt_of_lt_of_le hk hpref.length_le)]
    exact (hpref.getElem hk).symm

/-- Evaluation frame homomorphism from `(Order.FrameCon.generate prefixCantorRel).Quotient` to
`TopologicalSpace.Opens (ℕ → Bool)`. -/
noncomputable def prefixCantorEvalHom :
    FrameHom (Order.FrameCon.generate prefixCantorRel).Quotient
      (TopologicalSpace.Opens (ℕ → Bool)) := by
  have hflat : Order.FreePosetFrame.IsFlat prefixGenOrderHom := by
    rw [Order.FreePosetFrame.isFlat_iff]
    refine ⟨top_unique fun x _ ↦ ?_, fun p q x ⟨hxp, hxq⟩ ↦ ?_⟩
    · rw [Opens.mem_iSup]; exact ⟨OrderDual.toDual ⟨[]⟩, fun k hk ↦ by simp at hk⟩
    · rw [Opens.mem_iSup]
      rcases prefix_comparable_of_common_ext hxp hxq with hpq | hqp
      · refine ⟨q, ?_⟩; rw [Opens.mem_iSup]
        exact ⟨⟨OrderDual.toDual_le_toDual.mpr hpq, Set.mem_Iic.mpr le_rfl⟩, hxq⟩
      · refine ⟨p, ?_⟩; rw [Opens.mem_iSup]
        exact ⟨⟨Set.mem_Iic.mpr le_rfl, OrderDual.toDual_le_toDual.mpr hqp⟩, hxp⟩
  refine (Order.FrameCon.generate prefixCantorRel).lift
    (Order.FreePosetFrame.lift prefixGenOrderHom hflat) ?_
  have hle : Order.FrameCon.generate prefixCantorRel ≤
      Order.FrameCon.ker (Order.FreePosetFrame.lift prefixGenOrderHom hflat) := by
    refine Order.FrameCon.generate_le_iff.mpr ?_
    rintro r (⟨p, q, hnpq, hnqp, rfl⟩ | ⟨p, rfl⟩)
    · refine (Order.FrameCon.ker_apply _ _ _).mpr ?_
      simp only [map_inf, Order.FreePosetFrame.lift_of, prefixGenOrderHom, map_bot]
      ext x; change x ∈ prefixGenOpen p ∧ x ∈ prefixGenOpen q ↔ False
      simp only [prefixGenOpen, Opens.mem_mk, Set.mem_ofPred_eq, iff_false, not_and]
      intro hxp hxq
      rcases prefix_comparable_of_common_ext hxp hxq with hpq | hqp
      · exact hnpq hpq
      · exact hnqp hqp
    · refine (Order.FrameCon.ker_apply _ _ _).mpr ?_
      simp only [map_sup, Order.FreePosetFrame.lift_of, prefixGenOrderHom]
      ext x
      change x ∈ prefixGenOpen ⟨p.bits ++ [false]⟩ ∨ x ∈ prefixGenOpen ⟨p.bits ++ [true]⟩ ↔
        x ∈ prefixGenOpen p
      simp only [prefixGenOpen, Opens.mem_mk, Set.mem_ofPred_eq, List.length_append,
        List.length_singleton]
      refine ⟨?_, fun hxp ↦ ?_⟩
      · rintro (hf | ht) k hk
        · have h1 := hf k (Nat.lt_succ_of_lt hk); rwa [List.getElem_append_left hk] at h1
        · have h1 := ht k (Nat.lt_succ_of_lt hk); rwa [List.getElem_append_left hk] at h1
      · cases hxb : x p.bits.length
        · left; intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · rw [List.getElem_append_left hk']; exact hxp k hk'
          · simp [hxb]
        · right; intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · rw [List.getElem_append_left hk']; exact hxp k hk'
          · simp [hxb]
  exact fun a b hab ↦ (Order.FrameCon.ker_apply _ a b).mp (hle a b hab)

/-- **`N`-padding finite cover criterion (`ex:cantor_prefix`)**: for a finite set
`P : Finset BinaryPrefix` of prefixes of length `≤ N`, their join in the prefix presentation
covers $2^\mathbb{N}$ iff every binary string `w` of length `N` has a prefix `p ∈ P`. -/
theorem prefixCantor_finiteCover_iff (P : Finset BinaryPrefix) (N : ℕ)
    (hN : ∀ p ∈ P, p.bits.length ≤ N) :
    ((Order.FrameCon.generate prefixCantorRel).mkHom
        (⨆ p ∈ P, Order.FreePosetFrame.of (OrderDual.toDual p)) = ⊤) ↔
      ∀ w : BinaryPrefix, w.bits.length = N → ∃ p ∈ P, p ≤ w := by
  refine ⟨fun hcov w hwN ↦ ?_, fun hpad ↦ top_unique ?_⟩
  · let x : ℕ → Bool := fun k ↦ w.bits.getD k false
    have hx : x ∈ prefixCantorEvalHom ((Order.FrameCon.generate prefixCantorRel).mkHom
        (⨆ p ∈ P, Order.FreePosetFrame.of (OrderDual.toDual p))) := by
      rw [hcov, map_top]; trivial
    rw [← FrameHom.comp_apply, map_iSup₂, Opens.mem_iSup] at hx; obtain ⟨p, hxP⟩ := hx
    rw [Opens.mem_iSup] at hxP; obtain ⟨hpP, hxp'⟩ := hxP
    dsimp [prefixCantorEvalHom] at hxp'
    rw [Order.FrameCon.lift_mkHom, Order.FreePosetFrame.lift_of] at hxp'
    refine ⟨p, hpP, List.prefix_iff_getElem?.mpr fun k hk ↦ ?_⟩
    have hkw : k < w.bits.length := hwN ▸ lt_of_lt_of_le hk (hN p hpP)
    have h2 : x k = w.bits[k] := by
      dsimp [x]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkw]; rfl
    rw [List.getElem?_eq_getElem hkw]
    exact congrArg some (h2.symm.trans (hxp' k hk))
  · suffices hstep : ∀ (d : ℕ) (hd : d ≤ N) (u : BinaryPrefix), u.bits.length = N - d →
        (∀ w : BinaryPrefix, w.bits.length = N → u ≤ w → ∃ p ∈ P, p ≤ w) →
        (Order.FrameCon.generate prefixCantorRel).mkHom
            (Order.FreePosetFrame.of (OrderDual.toDual u)) ≤
          (Order.FrameCon.generate prefixCantorRel).mkHom
            (⨆ p ∈ P, Order.FreePosetFrame.of (OrderDual.toDual p)) by
      have h0 := hstep N le_rfl ⟨[]⟩ (by simp) fun w hwN _ ↦ hpad w hwN
      have htop_nil : Order.FreePosetFrame.of (OrderDual.toDual (⟨[]⟩ : BinaryPrefix)) = ⊤ := by
        ext v; simp only [Order.FreePosetFrame.mem_of_iff, Order.FreePosetFrame.mem_top, iff_true]
        exact List.nil_prefix
      rwa [htop_nil, map_top] at h0
    intro d
    induction d with
    | zero =>
      intro _ u huN hpu
      obtain ⟨p, hpP, hpu'⟩ := hpu u (by simpa using huN) (le_refl u)
      have hle_of : Order.FreePosetFrame.of (OrderDual.toDual u) ≤
          Order.FreePosetFrame.of (OrderDual.toDual p) :=
        Order.FreePosetFrame.of.monotone (OrderDual.toDual_le_toDual.mpr hpu')
      exact (OrderHomClass.mono (Order.FrameCon.generate prefixCantorRel).mkHom hle_of).trans
        (OrderHomClass.mono (Order.FrameCon.generate prefixCantorRel).mkHom
          (le_iSup₂ (f := fun p' (_ : p' ∈ P) ↦ Order.FreePosetFrame.of (OrderDual.toDual p'))
            p hpP))
    | succ d ih =>
      intro hdN u hud hpu
      have hsplit :
          (Order.FrameCon.generate prefixCantorRel).mkHom
              (Order.FreePosetFrame.of (OrderDual.toDual ⟨u.bits ++ [false]⟩)) ⊔
            (Order.FrameCon.generate prefixCantorRel).mkHom
              (Order.FreePosetFrame.of (OrderDual.toDual ⟨u.bits ++ [true]⟩)) =
          (Order.FrameCon.generate prefixCantorRel).mkHom
            (Order.FreePosetFrame.of (OrderDual.toDual u)) := by
        rw [← map_sup, Order.FrameCon.mkHom_apply, Order.FrameCon.mkHom_apply]
        exact Order.FrameCon.sound
          (Order.FrameCon.rel_generate_of_mem (R := prefixCantorRel) (Or.inr ⟨u, rfl⟩))
      rw [← hsplit]
      refine sup_le ?_ ?_
      · exact ih (Nat.le_of_succ_le hdN) ⟨u.bits ++ [false]⟩ (by simp [hud]; omega)
          fun w hwN hufw ↦ hpu w hwN
            (List.IsPrefix.trans (⟨[false], rfl⟩ : u.bits <+: u.bits ++ [false]) hufw)
      · exact ih (Nat.le_of_succ_le hdN) ⟨u.bits ++ [true]⟩ (by simp [hud]; omega)
          fun w hwN hutw ↦ hpu w hwN
            (List.IsPrefix.trans (⟨[true], rfl⟩ : u.bits <+: u.bits ++ [true]) hutw)

/-- Pairwise prefix-compatibility of a finite set `F : Finset BinaryPrefix`. -/
def IsConsistentPrefixFinset (F : Finset BinaryPrefix) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≤ q ∨ q ≤ p

private def longestPrefixAux : List BinaryPrefix → BinaryPrefix → BinaryPrefix
  | [], acc => acc
  | a :: t, acc => longestPrefixAux t (if acc.bits.length ≤ a.bits.length then a else acc)

private lemma longestPrefixAux_mem (l : List BinaryPrefix) (init : BinaryPrefix) :
    longestPrefixAux l init ∈ init :: l := by
  induction l generalizing init with
  | nil => simp [longestPrefixAux]
  | cons a t ih =>
    dsimp only [longestPrefixAux]
    split_ifs with hlen
    · exact List.mem_cons_of_mem init (ih a)
    · rcases List.mem_cons.mp (ih init) with h | ht
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem init (List.mem_cons_of_mem a ht)

private lemma longestPrefixAux_length_ge (l : List BinaryPrefix) (init : BinaryPrefix) :
    init.bits.length ≤ (longestPrefixAux l init).bits.length ∧
      ∀ p ∈ l, p.bits.length ≤ (longestPrefixAux l init).bits.length := by
  induction l generalizing init with
  | nil => simp [longestPrefixAux]
  | cons a t ih =>
    dsimp only [longestPrefixAux]
    split_ifs with hlen
    · obtain ⟨h1, h2⟩ := ih a
      refine ⟨hlen.trans h1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with h | hpt
      · rw [h]; exact h1
      · exact h2 p hpt
    · obtain ⟨h1, h2⟩ := ih init
      refine ⟨h1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with h | hpt
      · rw [h]; exact (Nat.le_of_not_ge hlen).trans h1
      · exact h2 p hpt

/-- Longest prefix in `insert ⟨[]⟩ F` (representing the meet $\bigwedge_{p \in F} \ell_p$ when
`F` is pairwise prefix-compatible). -/
noncomputable def prefixFinsetMeet (F : Finset BinaryPrefix) : BinaryPrefix :=
  longestPrefixAux F.toList ⟨[]⟩

/-- When `F : Finset BinaryPrefix` is pairwise prefix-compatible, every `q ∈ F` satisfies
`q ≤ prefixFinsetMeet F`. -/
theorem le_prefixFinsetMeet_of_consistent {F : Finset BinaryPrefix}
    (hF : IsConsistentPrefixFinset F) {q : BinaryPrefix} (hqF : q ∈ F) :
    q ≤ prefixFinsetMeet F := by
  have hmem : prefixFinsetMeet F ∈ (⟨[]⟩ :: F.toList) := longestPrefixAux_mem F.toList ⟨[]⟩
  have hlen : q.bits.length ≤ (prefixFinsetMeet F).bits.length :=
    (longestPrefixAux_length_ge F.toList ⟨[]⟩).2 q (Finset.mem_toList.mpr hqF)
  rcases List.mem_cons.mp hmem with hnil | hmF
  · rw [hnil] at hlen ⊢
    have hq0 : q = ⟨[]⟩ := BinaryPrefix.ext
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
    rw [hq0]
  · rcases hF q hqF (prefixFinsetMeet F) (Finset.mem_toList.mp hmF) with hqp | hpq
    · exact hqp
    · exact (BinaryPrefix.ext (List.IsPrefix.eq_of_length hpq
        (le_antisymm hpq.length_le hlen))) ▸ le_refl q

/-- Factored test `test(s(m) ∈ ⊞ F)` for
`V : TopologicalSpace.Opens (Topology.WithScott (Order.Ideal BinaryPrefix))` in the prefix poset
model (`ex:cantor_prefix`). -/
def prefixTest (F : Finset BinaryPrefix)
    (V : TopologicalSpace.Opens (Topology.WithScott (Order.Ideal BinaryPrefix))) : Prop :=
  ∀ p : BinaryPrefix, (∀ q ∈ F, q ≤ p) → Topology.WithScott.toScott (Order.Ideal.principal p) ∈ V

/-- Explicit computational equivalence for `prefixTest` (line 771 of `main.tex`): if `F` is
inconsistent ($\bigwedge F = 0$), `prefixTest F V` is `True`; otherwise $\bigwedge F = \ell_p$ with
`p = prefixFinsetMeet F`, and `prefixTest F V` holds iff `toScott (Ideal.principal p) ∈ V`. -/
theorem prefixTest_iff (F : Finset BinaryPrefix)
    (V : TopologicalSpace.Opens (Topology.WithScott (Order.Ideal BinaryPrefix)))
    [Decidable (IsConsistentPrefixFinset F)] :
    prefixTest F V ↔
      if IsConsistentPrefixFinset F then
        Topology.WithScott.toScott (Order.Ideal.principal (prefixFinsetMeet F)) ∈ V
      else True := by
  split_ifs with hF
  · refine ⟨fun h ↦ h (prefixFinsetMeet F) fun q hqF ↦ le_prefixFinsetMeet_of_consistent hF hqF,
      fun hpV p hpF ↦ ?_⟩
    have hle : Topology.WithScott.toScott (Order.Ideal.principal (prefixFinsetMeet F)) ≤
        Topology.WithScott.toScott (Order.Ideal.principal p) := by
      intro x hx
      change x ∈ Order.Ideal.principal (prefixFinsetMeet F) at hx
      change x ∈ Order.Ideal.principal p
      rw [Order.Ideal.mem_principal] at hx ⊢
      rcases List.mem_cons.mp (longestPrefixAux_mem F.toList ⟨[]⟩) with hnil | hmF
      · change prefixFinsetMeet F = ⟨[]⟩ at hnil
        rw [hnil] at hx; exact le_trans hx List.nil_prefix
      · exact le_trans hx (hpF (prefixFinsetMeet F) (Finset.mem_toList.mp hmF))
    exact (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen) hle hpV
  · simp only [iff_true]
    intro p hpF
    exfalso; apply hF
    intro q₁ hq₁ q₂ hq₂
    exact List.prefix_or_prefix_of_prefix (hpF q₁ hq₁) (hpF q₂ hq₂)

/-! ### Section 4.3: Closed interval `[0, 1]` (`ex:closed_interval`) -/

/-- Generating rational subintervals `{(a, b) | a, b ∈ ℚ, 0 ≤ a < b ≤ 1}` for `[0, 1]`. -/
abbrev RatOpenInterval : Type :=
  {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

/-- Basic open subset of `Set.Icc (0 : ℝ) 1` associated to `I : RatOpenInterval` (with endpoint-open
convention at `0` when `I.1.1 = 0` and at `1` when `I.1.2 = 1`). -/
def ratIntervalOpen (I : RatOpenInterval) :
    TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1) where
  carrier := {x : Set.Icc (0 : ℝ) 1 |
    (I.1.1 = 0 ∨ (I.1.1 : ℝ) < x.1) ∧ (I.1.2 = 1 ∨ x.1 < (I.1.2 : ℝ))}
  is_open' := by
    have h1 : IsOpen {x : Set.Icc (0 : ℝ) 1 | I.1.1 = 0 ∨ (I.1.1 : ℝ) < x.1} := by
      by_cases h0 : I.1.1 = 0
      · simp [h0]
      · simp only [h0, false_or]; exact isOpen_lt continuous_const continuous_subtype_val
    have h2 : IsOpen {x : Set.Icc (0 : ℝ) 1 | I.1.2 = 1 ∨ x.1 < (I.1.2 : ℝ)} := by
      by_cases h1' : I.1.2 = 1
      · simp [h1']
      · simp only [h1', false_or]; exact isOpen_lt continuous_subtype_val continuous_const
    exact h1.inter h2

/-- Canonical continuous embedding `Set.Icc (0 : ℝ) 1 → Topology.WithScott (Set RatOpenInterval)`
sending `x` to the set of generating rational intervals containing `x`. -/
def ratIntervalEmbed (x : Set.Icc (0 : ℝ) 1) : Topology.WithScott (Set RatOpenInterval) :=
  Topology.WithScott.toScott {I : RatOpenInterval | x ∈ ratIntervalOpen I}

/-- Continuity of `ratIntervalEmbed`. -/
theorem continuous_ratIntervalEmbed : Continuous ratIntervalEmbed := by
  rw [continuous_def]
  intro V hVopen
  obtain ⟨U, hUeq⟩ := (Order.powersetScottOpensOrderIso RatOpenInterval).surjective ⟨V, hVopen⟩
  have hV_eq : V = (Order.powersetScottOpensOrderIso RatOpenInterval U :
      Set (Topology.WithScott (Set RatOpenInterval))) := congrArg SetLike.coe hUeq.symm
  rw [hV_eq]
  have hpre : ratIntervalEmbed ⁻¹'
      (Order.powersetScottOpensOrderIso RatOpenInterval U :
        Set (Topology.WithScott (Set RatOpenInterval))) =
      ⋃ (F : Finset RatOpenInterval) (_ : OrderDual.toDual F ∈ U),
        ⋂ I ∈ F, (ratIntervalOpen I : Set (Set.Icc (0 : ℝ) 1)) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Order.powersetScottOpensOrderIso_apply,
      ratIntervalEmbed, Topology.WithScott.ofScott_toScott, Set.mem_iUnion, Set.mem_iInter,
      exists_prop]
    exact ⟨fun ⟨F, hFU, hFsub⟩ ↦ ⟨F, hFU, fun I hIF ↦ hFsub (Finset.mem_coe.mpr hIF)⟩,
      fun ⟨F, hFU, hxF⟩ ↦ ⟨F, hFU, fun I hIF ↦ hxF I (Finset.mem_coe.mp hIF)⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun F ↦ isOpen_iUnion fun _ ↦
    F.finite_toSet.isOpen_biInter fun I _ ↦ (ratIntervalOpen I).isOpen

/-- Injectivity of `ratIntervalEmbed` on `Set.Icc (0 : ℝ) 1`. -/
theorem injective_ratIntervalEmbed : Function.Injective ratIntervalEmbed := by
  intro x y hxy
  by_contra hne
  have hset : {I : RatOpenInterval | x ∈ ratIntervalOpen I} =
      {I : RatOpenInterval | y ∈ ratIntervalOpen I} :=
    congrArg Topology.WithScott.ofScott hxy
  have hsep : ∀ (a b : Set.Icc (0 : ℝ) 1), a.1 < b.1 →
      ∃ I : RatOpenInterval, a ∈ ratIntervalOpen I ∧ b ∉ ratIntervalOpen I := by
    intro a b hab
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    have hq0 : (0 : ℚ) < q := by exact_mod_cast lt_of_le_of_lt a.2.1 haq
    have hq1 : q < 1 := by exact_mod_cast lt_of_lt_of_le hqb b.2.2
    refine ⟨⟨(0, q), le_rfl, hq0, hq1.le⟩, ⟨Or.inl rfl, Or.inr haq⟩, fun ⟨_, hbr⟩ ↦ ?_⟩
    rcases hbr with hqeq | hbq
    · exact ne_of_lt hq1 hqeq
    · exact not_lt_of_ge hqb.le hbq
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · obtain ⟨I, hxI, hyI⟩ := hsep x y hlt
    have hyI' : y ∈ ratIntervalOpen I := by
      change I ∈ {J : RatOpenInterval | y ∈ ratIntervalOpen J}; rw [← hset]; exact hxI
    exact hyI hyI'
  · exact hne (Subtype.ext heq)
  · obtain ⟨I, hyI, hxI⟩ := hsep y x hgt
    have hxI' : x ∈ ratIntervalOpen I := by
      change I ∈ {J : RatOpenInterval | x ∈ ratIntervalOpen J}; rw [hset]; exact hyI
    exact hxI hxI'

/-- Compactness of the frame of opens `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`. -/
theorem isCompactElement_top_opens_Icc_zero_one :
    IsCompactElement (⊤ : TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)) := by
  classical
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  intro 𝒮 u h𝒮ne h𝒮dir h𝒮lub htu
  have hcov : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆
      ⋃ (V : 𝒮), (V.1 : Set (Set.Icc (0 : ℝ) 1)) := fun x _ ↦ by
    have hx : x ∈ u := by rw [top_unique htu]; trivial
    rw [← h𝒮lub.sSup_eq, Opens.mem_sSup] at hx; obtain ⟨V, hV𝒮, hxV⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨V, hV𝒮⟩, hxV⟩
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover
    (fun V : 𝒮 ↦ (V.1 : Set (Set.Icc (0 : ℝ) 1))) (fun V ↦ V.1.isOpen) hcov
  obtain ⟨V₀, hV₀𝒮, hV₀ub⟩ := exists_finset_ub_of_directedOn h𝒮ne h𝒮dir T
  refine ⟨V₀, hV₀𝒮, fun x _ ↦ ?_⟩
  have hxt' := hTcov (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hxt'
  obtain ⟨t, htT, hxt⟩ := hxt'
  exact hV₀ub t htT hxt

/-- Characteristic generalized point $p_F \in \Sigma^G$ halting precisely on the rational
intervals `I ∈ F` (`ex:closed_interval`, line 654). -/
def ratIntervalPrincipalPoint (F : Finset RatOpenInterval) :
    Topology.WithScott (Set RatOpenInterval) :=
  Topology.WithScott.toScott (F : Set RatOpenInterval)

/-- Testing `m ∈ boxOpen (F : Set RatOpenInterval)` is equivalent to evaluating the Scott open
`Order.powersetScottOpensOrderIso RatOpenInterval m` at `ratIntervalPrincipalPoint F`. -/
theorem mem_boxOpen_ratInterval_iff (F : Finset RatOpenInterval)
    (m : IdealisedMachine RatOpenInterval) :
    Topology.WithScott.toScott m ∈ boxOpen (F : Set RatOpenInterval) ↔
      ratIntervalPrincipalPoint F ∈ Order.powersetScottOpensOrderIso RatOpenInterval m := by
  rw [mem_boxOpen_finset_iff, Order.powersetScottOpensOrderIso_apply RatOpenInterval m]
  simp only [ratIntervalPrincipalPoint, Topology.WithScott.ofScott_toScott, Finset.coe_subset]
  exact ⟨fun hFm ↦ ⟨F, hFm, Finset.Subset.refl F⟩, fun ⟨F', hF'm, hsub⟩ ↦ m.mem_of_subset hF'm hsub⟩

end Papers.arxiv_2209_11339
