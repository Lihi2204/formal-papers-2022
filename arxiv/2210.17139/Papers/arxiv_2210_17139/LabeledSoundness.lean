module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.SequentDefs

/-!
# Soundness of Labeled and Refined Sequent Calculi on Relational Forests

This module formalizes soundness of $\mathbf{L}_\Sigma(\mathcal{A})$ and
$\mathbf{L}^*_\Sigma(\mathcal{A})$ on relational forests together with the 3-world cyclic
counterexample from Section 3 of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics
via Structural Refinement"* (`arXiv:2210.17139v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.relsSat_lift_of_isRelForest`: Kripke monotonicity lifting along any
  relational forest.
* `Papers.arxiv_2210_17139.hasPropPath_sound`: Semantic soundness of grammar-recognized
  propagation paths.
* `Papers.arxiv_2210_17139.lcalcDeriv_sound_of_isRelForest`,
  `Papers.arxiv_2210_17139.lcalcDeriv_empty_sound`,
  `Papers.arxiv_2210_17139.rcalcDeriv_sound_of_isRelForest`: Soundness of labeled and refined
  sequent calculi on relational forests and empty relational backgrounds.
* `Papers.arxiv_2210_17139.ThreeWorld`,
  `Papers.arxiv_2210_17139.cyclic_sequent_counterexample`: Concrete 3-world bi-relational
  countermodel showing that soundness fails on cyclic relational graphs.

## Source correspondence

* `thm:calc-sound` (`body-3.tex:186`) -> `lcalcDeriv_sound_of_isRelForest`,
  `lcalcDeriv_empty_sound`, `rcalcDeriv_sound_of_isRelForest`, `cyclic_sequent_counterexample`

## Formalization Notes

See `README.md#formalization-notes` for the relational-forest restriction on soundness of
$(\supset_r)$ in `thm:calc-sound` (`body-3.tex:186`), witnessed by
`cyclic_sequent_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v w

private theorem multiset_cons_eq_add_cases_snd {α : Type*} {a : α} {s t₁ t₂ : Multiset α}
    (h : a ::ₘ s = t₁ + t₂) :
    (∃ u, t₁ = a ::ₘ u ∧ s = u + t₂) ∨ (∃ u, t₂ = a ::ₘ u ∧ s = t₁ + u) := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self a s) with h₁ | h₂
  · rcases Multiset.exists_cons_of_mem h₁ with ⟨u, rfl⟩
    rw [Multiset.cons_add] at h; exact Or.inl ⟨u, rfl, (Multiset.cons_inj_right a).mp h⟩
  · rcases Multiset.exists_cons_of_mem h₂ with ⟨u, rfl⟩
    rw [Multiset.add_cons] at h; exact Or.inr ⟨u, rfl, (Multiset.cons_inj_right a).mp h⟩

/-- Kripke monotonicity lifting along a relational forest: if `R` is a relational forest satisfied
by an interpretation `I` and `I w₀ ≤ u₀`, then `I` can be lifted pointwise to an interpretation
`I'` satisfying `I' w₀ = u₀`, `∀ z, I z ≤ I' z`, and `RelsSat M I' R`. -/
theorem relsSat_lift_of_isRelForest {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {R : Multiset (RelAtom L α)} (hF : IsRelForest R) :
    ∀ (I : L → W), RelsSat M I R → ∀ (w₀ : L) (u₀ : W), I w₀ ≤ u₀ →
      ∃ I' : L → W, I' w₀ = u₀ ∧ (∀ z, I z ≤ I' z) ∧ RelsSat M I' R := by
  classical
  have updR : ∀ {I₁ : L → W} {R₀ : Multiset (RelAtom L α)} {a : L} {a₀ : W},
      a ∉ labelsRel R₀ → RelsSat M I₁ R₀ → RelsSat M (Function.update I₁ a a₀) R₀ := by
    intro I₁ R₀ a a₀ ha hR r hr
    have h1 : r.src ≠ a := fun h => ha ⟨r, hr, Or.inl h.symm⟩
    have h2 : r.tgt ≠ a := fun h => ha ⟨r, hr, Or.inr h.symm⟩
    simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hR r hr
  induction hF with
  | empty =>
    intro I _ w₀ u₀ hle
    exact ⟨Function.update I w₀ u₀, by simp, fun z => by
      by_cases hz : z = w₀; · subst hz; simpa using hle
      · simp [hz], fun _ hr => by cases hr⟩
  | @add_leaf_tgt R w u x _ hu hne ih =>
    intro I hsat w₀ u₀ hle
    have hrel := hsat ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)
    have hsatR : RelsSat M I R := fun r hr => hsat r (Multiset.mem_cons_of_mem hr)
    by_cases hwu : w₀ = u
    · subst hwu
      rcases M.f1 x (I w) (I w₀) u₀ hrel hle with ⟨w', hww', hw'u₀⟩
      rcases ih I hsatR w w' hww' with ⟨I₁, hI₁w, hI₁le, hI₁R⟩
      refine ⟨Function.update I₁ w₀ u₀, by simp, fun z => by
        by_cases hz : z = w₀; · subst hz; simpa using hle
        · simp [hz, hI₁le z], fun r hr => (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [Function.update_of_ne hne, hI₁w] using hw'u₀)
          (updR hu hI₁R r)⟩
    · rcases ih I hsatR w₀ u₀ hle with ⟨I₁, hI₁w₀, hI₁le, hI₁R⟩
      rcases M.f2 x (I w) (I₁ w) (I u) (hI₁le w) hrel with ⟨u', hu'rel, huu'⟩
      refine ⟨Function.update I₁ u u', by simp [hwu, hI₁w₀], fun z => by
        by_cases hz : z = u; · subst hz; simpa using huu'
        · simp [hz, hI₁le z], fun r hr => (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [Function.update_of_ne hne] using hu'rel)
          (updR hu hI₁R r)⟩
  | @add_leaf_src R w u x _ hw hne ih =>
    intro I hsat w₀ u₀ hle
    have hrel := hsat ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)
    have hsatR : RelsSat M I R := fun r hr => hsat r (Multiset.mem_cons_of_mem hr)
    by_cases hww : w₀ = w
    · subst hww
      rcases M.f2 x (I w₀) u₀ (I u) hle hrel with ⟨u', hu'rel, huu'⟩
      rcases ih I hsatR u u' huu' with ⟨I₁, hI₁u, hI₁le, hI₁R⟩
      refine ⟨Function.update I₁ w₀ u₀, by simp, fun z => by
        by_cases hz : z = w₀; · subst hz; simpa using hle
        · simp [hz, hI₁le z], fun r hr => (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [Function.update_of_ne hne.symm, hI₁u] using hu'rel)
          (updR hw hI₁R r)⟩
    · rcases ih I hsatR w₀ u₀ hle with ⟨I₁, hI₁w₀, hI₁le, hI₁R⟩
      rcases M.f1 x (I w) (I u) (I₁ u) hrel (hI₁le u) with ⟨w', hww', hw'rel⟩
      refine ⟨Function.update I₁ w w', by simp [hww, hI₁w₀], fun z => by
        by_cases hz : z = w; · subst hz; simpa using hww'
        · simp [hz, hI₁le z], fun r hr => (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [Function.update_of_ne hne.symm] using hw'rel)
          (updR hw hI₁R r)⟩
  | @dup R r₀ hr₀ _ ih =>
    intro I hsat w₀ u₀ hle
    rcases ih I (fun r hr => hsat r (Multiset.mem_cons_of_mem hr)) w₀ u₀ hle with
      ⟨I', h₁, h₂, h₃⟩
    exact ⟨I', h₁, h₂, fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ h₃ r₀ hr₀) (h₃ r)⟩
  | @conv_dup R r₀ hr₀ _ ih =>
    intro I hsat w₀ u₀ hle
    rcases ih I (fun r hr => hsat r (Multiset.mem_cons_of_mem hr)) w₀ u₀ hle with
      ⟨I', h₁, h₂, h₃⟩
    exact ⟨I', h₁, h₂, fun r hr => (Multiset.mem_cons.mp hr).elim
      (fun h => h ▸ (M.f3 r₀.char (I' r₀.src) (I' r₀.tgt)).mp (h₃ r₀ hr₀)) (h₃ r)⟩

private def IsSemForestOn {W P α L : Type*} [Preorder W] (M : BiRelModel W P α)
    (R : Multiset (RelAtom L α)) : Prop :=
  ∃ F : Multiset (RelAtom L α), IsRelForest F ∧ labelsRel F ⊆ labelsRel R ∧
    ∀ I : L → W, RelsSat M I F ↔ RelsSat M I R

private theorem isSemForestOn_add_fresh_tgt {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {R : Multiset (RelAtom L α)} {w u : L} {x : ModalChar α}
    (hS : IsSemForestOn M R) (hu : u ∉ labelsRel R) (hne : w ≠ u) :
    IsSemForestOn M (⟨w, x, u⟩ ::ₘ R) := by
  rcases hS with ⟨F, hF, hsub, heq⟩
  refine ⟨⟨w, x, u⟩ ::ₘ F, .add_leaf_tgt hF (fun h => hu (hsub h)) hne, ?_, fun I => ?_⟩
  · simp only [labelsRel_cons]; exact Set.union_subset_union_right _ hsub
  · constructor <;> intro h r hr <;> rcases Multiset.mem_cons.mp hr with rfl | hr'
    · exact h _ (Multiset.mem_cons_self _ _)
    · exact (heq I).mp (fun r₁ hr₁ => h r₁ (Multiset.mem_cons_of_mem hr₁)) r hr'
    · exact h _ (Multiset.mem_cons_self _ _)
    · exact (heq I).mpr (fun r₁ hr₁ => h r₁ (Multiset.mem_cons_of_mem hr₁)) r hr'

private theorem isSemForestOn_add_implied {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {R : Multiset (RelAtom L α)} {r₀ : RelAtom L α}
    (hS : IsSemForestOn M R)
    (himp : ∀ I : L → W, RelsSat M I R → M.rel r₀.char (I r₀.src) (I r₀.tgt)) :
    IsSemForestOn M (r₀ ::ₘ R) := by
  rcases hS with ⟨F, hF, hsub, heq⟩
  exact ⟨F, hF, Set.Subset.trans hsub (by simp), fun I =>
    ⟨fun hFsat r hr => (Multiset.mem_cons.mp hr).elim
      (fun h => h ▸ himp I ((heq I).mp hFsat)) ((heq I).mp hFsat r),
     fun hsat => (heq I).mpr fun r hr => hsat r (Multiset.mem_cons_of_mem hr)⟩⟩

private theorem relsSat_relChain {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {I : L → W} {s : List (ModalChar α)} {w u : L}
    {R_s : Multiset (RelAtom L α)} (hc : RelChain s w u R_s) (hsat : RelsSat M I R_s) :
    M.relStr s (I w) (I u) := by
  induction hc with
  | nil _ => rfl
  | cons _ ih =>
    exact ⟨_, hsat _ (Multiset.mem_cons_self _ _),
      ih fun r hr => hsat r (Multiset.mem_cons_of_mem hr)⟩

/-- Soundness of propagation paths: if `RelsSat M I R` and `HasPropPath 𝒜 R x w u` in a
bi-relational $(\Sigma, \mathcal{A})$-model `M`, then `M.rel x (I w) (I u)`. -/
theorem hasPropPath_sound {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {𝒜 : Set (AxiomSchema α)} (hM : IsExtModel 𝒜 M)
    {I : L → W} {R : Multiset (RelAtom L α)} (hsat : RelsSat M I R)
    {x : ModalChar α} {w u : L} (hp : HasPropPath 𝒜 R x w u) :
    M.rel x (I w) (I u) := by
  rcases hp with ⟨π, hπG, hπL⟩
  have hrelπ : ∀ {a b : L} (p : PropPath L α a b),
      p.InGraph (propGraph R) → M.relStr p.toStr (I a) (I b) := by
    intro a b p hpG
    induction p with
    | emp _ => rfl
    | step y p ih =>
      rcases hpG with ⟨⟨r, hr, hr₁ | hr₂⟩, hp'⟩
      · cases hr₁; exact ⟨_, hsat r hr, ih hp'⟩
      · cases hr₂; exact ⟨_, (M.f3 r.char (I r.src) (I r.tgt)).mp (hsat r hr), ih hp'⟩
  exact (M.relStr_singleton x (I w) (I u)).mp (relStr_of_grammarDerives hM hπL (hrelπ π hπG))

/-- Eliminating a formula-free isolated relational component in the combined calculus
$\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$. -/
private theorem lrcalcDerivAt_drop_isolated {L P α : Type*} {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {R_bad R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {A : Formula P α} (S : Set L),
      (∀ r ∈ R_bad, r.src ∈ S ∧ r.tgt ∈ S) → (∀ r ∈ R, r.src ∉ S ∧ r.tgt ∉ S) →
      (∀ lf ∈ Γ, lf.label ∉ S) → v ∉ S →
      LRCalcDerivAt 𝒜 h ⟨R_bad + R, Γ, v, A⟩ → ∃ k ≤ h, LRCalcDerivAt 𝒜 k ⟨R, Γ, v, A⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R_bad R Γ v A S hbad hgood hΓ hv hd
    have hpath_drop : ∀ {x : ModalChar α} {w u : L},
        w ∉ S → HasPropPath 𝒜 (R_bad + R) x w u → u ∉ S ∧ HasPropPath 𝒜 R x w u := by
      rintro x w u hwS ⟨π, hπG, hπL⟩
      have haux : ∀ {a b : L} (p : PropPath L α a b),
          a ∉ S → p.InGraph (propGraph (R_bad + R)) → b ∉ S ∧ p.InGraph (propGraph R) := by
        intro a b p ha hp
        induction p with
        | emp _ => exact ⟨ha, trivial⟩
        | @step w₁ v₁ u₁ y p ihp =>
          rcases hp with ⟨⟨r, hr, hre⟩, hp'⟩
          rcases Multiset.mem_add.mp hr with hrb | hrg
          · rcases hre with hre | hre <;> cases hre
            · exact False.elim (ha (hbad r hrb).1)
            · exact False.elim (ha (hbad r hrb).2)
          · have hnext : v₁ ∉ S := by
              rcases hre with hre | hre <;> cases hre
              · exact (hgood r hrg).2
              · exact (hgood r hrg).1
            rcases ihp hnext hp' with ⟨hb, hpR⟩; exact ⟨hb, ⟨⟨r, hrg, hre⟩, hpR⟩⟩
      rcases haux π hwS hπG with ⟨huS, hπR⟩; exact ⟨huS, ⟨π, hπR, hπL⟩⟩
    generalize hΛ : (LabeledSequent.mk (R_bad + R) Γ v A) = Λ at hd
    cases hd with
    | id _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | botL _ _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ w u _ x _ hser hfresh d =>
      cases hΛ
      have huBad : u ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u ∉ labelsCtx Γ := fun hu => hfresh (Or.inl (Or.inr hu))
      have huv : u ≠ v := fun hu => hfresh (Or.inr (by simp [hu]))
      by_cases hwS : w ∈ S
      · rw [← Multiset.cons_add] at d
        rcases ih h' (Nat.lt_succ_self _) (insert u S)
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨Or.inr hwS, Or.inl rfl⟩)
              (fun hr' => ⟨Or.inr (hbad r hr').1, Or.inr (hbad r hr').2⟩))
            (fun r hr => ⟨fun h => h.elim (fun h => huR ⟨r, hr, Or.inl h.symm⟩) (hgood r hr).1,
              fun h => h.elim (fun h => huR ⟨r, hr, Or.inr h.symm⟩) (hgood r hr).2⟩)
            (fun lf hlf h => h.elim (fun h => huΓ ⟨lf, hlf, h.symm⟩) (hΓ lf hlf))
            (fun h => h.elim (fun h => huv h.symm) hv) d with ⟨k, hk, dk⟩
        exact ⟨k, le_trans hk (Nat.le_succ _), dk⟩
      · let S' : Set L := S \ {u}
        rw [← Multiset.add_cons] at d
        rcases ih h' (Nat.lt_succ_self _) S'
            (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
              ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
            (fun r hr => (Multiset.mem_cons.mp hr).elim
              (fun h => by subst h; exact ⟨fun hS => hwS hS.1, fun hS => hS.2 rfl⟩)
              (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
            (fun lf hlf hS => hΓ lf hlf hS.1) (fun hS => hv hS.1) d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser
          (fun h => h.elim (fun h => h.elim huR huΓ)
            (fun h => huv (Set.mem_singleton_iff.mp h))) dk⟩
    | @orL h₁ h₂ _ Γ₀ w _ A₀ B₀ _ d₁ d₂ =>
      cases hΛ
      have hwS : w ∉ S := hΓ ⟨w, A₀.or B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₁ with
        ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₂ with
        ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ _ A₂ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) S hbad hgood hΓ hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
    | @orR₂ h' _ _ _ A₁ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) S hbad hgood hΓ hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
    | @andL h' _ Γ₀ w _ A₀ B₀ _ d =>
      cases hΛ
      have hwS : w ∉ S := hΓ ⟨w, A₀.and B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih h' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) fun h =>
            (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) S hbad hgood hΓ hv d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) S hbad hgood hΓ hv d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ Γ₀ w _ A₀ B₀ _ d₁ d₂ =>
      cases hΛ
      have hwS : w ∉ S := hΓ ⟨w, A₀.imp B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) S hbad hgood hΓ hwS d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₂ with
        ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ _ _ d =>
      cases hΛ
      rcases ih h' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hv) (hΓ lf)) hv d with
        ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w u _ x A₀ _ hfresh d =>
      cases hΛ
      have hwS : w ∉ S := hΓ ⟨w, A₀.dia x⟩ (Multiset.mem_cons_self _ _)
      have huBad : u ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u ∉ labelsCtx (⟨w, A₀.dia x⟩ ::ₘ Γ₀) := fun hu => hfresh (Or.inl (Or.inr hu))
      have huv : u ≠ v := fun hu => hfresh (Or.inr (by simp [hu]))
      let S' : Set L := S \ {u}
      rw [← Multiset.add_cons] at d
      rcases ih h' (Nat.lt_succ_self _) S'
          (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
            ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
          (fun r hr => (Multiset.mem_cons.mp hr).elim
            (fun h => by subst h; exact ⟨fun hS => hwS hS.1, fun hS => hS.2 rfl⟩)
            (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
          (fun lf hlf => (Multiset.mem_cons.mp hlf).elim
            (fun h => by subst h; exact fun hS => hS.2 rfl)
            (fun hlf' hS => hΓ lf (Multiset.mem_cons_of_mem hlf') hS.1))
          (fun hS => hv hS.1) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaL
        (fun h => h.elim (fun h => h.elim huR huΓ) (fun h => huv (Set.mem_singleton_iff.mp h))) dk⟩
    | @diaR h' R₀ _ w u x _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR_eq, rfl, rfl, rfl⟩
      rcases multiset_cons_eq_add_cases_snd hR_eq.symm with
        ⟨_, rfl, _⟩ | ⟨R', rfl, hR⟩
      · exact False.elim (hv (hbad ⟨v, x, u⟩ (Multiset.mem_cons_self _ _)).1)
      · rw [hR, ← Multiset.add_cons] at d
        rcases ih h' (Nat.lt_succ_self _) S hbad hgood hΓ
            (hgood ⟨v, x, u⟩ (Multiset.mem_cons_self _ _)).2 d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ w u x _ hfresh d =>
      cases hΛ
      have huBad : u ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u ∉ labelsCtx Γ := fun hu => hfresh (Or.inl (Or.inr hu))
      have huw : u ≠ v := fun hu => hfresh (Or.inr (by simp [hu]))
      let S' : Set L := S \ {u}
      rw [← Multiset.add_cons] at d
      rcases ih h' (Nat.lt_succ_self _) S'
          (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
            ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
          (fun r hr => (Multiset.mem_cons.mp hr).elim
            (fun h => by subst h; exact ⟨fun hS => hv hS.1, fun hS => hS.2 rfl⟩)
            (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
          (fun lf hlf hS => hΓ lf hlf hS.1) (fun hS => hS.2 rfl) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR
        (fun h => h.elim (fun h => h.elim huR huΓ) (fun h => huw (Set.mem_singleton_iff.mp h))) dk⟩
    | @boxL h' R₀ Γ₀ w u _ x A₀ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR_eq, rfl, rfl, rfl⟩
      have hwS : w ∉ S := hΓ ⟨w, A₀.box x⟩ (Multiset.mem_cons_self _ _)
      rcases multiset_cons_eq_add_cases_snd hR_eq.symm with
        ⟨_, rfl, _⟩ | ⟨R', rfl, hR⟩
      · exact False.elim (hwS (hbad ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)).1)
      · have hwu := hgood ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)
        rw [hR, ← Multiset.add_cons] at d
        rcases ih h' (Nat.lt_succ_self _) S hbad hgood
            (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) fun h =>
              (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwu.2)
                (fun h' => hΓ lf (Multiset.mem_cons_of_mem h'))) hv d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' _ R_s _ s x w u _ _ hipa hchain hsub d =>
      cases hΛ
      have hchain_split : ∀ {s' : List (ModalChar α)} {a b : L} {Q : Multiset (RelAtom L α)},
          RelChain s' a b Q → (∀ r ∈ Q, r ∈ R_bad + R) →
          (a ∈ S ∧ b ∈ S ∧ ∀ r ∈ Q, r ∈ R_bad) ∨ (a ∉ S ∧ b ∉ S ∧ ∀ r ∈ Q, r ∈ R) := by
        intro s' a b Q hc hQ
        induction hc with
        | nil z =>
          by_cases hz : z ∈ S
          · exact Or.inl ⟨hz, hz, fun _ hr => by cases hr⟩
          · exact Or.inr ⟨hz, hz, fun _ hr => by cases hr⟩
        | @cons y t a₀ b₀ c₀ Q' _ ihc =>
          have hmem₀ := hQ _ (Multiset.mem_cons_self _ _)
          rcases ihc (fun r hr => hQ r (Multiset.mem_cons_of_mem hr)) with
            ⟨hbS, hcS, hQ'bad⟩ | ⟨hbS, hcS, hQ'good⟩
          · rcases Multiset.mem_add.mp hmem₀ with h1 | h2
            · exact Or.inl ⟨(hbad _ h1).1, hcS, fun r hr =>
                (Multiset.mem_cons.mp hr).elim (fun h => h ▸ h1) (hQ'bad r)⟩
            · exact False.elim ((hgood _ h2).2 hbS)
          · rcases Multiset.mem_add.mp hmem₀ with h1 | h2
            · exact False.elim (hbS (hbad _ h1).2)
            · exact Or.inr ⟨(hgood _ h2).1, hcS, fun r hr =>
                (Multiset.mem_cons.mp hr).elim (fun h => h ▸ h2) (hQ'good r)⟩
      rcases hchain_split hchain hsub with ⟨hwS, huS, _⟩ | ⟨hwS, huS, hRsR⟩
      · rw [← Multiset.cons_add] at d
        rcases ih h' (Nat.lt_succ_self _) S
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨hwS, huS⟩) (hbad r))
            hgood hΓ hv d with ⟨k, hk, dk⟩
        exact ⟨k, le_trans hk (Nat.le_succ _), dk⟩
      · rw [← Multiset.add_cons] at d
        rcases ih h' (Nat.lt_succ_self _) S hbad
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨hwS, huS⟩) (hgood r))
            hΓ hv d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa hchain hRsR dk⟩
    | @convR h' R₀ _ w u _ x _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR_eq, rfl, rfl, rfl⟩
      rcases multiset_cons_eq_add_cases_snd hR_eq.symm with
        ⟨R_bad', rfl, hR⟩ | ⟨R', rfl, hR⟩
      · have hwu := hbad ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)
        rw [hR, ← Multiset.cons_add, ← Multiset.cons_add] at d
        rcases ih h' (Nat.lt_succ_self _) S
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨hwu.2, hwu.1⟩) (hbad r))
            hgood hΓ hv d with ⟨k, hk, dk⟩
        exact ⟨k, le_trans hk (Nat.le_succ _), dk⟩
      · have hwu := hgood ⟨w, x, u⟩ (Multiset.mem_cons_self _ _)
        rw [hR, ← Multiset.add_cons, ← Multiset.add_cons] at d
        rcases ih h' (Nat.lt_succ_self _) S hbad
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨hwu.2, hwu.1⟩) (hgood r))
            hΓ hv d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩
    | @propDia h' _ _ _ _ _ _ hp d =>
      cases hΛ
      rcases hpath_drop hv hp with ⟨huS, hp'⟩
      rcases ih h' (Nat.lt_succ_self _) S hbad hgood hΓ huS d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propDia hp' dk⟩
    | @propBox h' _ Γ₀ w u _ x A₀ _ hp d =>
      cases hΛ
      have hwS : w ∉ S := hΓ ⟨w, A₀.box x⟩ (Multiset.mem_cons_self _ _)
      rcases hpath_drop hwS hp with ⟨huS, hp'⟩
      rcases ih h' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) fun h =>
            (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ huS)
              (fun h' => hΓ lf (Multiset.mem_cons_of_mem h'))) hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propBox hp' dk⟩

private theorem lrcalcDerivAt_sound_semForest {W P α L : Type*} [Preorder W]
    {M : BiRelModel W P α} {𝒜 : Set (AxiomSchema α)} (hM : IsExtModel 𝒜 M) :
    ∀ {h : ℕ} {Λ : LabeledSequent L P α},
      LRCalcDerivAt 𝒜 h Λ → IsSemForestOn M Λ.rels → ∀ I : L → W, SequentSat M I Λ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Λ hd hSF I hR hΓ
    cases hd with
    | id _ _ _ _ => exact hΓ ⟨_, .atom _⟩ (Multiset.mem_cons_self _ _)
    | botL _ _ _ _ _ => exact False.elim (hΓ ⟨_, .bot⟩ (Multiset.mem_cons_self _ _))
    | @serD h' R Γ w u v x A hser hfresh d =>
      have huR : u ∉ labelsRel R := fun h => hfresh (Or.inl (Or.inl h))
      have huΓ : u ∉ labelsCtx Γ := fun h => hfresh (Or.inl (Or.inr h))
      have huv : u ≠ v := fun h => hfresh (Or.inr (by simp [h]))
      by_cases hwu : w = u
      · subst hwu
        rcases lrcalcDerivAt_drop_isolated (R_bad := {⟨w, x, w⟩}) (R := R) ({w})
            (fun r hr => by rcases Multiset.mem_singleton.mp hr with rfl; exact ⟨rfl, rfl⟩)
            (fun r hr => ⟨fun h => huR ⟨r, hr, Or.inl h.symm⟩,
              fun h => huR ⟨r, hr, Or.inr h.symm⟩⟩)
            (fun lf hlf h => huΓ ⟨lf, hlf, h.symm⟩) (fun h => huv h.symm) (by simpa using d) with
          ⟨k, hk, dk⟩
        exact ih k (Nat.lt_succ_of_le hk) dk hSF I hR hΓ
      · rcases hM (.ser x) hser (I w) with ⟨u₀, hwu₀⟩
        let I' : L → W := Function.update I u u₀
        have hR' : RelsSat M I' (⟨w, x, u⟩ ::ₘ R) := fun r hr =>
          (Multiset.mem_cons.mp hr).elim
            (fun h => h ▸ by simpa [I', Function.update_of_ne hwu] using hwu₀)
            (fun hrR => by
              have h1 : r.src ≠ u := fun h => huR ⟨r, hrR, Or.inl h.symm⟩
              have h2 : r.tgt ≠ u := fun h => huR ⟨r, hrR, Or.inr h.symm⟩
              simpa [I', Function.update_of_ne h1, Function.update_of_ne h2] using hR r hrR)
        have hΓ' : CtxSat M I' Γ := fun lf hlf => by
          have h1 : lf.label ≠ u := fun h => huΓ ⟨lf, hlf, h.symm⟩
          simpa [I', Function.update_of_ne h1] using hΓ lf hlf
        simpa [I', Function.update_of_ne huv.symm] using
          ih h' (Nat.lt_succ_self _) d (isSemForestOn_add_fresh_tgt hSF huR hwu) I' hR' hΓ'
    | @orL h₁ h₂ _ Γ _ _ A B _ d₁ d₂ =>
      have hΓ' : CtxSat M I Γ := fun lf hlf => hΓ lf (Multiset.mem_cons_of_mem hlf)
      rcases hΓ ⟨_, A.or B⟩ (Multiset.mem_cons_self _ _) with hA | hB
      · exact ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ hSF I hR fun lf h =>
          (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hA) (hΓ' lf)
      · exact ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ hSF I hR fun lf h =>
          (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hB) (hΓ' lf)
    | @orR₁ h' _ _ _ _ _ d => exact Or.inl (ih h' (Nat.lt_succ_self _) d hSF I hR hΓ)
    | @orR₂ h' _ _ _ _ _ d => exact Or.inr (ih h' (Nat.lt_succ_self _) d hSF I hR hΓ)
    | @andL h' _ Γ _ _ A B _ d =>
      have hAB := hΓ ⟨_, A.and B⟩ (Multiset.mem_cons_self _ _)
      have hΓ' : CtxSat M I Γ := fun lf hlf => hΓ lf (Multiset.mem_cons_of_mem hlf)
      exact ih h' (Nat.lt_succ_self _) d hSF I hR fun lf h =>
        (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hAB.1) fun h =>
          (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hAB.2) (hΓ' lf)
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      exact ⟨ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ hSF I hR hΓ,
        ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ hSF I hR hΓ⟩
    | @impL h₁ h₂ _ Γ w _ A B _ d₁ d₂ =>
      have hA := ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ hSF I hR hΓ
      have hB := hΓ ⟨w, A.imp B⟩ (Multiset.mem_cons_self _ _) (I w) le_rfl hA
      have hΓ' : CtxSat M I Γ := fun lf hlf => hΓ lf (Multiset.mem_cons_of_mem hlf)
      exact ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ hSF I hR fun lf h =>
        (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hB) (hΓ' lf)
    | @impR h' _ Γ w A _ d =>
      intro u₀ hwu₀ hAu₀
      rcases hSF with ⟨F, hF, hsub, heq⟩
      rcases relsSat_lift_of_isRelForest hF I ((heq I).mpr hR) w u₀ hwu₀ with
        ⟨I', hI'w, hI'le, hI'F⟩
      exact hI'w ▸ ih h' (Nat.lt_succ_self _) d ⟨F, hF, hsub, heq⟩ I' ((heq I').mp hI'F)
        (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ (hI'w.symm ▸ hAu₀))
          (fun hlf => forces_persistence (hI'le lf.label) (hΓ lf hlf)))
    | @diaL h' R Γ w u v x A _ hfresh d =>
      have huR : u ∉ labelsRel R := fun h => hfresh (Or.inl (Or.inl h))
      have huΓ : u ∉ labelsCtx (⟨w, A.dia x⟩ ::ₘ Γ) := fun h => hfresh (Or.inl (Or.inr h))
      have huv : u ≠ v := fun h => hfresh (Or.inr (by simp [h]))
      have hwu : w ≠ u := fun h => huΓ ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩
      rcases hΓ ⟨w, A.dia x⟩ (Multiset.mem_cons_self _ _) with ⟨u₀, hwu₀, hAu₀⟩
      let I' : L → W := Function.update I u u₀
      have hR' : RelsSat M I' (⟨w, x, u⟩ ::ₘ R) := fun r hr =>
        (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [I', Function.update_of_ne hwu] using hwu₀)
          (fun hrR => by
            have h1 : r.src ≠ u := fun h => huR ⟨r, hrR, Or.inl h.symm⟩
            have h2 : r.tgt ≠ u := fun h => huR ⟨r, hrR, Or.inr h.symm⟩
            simpa [I', Function.update_of_ne h1, Function.update_of_ne h2] using hR r hrR)
      have hΓ' : CtxSat M I' (⟨u, A⟩ ::ₘ Γ) := fun lf hlf =>
        (Multiset.mem_cons.mp hlf).elim (fun h => h ▸ by simpa [I'] using hAu₀)
          (fun hlf' => by
            have h1 : lf.label ≠ u := fun h => huΓ ⟨lf, Multiset.mem_cons_of_mem hlf', h.symm⟩
            simpa [I', Function.update_of_ne h1] using hΓ lf (Multiset.mem_cons_of_mem hlf'))
      simpa [I', Function.update_of_ne huv.symm] using
        ih h' (Nat.lt_succ_self _) d (isSemForestOn_add_fresh_tgt hSF huR hwu) I' hR' hΓ'
    | @diaR h' _ _ w u x _ d =>
      exact ⟨I u, hR ⟨w, x, u⟩ (Multiset.mem_cons_self _ _),
        ih h' (Nat.lt_succ_self _) d hSF I hR hΓ⟩
    | @boxR h' R Γ w u x _ hfresh d =>
      intro w' u' hww' hrel'
      have huR : u ∉ labelsRel R := fun h => hfresh (Or.inl (Or.inl h))
      have huΓ : u ∉ labelsCtx Γ := fun h => hfresh (Or.inl (Or.inr h))
      have huw : u ≠ w := fun h => hfresh (Or.inr (by simp [h]))
      rcases hSF with ⟨F, hF, hsub, heq⟩
      rcases relsSat_lift_of_isRelForest hF I ((heq I).mpr hR) w w' hww' with
        ⟨I₁, hI₁w, hI₁le, hI₁F⟩
      let I' : L → W := Function.update I₁ u u'
      have hR' : RelsSat M I' (⟨w, x, u⟩ ::ₘ R) := fun r hr =>
        (Multiset.mem_cons.mp hr).elim
          (fun h => h ▸ by simpa [I', Function.update_of_ne huw.symm, hI₁w] using hrel')
          (fun hrR => by
            have h1 : r.src ≠ u := fun h => huR ⟨r, hrR, Or.inl h.symm⟩
            have h2 : r.tgt ≠ u := fun h => huR ⟨r, hrR, Or.inr h.symm⟩
            simpa [I', Function.update_of_ne h1, Function.update_of_ne h2] using
              (heq I₁).mp hI₁F r hrR)
      have hΓ' : CtxSat M I' Γ := fun lf hlf => by
        have h1 : lf.label ≠ u := fun h => huΓ ⟨lf, hlf, h.symm⟩
        simpa [I', Function.update_of_ne h1] using forces_persistence (hI₁le lf.label) (hΓ lf hlf)
      simpa [I'] using ih h' (Nat.lt_succ_self _) d
        (isSemForestOn_add_fresh_tgt ⟨F, hF, hsub, heq⟩ huR huw.symm) I' hR' hΓ'
    | @boxL h' _ _ w u _ x A _ d =>
      have hA := hΓ ⟨w, A.box x⟩ (Multiset.mem_cons_self _ _) (I w) (I u) le_rfl
        (hR ⟨w, x, u⟩ (Multiset.mem_cons_self _ _))
      exact ih h' (Nat.lt_succ_self _) d hSF I hR fun lf h =>
        (Multiset.mem_cons.mp h).elim
          (fun h' => h' ▸ hΓ ⟨w, A.box x⟩ (Multiset.mem_cons_self _ _))
          (fun h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hA)
            (fun h' => hΓ lf (Multiset.mem_cons_of_mem h')))
    | @ipaR h' R _ _ s x w u _ _ hipa hchain hsub d =>
      have himp : ∀ J : L → W, RelsSat M J R → M.rel x (J w) (J u) := fun J hJ =>
        hM (.ipa s x) hipa (J w) (J u) (relsSat_relChain hchain fun r hr => hJ r (hsub r hr))
      exact ih h' (Nat.lt_succ_self _) d (isSemForestOn_add_implied hSF himp) I
        (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ himp I hR) (hR r)) hΓ
    | @convR h' R _ w u _ x _ d =>
      have himp : ∀ J : L → W, RelsSat M J (⟨w, x, u⟩ ::ₘ R) → M.rel x.conv (J u) (J w) :=
        fun J hJ => (M.f3 x (J w) (J u)).mp (hJ ⟨w, x, u⟩ (Multiset.mem_cons_self _ _))
      exact ih h' (Nat.lt_succ_self _) d (isSemForestOn_add_implied hSF himp) I
        (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ himp I hR) (hR r)) hΓ
    | @propDia h' _ _ _ u _ _ hp d =>
      exact ⟨I u, hasPropPath_sound hM hR hp, ih h' (Nat.lt_succ_self _) d hSF I hR hΓ⟩
    | @propBox h' _ _ w u _ x A _ hp d =>
      have hA := hΓ ⟨w, A.box x⟩ (Multiset.mem_cons_self _ _) (I w) (I u) le_rfl
        (hasPropPath_sound hM hR hp)
      exact ih h' (Nat.lt_succ_self _) d hSF I hR fun lf h =>
        (Multiset.mem_cons.mp h).elim
          (fun h' => h' ▸ hΓ ⟨w, A.box x⟩ (Multiset.mem_cons_self _ _))
          (fun h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hA)
            (fun h' => hΓ lf (Multiset.mem_cons_of_mem h')))

private theorem lcalcDerivAt_to_lrcalc {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : LCalcDerivAt 𝒜 h Λ) : LRCalcDerivAt 𝒜 h Λ := by
  induction hd with
  | id R Γ w p => exact .id R Γ w p
  | botL R Γ w u A => exact .botL R Γ w u A
  | serD hser hfresh _ ih => exact .serD hser hfresh ih
  | orL _ _ ih₁ ih₂ => exact .orL ih₁ ih₂
  | orR₁ A₂ _ ih => exact .orR₁ A₂ ih
  | orR₂ A₁ _ ih => exact .orR₂ A₁ ih
  | andL _ ih => exact .andL ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | diaL hfresh _ ih => exact .diaL hfresh ih
  | diaR _ ih => exact .diaR ih
  | boxR hfresh _ ih => exact .boxR hfresh ih
  | boxL _ ih => exact .boxL ih
  | ipaR hipa hchain hsub _ ih => exact .ipaR hipa hchain hsub ih
  | convR _ ih => exact .convR ih

private theorem rcalcDerivAt_to_lrcalc {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : RCalcDerivAt 𝒜 h Λ) : LRCalcDerivAt 𝒜 h Λ := by
  induction hd with
  | id R Γ w p => exact .id R Γ w p
  | botL R Γ w u A => exact .botL R Γ w u A
  | serD hser hfresh _ ih => exact .serD hser hfresh ih
  | orL _ _ ih₁ ih₂ => exact .orL ih₁ ih₂
  | orR₁ A₂ _ ih => exact .orR₁ A₂ ih
  | orR₂ A₁ _ ih => exact .orR₂ A₁ ih
  | andL _ ih => exact .andL ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | diaL hfresh _ ih => exact .diaL hfresh ih
  | boxR hfresh _ ih => exact .boxR hfresh ih
  | propDia hp _ ih => exact .propDia hp ih
  | propBox hp _ ih => exact .propBox hp ih

/-- Soundness of $\mathbf{L}_\Sigma(\mathcal{A})$ for labeled sequents whose relational atoms form
a relational forest. -/
theorem lcalcDeriv_sound_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) (hd : LCalcDeriv 𝒜 Λ) : SequentValid 𝒜 Λ := by
  rcases hd with ⟨h, hd⟩
  exact fun W _ M hM I => lrcalcDerivAt_sound_semForest hM (lcalcDerivAt_to_lrcalc hd)
    ⟨_, hF, Set.Subset.rfl, fun _ => Iff.rfl⟩ I

/-- Soundness of $\mathbf{L}_\Sigma(\mathcal{A})$ for sequents with empty relational part and empty
context: derivability of $\vdash w : A$ implies $(\Sigma, \mathcal{A})$-validity of $A$. -/
theorem lcalcDeriv_empty_sound {L : Type w} {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {w : L} {A : Formula P α}
    (hd : LCalcDeriv 𝒜 ⟨0, 0, w, A⟩) : Valid 𝒜 A := by
  rcases hd with ⟨h, hd⟩
  exact fun W _ M hM u => lrcalcDerivAt_sound_semForest hM (lcalcDerivAt_to_lrcalc hd)
    ⟨0, .empty, Set.Subset.rfl, fun _ => Iff.rfl⟩ (fun _ => u)
    (fun _ hr => by cases hr) (fun _ hf => by cases hf)

/-- Soundness of the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$ for labeled
sequents whose relational atoms form a relational forest. -/
theorem rcalcDeriv_sound_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) (hd : RCalcDeriv 𝒜 Λ) : SequentValid 𝒜 Λ := by
  rcases hd with ⟨h, hd⟩
  exact fun W _ M hM I => lrcalcDerivAt_sound_semForest hM (rcalcDerivAt_to_lrcalc hd)
    ⟨_, hF, Set.Subset.rfl, fun _ => Iff.rfl⟩ I

/-- Three-world poset used to refute soundness of $(\supset_r)$ on cyclic relational graphs:
$w_0 \leq u$ and $w_0 \leq w_1$, with $u$ and $w_1$ incomparable. -/
inductive ThreeWorld : Type
  | w0 : ThreeWorld
  | u : ThreeWorld
  | w1 : ThreeWorld
  deriving DecidableEq, Repr

private def threeWorldLe : ThreeWorld → ThreeWorld → Prop
  | .w0, _ => True
  | .u, .u => True
  | .w1, .w1 => True
  | _, _ => False

private local instance instPreorderThreeWorld : Preorder ThreeWorld where
  le := threeWorldLe
  le_refl x := by cases x <;> trivial
  le_trans x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp [threeWorldLe] at h₁ h₂ ⊢

private def threeWorldModel (P α : Type*) : BiRelModel ThreeWorld P α where
  nonempty := ⟨.w0⟩
  rel _ x y := (x = .w0 ∧ y = .w0) ∨ (x = .u ∧ y = .w1) ∨ (x = .w1 ∧ y = .u)
  val
    | .u => Set.univ
    | _ => ∅
  f1 _ a b c hrel hbc := by
    cases a <;> cases b <;> cases c <;> simp [LE.le, threeWorldLe] at hrel hbc ⊢
  f2 _ a b c hab hrel := by
    cases a <;> cases b <;> cases c <;> simp [LE.le, threeWorldLe] at hab hrel ⊢
  f3 _ a b := by cases a <;> cases b <;> simp
  val_mono a b hab := by
    cases a <;> cases b <;> simp [LE.le, threeWorldLe, Set.Subset] at hab ⊢

/-- Polymorphic counterexample showing that for any label type `L`, atom type `P`, and modality
alphabet `α`, the cyclic sequent $w R_a w \vdash w : p \supset \langle a \rangle p$ is derivable in
both $\mathbf{L}_\Sigma(\emptyset)$ and $\mathbf{L}^*_\Sigma(\emptyset)$ yet is not
$(\Sigma, \emptyset)$-valid. -/
theorem cyclic_sequent_counterexample_poly {L P α : Type} (w : L) (p : P) (a : α) :
    let Λ : LabeledSequent L P α :=
      ⟨{⟨w, .fwd a, w⟩}, 0, w, (Formula.atom p).imp ((Formula.atom p).dia (.fwd a))⟩
    LCalcDeriv (∅ : Set (AxiomSchema α)) Λ ∧
    RCalcDeriv (∅ : Set (AxiomSchema α)) Λ ∧
    ¬ SequentValid (∅ : Set (AxiomSchema α)) Λ := by
  intro Λ
  refine ⟨⟨2, .impR (.diaR (.id _ _ _ _))⟩,
    ⟨2, .impR (rcalc_diaR_of_mem (Multiset.mem_singleton_self _) (.id _ _ _ _))⟩, ?_⟩
  intro hval
  have hsat := hval ThreeWorld (threeWorldModel P α) (by simp) (fun _ => .w0)
  have hR : RelsSat (threeWorldModel P α) (fun _ => .w0) Λ.rels := fun r hr => by
    rcases Multiset.mem_singleton.mp hr with rfl; exact Or.inl ⟨rfl, rfl⟩
  have hΓ : CtxSat (threeWorldModel P α) (fun _ => .w0) Λ.ctx := fun _ hf => by cases hf
  have hle : (ThreeWorld.w0 : ThreeWorld) ≤ .u := trivial
  have hu : Forces (threeWorldModel P α) .u (Formula.atom p) := Set.mem_univ p
  rcases hsat hR hΓ .u hle hu with ⟨v, hrel, hv⟩
  cases v <;> simp [threeWorldModel, forces_atom] at hrel hv

/-- Denumerable instantiation of `cyclic_sequent_counterexample_poly` over `L = ℕ`, `P = ℕ`, and
`α = ℕ`. -/
theorem cyclic_sequent_counterexample_nat :
    let Λ : LabeledSequent ℕ ℕ ℕ :=
      ⟨{⟨0, .fwd 0, 0⟩}, 0, 0, (Formula.atom 0).imp ((Formula.atom 0).dia (.fwd 0))⟩
    LCalcDeriv (∅ : Set (AxiomSchema ℕ)) Λ ∧
    RCalcDeriv (∅ : Set (AxiomSchema ℕ)) Λ ∧
    ¬ SequentValid (∅ : Set (AxiomSchema ℕ)) Λ :=
  cyclic_sequent_counterexample_poly 0 0 0

/-- Counterexample showing that the cyclic sequent
$w R_a w \vdash w : p \supset \langle a \rangle p$ is derivable in both
$\mathbf{L}_\Sigma(\emptyset)$ and $\mathbf{L}^*_\Sigma(\emptyset)$ yet is not
$(\Sigma, \emptyset)$-valid. -/
theorem cyclic_sequent_counterexample :
    let Λ : LabeledSequent Unit Unit Unit :=
      ⟨{⟨(), .fwd (), ()⟩}, 0, (), (Formula.atom ()).imp ((Formula.atom ()).dia (.fwd ()))⟩
    LCalcDeriv (∅ : Set (AxiomSchema Unit)) Λ ∧
    RCalcDeriv (∅ : Set (AxiomSchema Unit)) Λ ∧
    ¬ SequentValid (∅ : Set (AxiomSchema Unit)) Λ :=
  cyclic_sequent_counterexample_poly () () ()

end Papers.arxiv_2210_17139
