module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.NestedStructural

/-!
# Proof-Theoretic Properties of $\mathbf{N}^*_\Sigma(\mathcal{A})$ (Figure 7 and Theorem 10)

Formalizes the height-preserving structural rules of Figure 7 (`fig:structural-rules`) and the
four proof-theoretic properties of Theorem 10 (`thm:nested-properties`) for the nested calculus
$\mathbf{N}^*_\Sigma(\mathcal{A})$, proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2210_17139.FullSeq.addRoot`: Prepends an LHS-sequent to the root of a full
  nested sequent (used for the spine-medial rule).
* Claim 1 (Figure 7 hp-admissibility of $(\bot_r)$, $(n)$, and $(w)$):
  - `Papers.arxiv_2210_17139.ncalc_botR_hp_admiss_gen`,
    `Papers.arxiv_2210_17139.ncalc_botR_hp_admiss`
  - `Papers.arxiv_2210_17139.ncalc_nec_hp_admiss` (Figure 7 writes $[\Sigma]$ as shorthand for
    $(x)[\Sigma]$ for an arbitrary modal character $x$)
  - `Papers.arxiv_2210_17139.ncalc_wk_hp_admiss`
* Claim 2 (hp-invertibility of $(\lor_l)$, $(\land_l)$, $(\langle x \rangle_l)$, and $(p_{[x]})$):
  - `Papers.arxiv_2210_17139.ncalc_orIn_hp_invert`
  - `Papers.arxiv_2210_17139.ncalc_andIn_hp_invert`
  - `Papers.arxiv_2210_17139.ncalc_diaIn_hp_invert`
  - `Papers.arxiv_2210_17139.ncalc_propBox_hp_invert`,
    `Papers.arxiv_2210_17139.ncalc_propBox_equiv`
* Claim 3 (hp-invertibility of $(\supset_l)$ in the right premise):
  - `Papers.arxiv_2210_17139.ncalc_impIn_right_hp_invert`
* Claim 4 (Figure 7 hp-admissibility of $(m)$ and $(c)$):
  - `Papers.arxiv_2210_17139.ncalc_med_hp_admiss` (off-spine medial)
  - `Papers.arxiv_2210_17139.ncalc_med_spine_hp_admiss` (on-spine medial)
  - `Papers.arxiv_2210_17139.ncalc_ctr_hp_admiss`
* `Papers.arxiv_2210_17139.nested_properties`: Bundled statement of Theorem 10
  (`thm:nested-properties`).

## Source correspondence
* Figure 7 (`fig:structural-rules`), `body-5.tex:289-332`.
* Theorem 10 (`thm:nested-properties`), `body-5.tex:337-385`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2210_17139

/-! ### Local equation helpers and `FullSeq.addRoot` -/

private abbrev Rels (L α : Type*) := Multiset (RelAtom L α)
private abbrev Ctx (L P α : Type*) := Multiset (LabeledFormula L P α)

@[simp] private theorem relAtom_map_eq {L L' α : Type*} (f : L → L') (s : L) (x : ModalChar α)
    (t : L) : RelAtom.mapLabel f ⟨s, x, t⟩ = ⟨f s, x, f t⟩ := rfl
@[simp] private theorem lf_map_eq {L L' P α : Type*} (f : L → L') (w : L) (A : Formula P α) :
    LabeledFormula.mapLabel f ⟨w, A⟩ = ⟨f w, A⟩ := rfl
@[simp] private theorem seq_map_eq {L L' P α : Type*} (f : L → L') (R : Rels L α)
    (Γ : Ctx L P α) (q : L) (C : Formula P α) :
    LabeledSequent.mapLabel f ⟨R, Γ, q, C⟩ =
      ⟨R.map (RelAtom.mapLabel f), Γ.map (LabeledFormula.mapLabel f), f q, C⟩ := rfl
@[simp] private theorem prune_here_eq {P α : Type*} (Δ : LHSSeq P α) (A : Formula P α) :
    (FullSeq.here Δ A).prune = Δ := rfl
@[simp] private theorem prune_step_eq {P α : Type*} (Δ : LHSSeq P α) (x : ModalChar α)
    (S : FullSeq P α) : (FullSeq.step Δ x S).prune = Δ + .nest x S.prune := rfl
@[simp] private theorem lhsCtx_hole_fill {P α : Type*} (Δ₀ Δ : LHSSeq P α) :
    (LHSCtx.hole Δ₀).fill Δ = Δ₀ + Δ := rfl
@[simp] private theorem lhsCtx_step_fill {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : LHSCtx P α) (Δ : LHSSeq P α) : (LHSCtx.step Δ₀ x C).fill Δ = Δ₀ + .nest x (C.fill Δ) := rfl
@[simp] private theorem inputCtx_onSpineOut_fill {P α : Type*} (Δ₀ : LHSSeq P α) (B : Formula P α)
    (Δ : LHSSeq P α) : (InputCtx.onSpineOut Δ₀ B).fill Δ = .here (Δ₀ + Δ) B := rfl
@[simp] private theorem inputCtx_offSpineOut_fill {P α : Type*} (Δ₀ : LHSSeq P α)
    (y : ModalChar α) (lctx : LHSCtx P α) (B : Formula P α) (Δ : LHSSeq P α) :
    (InputCtx.offSpineOut Δ₀ y lctx B).fill Δ = .here (Δ₀ + .nest y (lctx.fill Δ)) B := rfl
@[simp] private theorem inputCtx_onSpineStep_fill {P α : Type*} (Δ₀ : LHSSeq P α)
    (x : ModalChar α) (S : FullSeq P α) (Δ : LHSSeq P α) :
    (InputCtx.onSpineStep Δ₀ x S).fill Δ = .step (Δ₀ + Δ) x S := rfl
@[simp] private theorem inputCtx_offSpineStep_fill {P α : Type*} (Δ₀ : LHSSeq P α)
    (y : ModalChar α) (lctx : LHSCtx P α) (x : ModalChar α) (S : FullSeq P α) (Δ : LHSSeq P α) :
    (InputCtx.offSpineStep Δ₀ y lctx x S).fill Δ = .step (Δ₀ + .nest y (lctx.fill Δ)) x S := rfl
@[simp] private theorem inputCtx_deeper_fill {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : InputCtx P α) (Δ : LHSSeq P α) :
    (InputCtx.deeper Δ₀ x C).fill Δ = .step Δ₀ x (C.fill Δ) := rfl

/-- Prepends an LHS-sequent $\Delta$ to the root of a full nested sequent $S$. -/
def FullSeq.addRoot {P α : Type*} (Δ : LHSSeq P α) : FullSeq P α → FullSeq P α
  | .here Δ₀ A => .here (Δ + Δ₀) A
  | .step Δ₀ x S => .step (Δ + Δ₀) x S

/-- Prepending $\Delta$ to a root-output sequent adds $\Delta$ to its root LHS-sequent. -/
@[simp] theorem FullSeq.addRoot_here {P α : Type*} (Δ Δ₀ : LHSSeq P α) (A : Formula P α) :
    (FullSeq.here Δ₀ A).addRoot Δ = .here (Δ + Δ₀) A := by rfl

/-- Prepending $\Delta$ to a stepped sequent adds $\Delta$ to its root LHS-sequent. -/
@[simp] theorem FullSeq.addRoot_step {P α : Type*} (Δ Δ₀ : LHSSeq P α) (x : ModalChar α)
    (S : FullSeq P α) : (FullSeq.step Δ₀ x S).addRoot Δ = .step (Δ + Δ₀) x S := by rfl

/-- Prepending the empty LHS-sequent $0$ to the root of $S$ leaves $S$ unchanged. -/
@[simp] theorem FullSeq.addRoot_zero {P α : Type*} (S : FullSeq P α) : S.addRoot 0 = S := by
  cases S <;> simp

/-- Pruning a root-extended full nested sequent prepends $\Delta$ to the pruned sequent. -/
@[simp] theorem FullSeq.prune_addRoot {P α : Type*} (Δ : LHSSeq P α) (S : FullSeq P α) :
    (S.addRoot Δ).prune = Δ + S.prune := by
  cases S <;> simp [add_assoc]

/-! ### Private tree-translation helpers -/

private theorem subst_self {L : Type*} [DecidableEq L] (u v : L) : substLabel u v v = u :=
  ite_eq_left_iff.mpr fun h => absurd rfl h

private theorem subst_ne {L : Type*} [DecidableEq L] {u v z : L} (h : z ≠ v) :
    substLabel u v z = z :=
  ite_eq_right_iff.mpr fun e => absurd e h

private theorem map_rels_subst_fresh {L α : Type*} [DecidableEq L] {u' u : L} {R : Rels L α}
    (hu : u ∉ labelsRel R) : R.map (RelAtom.mapLabel (substLabel u' u)) = R := by
  conv_rhs => rw [← Multiset.map_id R]
  refine Multiset.map_congr rfl fun r hr => ?_
  cases r with | mk s x t =>
    simp [subst_ne (fun e => hu ⟨⟨s, x, t⟩, hr, Or.inl e.symm⟩),
      subst_ne (fun e => hu ⟨⟨s, x, t⟩, hr, Or.inr e.symm⟩)]

private theorem map_ctx_subst_fresh {L P α : Type*} [DecidableEq L] {u' u : L} {Γ : Ctx L P α}
    (hu : u ∉ labelsCtx Γ) : Γ.map (LabeledFormula.mapLabel (substLabel u' u)) = Γ := by
  conv_rhs => rw [← Multiset.map_id Γ]
  refine Multiset.map_congr rfl fun lf hlf => ?_
  cases lf with | mk w A => simp [subst_ne (fun e => hu ⟨⟨w, A⟩, hlf, e.symm⟩)]

private theorem labelsRel_map {L₁ L₂ α : Type*} (f : L₁ → L₂) (R : Rels L₁ α) :
    labelsRel (R.map (RelAtom.mapLabel f)) = f '' labelsRel R := by
  ext z; constructor
  · rintro ⟨r, hr, hz⟩
    rcases Multiset.mem_map.mp hr with ⟨⟨s, x, t⟩, hr₀, rfl⟩
    rcases hz with rfl | rfl
    · exact ⟨s, ⟨⟨s, x, t⟩, hr₀, Or.inl rfl⟩, rfl⟩
    · exact ⟨t, ⟨⟨s, x, t⟩, hr₀, Or.inr rfl⟩, rfl⟩
  · rintro ⟨u, ⟨⟨s, x, t⟩, hr₀, hu⟩, rfl⟩
    refine ⟨RelAtom.mapLabel f ⟨s, x, t⟩, Multiset.mem_map_of_mem _ hr₀, ?_⟩
    rcases hu with rfl | rfl <;> simp

private theorem substLabel_injOn {L : Type*} [DecidableEq L] {v₁ v₂ : L} {s : Set L}
    (hv₁ : v₁ ∉ s \ {v₂}) : Set.InjOn (substLabel v₁ v₂) (insert v₂ s) := by
  intro a ha b hb hab
  by_cases ha₂ : a = v₂ <;> by_cases hb₂ : b = v₂
  · exact ha₂.trans hb₂.symm
  · rw [ha₂, subst_self, subst_ne hb₂] at hab
    exact absurd ⟨(Set.mem_insert_iff.mp hb).resolve_left hb₂, hb₂⟩ (hab ▸ hv₁)
  · rw [hb₂, subst_self, subst_ne ha₂] at hab
    exact absurd ⟨(Set.mem_insert_iff.mp ha).resolve_left ha₂, ha₂⟩ (hab.symm ▸ hv₁)
  · rwa [subst_ne ha₂, subst_ne hb₂] at hab

private theorem relatesLHSTree_mapLabel_inj {L₁ L₂ P α : Type*} {v : L₁} {Δ : LHSSeq P α}
    {R : Rels L₁ α} {Γ : Ctx L₁ P α} {f : L₁ → L₂} (h : RelatesLHSTree v Δ R Γ)
    (hinj : Set.InjOn f (insert v (labelsRel R))) :
    RelatesLHSTree (f v) Δ (R.map (RelAtom.mapLabel f)) (Γ.map (LabeledFormula.mapLabel f)) := by
  induction h with
  | zero v => simpa using RelatesLHSTree.zero (f v)
  | inp v A => simpa using RelatesLHSTree.inp (f v) A
  | @nest v z x Δ R Γ hzv hvR hL ih =>
    have hsub : insert z (labelsRel R) ⊆ insert v (labelsRel (⟨v, x, z⟩ ::ₘ R)) := fun p hp =>
      Set.mem_insert_of_mem _ (by rcases Set.mem_insert_iff.mp hp with rfl | m <;> simp [*])
    have hfvz : f z ≠ f v := fun e => hzv (hinj (hsub (Set.mem_insert _ _)) (Set.mem_insert _ _) e)
    have hfvR : f v ∉ labelsRel (R.map (RelAtom.mapLabel f)) := by
      rw [labelsRel_map]; rintro ⟨u, hu, he⟩
      exact hvR (hinj (hsub (Set.mem_insert_of_mem _ hu)) (Set.mem_insert _ _) he ▸ hu)
    simpa [Multiset.map_cons] using RelatesLHSTree.nest hfvz hfvR (ih (hinj.mono hsub))
  | @add v Δ₁ Δ₂ R₁ R₂ Γ₁ Γ₂ h₁ h₂ hd ih₁ ih₂ =>
    have hsub₁ : insert v (labelsRel R₁) ⊆ insert v (labelsRel (R₁ + R₂)) := fun p hp =>
      (Set.mem_insert_iff.mp hp).elim (by simp [·]) (fun m => Set.mem_insert_of_mem _ (by simp [m]))
    have hsub₂ : insert v (labelsRel R₂) ⊆ insert v (labelsRel (R₁ + R₂)) := fun p hp =>
      (Set.mem_insert_iff.mp hp).elim (by simp [·]) (fun m => Set.mem_insert_of_mem _ (by simp [m]))
    have hd' : Disjoint (labelsRel (R₁.map (RelAtom.mapLabel f)) \ {f v})
        (labelsRel (R₂.map (RelAtom.mapLabel f)) \ {f v}) := by
      rw [labelsRel_map, labelsRel_map]
      refine Set.disjoint_left.mpr fun p ⟨⟨u₁, hu₁, hp₁⟩, hpne⟩ ⟨⟨u₂, hu₂, hp₂⟩, _⟩ => ?_
      have heq : u₁ = u₂ := hinj (hsub₁ (Set.mem_insert_of_mem _ hu₁))
        (hsub₂ (Set.mem_insert_of_mem _ hu₂)) (hp₁.trans hp₂.symm)
      have hne : u₁ ≠ v := fun e => hpne (hp₁ ▸ e ▸ rfl)
      exact Set.disjoint_left.mp hd ⟨hu₁, hne⟩ ⟨heq ▸ hu₂, hne⟩
    simpa [Multiset.map_add] using
      RelatesLHSTree.add (ih₁ (hinj.mono hsub₁)) (ih₂ (hinj.mono hsub₂)) hd'

private theorem relatesNestedTree_mapLabel_inj {L₁ L₂ P α : Type*} {v : L₁} {S : FullSeq P α}
    {Λ : LabeledSequent L₁ P α} {f : L₁ → L₂} (h : RelatesNestedTree v S Λ)
    (hinj : Set.InjOn f (insert v (labelsRel Λ.rels))) :
    RelatesNestedTree (f v) S (Λ.mapLabel f) := by
  induction h with
  | here hL => simpa using RelatesNestedTree.here (relatesLHSTree_mapLabel_inj hL hinj)
  | @step v z q Δ x S R₁ R₂ Γ₁ Γ₂ C hL hN hzv hvR₂ hd ih =>
    have hsub₁ : insert v (labelsRel R₁) ⊆ insert v (labelsRel (⟨v, x, z⟩ ::ₘ (R₁ + R₂))) :=
      fun p hp => (Set.mem_insert_iff.mp hp).elim (by simp [·])
        (fun m => Set.mem_insert_of_mem _ (by simp [m]))
    have hsub₂ : insert z (labelsRel R₂) ⊆ insert v (labelsRel (⟨v, x, z⟩ ::ₘ (R₁ + R₂))) :=
      fun p hp => Set.mem_insert_of_mem _
        (by rcases Set.mem_insert_iff.mp hp with rfl | m <;> simp [*])
    have hfvz : f z ≠ f v := fun e => hzv (hinj (hsub₂ (Set.mem_insert _ _)) (Set.mem_insert _ _) e)
    have hfvR₂ : f v ∉ labelsRel (R₂.map (RelAtom.mapLabel f)) := by
      rw [labelsRel_map]; rintro ⟨u, hu, he⟩
      exact hvR₂ (hinj (hsub₂ (Set.mem_insert_of_mem _ hu)) (Set.mem_insert _ _) he ▸ hu)
    have hd' : Disjoint (labelsRel (R₁.map (RelAtom.mapLabel f)) \ {f v})
        (insert (f z) (labelsRel (R₂.map (RelAtom.mapLabel f)))) := by
      rw [labelsRel_map, labelsRel_map]
      refine Set.disjoint_left.mpr fun p ⟨⟨u₁, hu₁, hp₁⟩, hpne⟩ hp₂ => ?_
      have hne : u₁ ≠ v := fun e => hpne (hp₁ ▸ e ▸ rfl)
      rcases Set.mem_insert_iff.mp hp₂ with rfl | ⟨u₂, hu₂, hp₂⟩
      · have heq := hinj (hsub₁ (Set.mem_insert_of_mem _ hu₁)) (hsub₂ (Set.mem_insert _ _)) hp₁
        exact Set.disjoint_left.mp hd ⟨hu₁, hne⟩ (heq ▸ Set.mem_insert _ _)
      · have heq := hinj (hsub₁ (Set.mem_insert_of_mem _ hu₁))
          (hsub₂ (Set.mem_insert_of_mem _ hu₂)) (hp₁.trans hp₂.symm)
        exact Set.disjoint_left.mp hd ⟨hu₁, hne⟩ (Set.mem_insert_of_mem _ (heq ▸ hu₂))
    simpa [Multiset.map_cons, Multiset.map_add] using RelatesNestedTree.step
      (relatesLHSTree_mapLabel_inj hL (hinj.mono hsub₁)) (ih (hinj.mono hsub₂)) hfvz hfvR₂ hd'

private theorem exists_relatesNestedTree_disjoint {L P α : Type*} [Infinite L] (v : L)
    (S : FullSeq P α) {s : Set L} (hs : s.Finite) :
    ∃ Λ, RelatesNestedTree v S Λ ∧ Disjoint (labelsRel Λ.rels \ {v}) s := by
  induction S generalizing v s with
  | here Δ A =>
    rcases exists_relatesLHSTree_disjoint v Δ hs with ⟨R, Γ, hL, hd⟩
    exact ⟨⟨R, Γ, v, A⟩, .here hL, hd⟩
  | step Δ x S₂ ih =>
    rcases exists_relatesLHSTree_disjoint v Δ hs with ⟨R₁, Γ₁, h₁, hd₁⟩
    have hs₁ : (insert v (s ∪ labelsRel R₁)).Finite := (hs.union (labelsRel_finite R₁)).insert v
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset hs₁.toFinset
    have hzs : z ∉ insert v (s ∪ labelsRel R₁) := by simpa using hz
    have hzv : z ≠ v := fun e => hzs (e ▸ Set.mem_insert _ _)
    rcases ih z hs₁ with ⟨⟨R₂, Γ₂, q, C⟩, h₂, hd₂⟩
    have hvR₂ : v ∉ labelsRel R₂ := fun m =>
      Set.disjoint_left.mp hd₂ ⟨m, hzv.symm⟩ (Set.mem_insert _ _)
    have hd₁₂ : Disjoint (labelsRel R₁ \ {v}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun p ⟨hp₁, hpv⟩ hp₂ => (Set.mem_insert_iff.mp hp₂).elim
        (fun e => hzs (Set.mem_insert_of_mem _ (Or.inr (e ▸ hp₁))))
        fun m₂ => (Classical.em (p = z)).elim
          (fun e => hzs (Set.mem_insert_of_mem _ (Or.inr (e ▸ hp₁))))
          fun hpz => Set.disjoint_left.mp hd₂ ⟨m₂, hpz⟩ (Set.mem_insert_of_mem _ (Or.inr hp₁))
    refine ⟨⟨⟨v, x, z⟩ ::ₘ (R₁ + R₂), Γ₁ + Γ₂, q, C⟩, .step h₁ h₂ hzv hvR₂ hd₁₂, ?_⟩
    refine Set.disjoint_left.mpr fun p ⟨hp, hpv⟩ hps => ?_
    rcases (by simpa [or_assoc] using hp :
        p = v ∨ p = z ∨ p ∈ labelsRel R₁ ∨ p ∈ labelsRel R₂) with rfl | rfl | hp₁ | hp₂
    · exact hpv rfl
    · exact hzs (Set.mem_insert_of_mem _ (Or.inl hps))
    · exact Set.disjoint_left.mp hd₁ ⟨hp₁, hpv⟩ hps
    · exact (Classical.em (p = z)).elim (fun e => hzs (e ▸ Set.mem_insert_of_mem _ (Or.inl hps)))
        fun hpz => Set.disjoint_left.mp hd₂ ⟨hp₂, hpz⟩ (Set.mem_insert_of_mem _ (Or.inl hps))

private theorem relatesNestedTree_addRoot {L P α : Type*} {v q : L} {Δ : LHSSeq P α}
    {S : FullSeq P α} {R₁ R₂ : Rels L α} {Γ₁ Γ₂ : Ctx L P α} {C : Formula P α}
    (h₁ : RelatesLHSTree v Δ R₁ Γ₁) (h₂ : RelatesNestedTree v S ⟨R₂, Γ₂, q, C⟩)
    (hd : Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v})) :
    RelatesNestedTree v (S.addRoot Δ) ⟨R₁ + R₂, Γ₁ + Γ₂, q, C⟩ := by
  cases h₂ with
  | here hL => exact .here (.add h₁ hL hd)
  | @step _ z _ Δ₂ x S₂ R₂a R₂b Γ₂a Γ₂b _ hL₂ hN₂ hzv hvR₂b hd₂ =>
    have hd₁₂a : Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂a \ {v}) :=
      Set.disjoint_left.mpr fun p hp₁ ⟨hp₂, hpv⟩ =>
        Set.disjoint_left.mp hd hp₁ ⟨by simp [hp₂], hpv⟩
    have hd_step : Disjoint (labelsRel (R₁ + R₂a) \ {v}) (insert z (labelsRel R₂b)) := by
      refine Set.disjoint_left.mpr fun p ⟨hp, hpv⟩ hp₂ => ?_
      rcases (labelsRel_add _ _ ▸ hp) with hp₁ | hp₂a
      · exact Set.disjoint_left.mp hd ⟨hp₁, hpv⟩
          ⟨by rcases Set.mem_insert_iff.mp hp₂ with rfl | m <;> simp [*], hpv⟩
      · exact Set.disjoint_left.mp hd₂ ⟨hp₂a, hpv⟩ hp₂
    simpa [Multiset.add_cons, add_assoc] using
      RelatesNestedTree.step (x := x) (.add h₁ hL₂ hd₁₂a) hN₂ hzv hvR₂b hd_step

private theorem fresh_edge_disj {L α : Type*} {w u r : L} {x : ModalChar α} {R : Rels L α}
    (hu : u ∉ insert r (labelsRel R)) :
    Disjoint (labelsRel (⟨w, x, u⟩ ::ₘ 0) \ {w}) (insert r (labelsRel R)) :=
  Set.disjoint_left.mpr fun z ⟨hz, hzw⟩ hR => by
    rcases (by simpa using hz : z = w ∨ z = u) with rfl | rfl
    · exact hzw rfl
    · exact hu hR

private theorem addInpLHS_exists_lhsCtx {L P α : Type*} {A : Formula P α} {r u : L}
    {Δ Δ' : LHSSeq P α} {G : NestedPropGraph L P α} (h : AddInpLHS A r u Δ Δ' G) :
    ∃ C : LHSCtx P α, Δ = C.fill 0 ∧ Δ' = C.fill (.inp A) := by
  induction h with
  | @here r Δ _ _ => exact ⟨.hole Δ, by simp, rfl⟩
  | @step _ _ _ Δ₂ _ _ y _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨C, rfl, rfl⟩; exact ⟨.step Δ₂ y C, rfl, rfl⟩

private theorem addInpAt_exists_inputCtx {L P α : Type*} {A : Formula P α} {r u : L}
    {S S' : FullSeq P α} {G : NestedPropGraph L P α} (h : AddInpAt A r u S S' G) :
    ∃ C : InputCtx P α, S = C.fill 0 ∧ S' = C.fill (.inp A) := by
  induction h with
  | @inHere _ _ _ _ B _ hL =>
    rcases addInpLHS_exists_lhsCtx hL with ⟨C, rfl, rfl⟩
    cases C with
    | hole Δ₀ => exact ⟨.onSpineOut Δ₀ B, rfl, rfl⟩
    | step Δ₀ y lctx => exact ⟨.offSpineOut Δ₀ y lctx B, rfl, rfl⟩
  | @inStepLHS _ _ _ _ _ y S₀ _ _ hL _ _ _ _ =>
    rcases addInpLHS_exists_lhsCtx hL with ⟨C, rfl, rfl⟩
    cases C with
    | hole Δ₀ => exact ⟨.onSpineStep Δ₀ y S₀, rfl, rfl⟩
    | step Δ₀ y' lctx => exact ⟨.offSpineStep Δ₀ y' lctx y S₀, rfl, rfl⟩
  | @inStepSub _ _ _ Δ y _ _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨C, rfl, rfl⟩; exact ⟨.deeper Δ y C, rfl, rfl⟩

/-! ### Claim 1: Height-preserving admissibility of $(\bot_r)$, $(n)$, and $(w)$ -/

/-- Height-preserving admissibility of $(\bot_r)$ with an arbitrary local LHS-sequent $\Delta$ at
the output hole. -/
theorem ncalc_botR_hp_admiss_gen {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : OutputCtx P α} {Δ : LHSSeq P α} (A : Formula P α)
    (d : NCalcDerivAt 𝒜 h (C.fillOut Δ .bot)) : NCalcDerivLe 𝒜 h (C.fillOut Δ A) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, Γ, _, _, _, hf⟩
  rcases exists_relatesLHSTree_disjoint w Δ ((labelsRel_finite R).insert 0) with ⟨R₀, Γ₀, hL, hd⟩
  have hb := hf (.here (A := .bot) hL) hd
  have ha := hf (.here (A := A) hL) hd
  rcases ncalcDerivAt_to_rcalcDerivLe d hb with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_botR_hp_admiss A d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ ha with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving admissibility of $(\bot_r)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_botR_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : OutputCtx P α} (A : Formula P α) (d : NCalcDerivAt 𝒜 h (C.fillOut 0 .bot)) :
    NCalcDerivLe 𝒜 h (C.fillOut 0 A) :=
  ncalc_botR_hp_admiss_gen A d

/-- Height-preserving admissibility of necessitation $(n)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_nec_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ} {S : FullSeq P α}
    (x : ModalChar α) (d : NCalcDerivAt 𝒜 h S) : NCalcDerivLe 𝒜 h (.step 0 x S) := by
  rcases exists_relatesNestedTree_disjoint (1 : ℕ) S (Set.finite_singleton 0) with
    ⟨⟨R, Γ, q, C⟩, hN, hd⟩
  have h0R : (0 : ℕ) ∉ labelsRel R := fun m =>
    Set.disjoint_left.mp hd ⟨m, by simp⟩ (Set.mem_singleton 0)
  have hstep : RelatesNestedTree (0 : ℕ) (.step 0 x S) ⟨⟨0, x, 1⟩ ::ₘ R, Γ, q, C⟩ := by
    simpa using RelatesNestedTree.step (x := x) (.zero 0) hN (by decide) h0R (by simp)
  rcases ncalcDerivAt_to_rcalcDerivLe d hN with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_wk_hp_admiss (R' := {⟨0, x, 1⟩}) (Γ' := 0) d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe (by simpa using d₂) hstep with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving admissibility of weakening $(w)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_wk_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} (Δ : LHSSeq P α) (d : NCalcDerivAt 𝒜 h (C.fill 0)) :
    NCalcDerivLe 𝒜 h (C.fill Δ) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, B, R, Γ, _, _, hf, _⟩
  have h0 := hf (.zero w) (by simp)
  rcases exists_relatesLHSTree_disjoint w Δ ((labelsRel_finite R).insert 0) with
    ⟨R₀, Γ₀, hL, hd⟩
  have hΔ := hf hL hd
  rcases ncalcDerivAt_to_rcalcDerivLe d (by simpa using h0) with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_wk_hp_admiss (R' := R₀) (Γ' := Γ₀) d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ hΔ with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-! ### Claim 2: Height-preserving invertibility of $(\lor_l)$, $(\land_l)$,
$(\langle x \rangle_l)$, and $(p_{[x]})$ -/

/-- Height-preserving invertibility of $(\lor_l)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_orIn_hp_invert {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {A B : Formula P α} (d : NCalcDerivAt 𝒜 h (C.fill (.inp (A.or B)))) :
    NCalcDerivLe 𝒜 h (C.fill (.inp A)) ∧ NCalcDerivLe 𝒜 h (C.fill (.inp B)) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, D, R, Γ, _, _, hf, _⟩
  have hAB : RelatesNestedTree (0 : ℕ) (C.fill (.inp (A.or B)))
      ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w (A.or B)) (by simp)
  have hA : RelatesNestedTree (0 : ℕ) (C.fill (.inp A))
      ⟨R, ⟨w, A⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w A) (by simp)
  have hB : RelatesNestedTree (0 : ℕ) (C.fill (.inp B))
      ⟨R, ⟨w, B⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w B) (by simp)
  rcases ncalcDerivAt_to_rcalcDerivLe d hAB with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_orL_hp_invert d₁ with ⟨⟨k₂a, hk₂a, d₂a⟩, ⟨k₂b, hk₂b, d₂b⟩⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂a hA with ⟨k₃a, hk₃a, d₃a⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂b hB with ⟨k₃b, hk₃b, d₃b⟩
  exact ⟨⟨k₃a, by omega, d₃a⟩, ⟨k₃b, by omega, d₃b⟩⟩

/-- Height-preserving invertibility of $(\land_l)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_andIn_hp_invert {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {A B : Formula P α} (d : NCalcDerivAt 𝒜 h (C.fill (.inp (A.and B)))) :
    NCalcDerivLe 𝒜 h (C.fill (.inp A + .inp B)) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, D, R, Γ, _, _, hf, _⟩
  have hAB : RelatesNestedTree (0 : ℕ) (C.fill (.inp (A.and B)))
      ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w (A.and B)) (by simp)
  have hAB' : RelatesNestedTree (0 : ℕ) (C.fill (.inp A + .inp B))
      ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, q, D⟩ := by
    simpa [Multiset.cons_add] using hf (.add (.inp w A) (.inp w B) (by simp)) (by simp)
  rcases ncalcDerivAt_to_rcalcDerivLe d hAB with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_andL_hp_invert d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ hAB' with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving invertibility of $(\langle x \rangle_l)$ in
$\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_diaIn_hp_invert {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {x : ModalChar α} {A : Formula P α}
    (d : NCalcDerivAt 𝒜 h (C.fill (.inp (A.dia x)))) :
    NCalcDerivLe 𝒜 h (C.fill (.nest x (.inp A))) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, D, R, Γ, _, hw, hf, _⟩
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ((labelsRel_finite R).insert (0 : ℕ)).toFinset
  have huR : u ∉ insert (0 : ℕ) (labelsRel R) := by simpa using hu
  have hdia : RelatesNestedTree (0 : ℕ) (C.fill (.inp (A.dia x)))
      ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w (A.dia x)) (by simp)
  have hnest : RelatesNestedTree (0 : ℕ) (C.fill (.nest x (.inp A)))
      ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, q, D⟩ := by
    simpa using hf (.nest (z := u) (x := x) (fun e => huR (e ▸ hw)) (by simp) (.inp u A))
      (fresh_edge_disj huR)
  rcases ncalcDerivAt_to_rcalcDerivLe d hdia with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_diaL_hp_invert (u := u) d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ hnest with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving invertibility of $(p_{[x]})$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$: inserting
the propagated input formula $A^\bullet$ at $u$ is a weakening step. -/
theorem ncalc_propBox_hp_invert {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {r u : L} {S S' : FullSeq P α} {G : NestedPropGraph L P α} {A : Formula P α}
    (hAdd : AddInpAt A r u S S' G) (d : NCalcDerivAt 𝒜 h S) : NCalcDerivLe 𝒜 h S' := by
  rcases addInpAt_exists_inputCtx hAdd with ⟨C, rfl, rfl⟩
  exact ncalc_wk_hp_admiss (.inp A) d

/-- Rule-level equivalence for $(p_{[x]})$ matching the premise, conclusion, and propagation-path
side conditions of `NCalcDerivAt.propBox`. -/
theorem ncalc_propBox_equiv {P α : Type*} {𝒜 : Set (AxiomSchema α)} {r w u : ℕ}
    {S S' : FullSeq P α} {G : NestedPropGraph ℕ P α} {x : ModalChar α} {A : Formula P α}
    (hAdd : AddInpAt A r u S S' G) (hw : (w, .inp (A.box x)) ∈ G.formAssign)
    (hpath : HasPropPathInGraph 𝒜 ⟨G.verts, G.edges⟩ x w u) :
    (∀ h, NCalcDerivAt 𝒜 h S → NCalcDerivLe 𝒜 h S') ∧
      (∀ h, NCalcDerivAt 𝒜 h S' → NCalcDerivAt 𝒜 (h + 1) S) :=
  ⟨fun _ d => ncalc_propBox_hp_invert hAdd d, fun _ d => .propBox hAdd hw hpath d⟩

/-! ### Claim 3: Height-preserving invertibility of $(\supset_l)$ in the right premise -/

/-- Height-preserving invertibility of $(\supset_l)$ in its right premise in
$\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_impIn_right_hp_invert {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {A B : Formula P α} (d : NCalcDerivAt 𝒜 h (C.fill (.inp (A.imp B)))) :
    NCalcDerivLe 𝒜 h (C.fill (.inp B)) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, D, R, Γ, _, _, hf, _⟩
  have hAB : RelatesNestedTree (0 : ℕ) (C.fill (.inp (A.imp B)))
      ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w (A.imp B)) (by simp)
  have hB : RelatesNestedTree (0 : ℕ) (C.fill (.inp B))
      ⟨R, ⟨w, B⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w B) (by simp)
  rcases ncalcDerivAt_to_rcalcDerivLe d hAB with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_impL_right_hp_invert d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ hB with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-! ### Claim 4: Height-preserving admissibility of $(m)$ and $(c)$ -/

/-- Height-preserving admissibility of the off-spine medial rule $(m)$ in
$\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_med_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {x : ModalChar α} {Δ₁ Δ₂ : LHSSeq P α}
    (d : NCalcDerivAt 𝒜 h (C.fill (.nest x Δ₁ + .nest x Δ₂))) :
    NCalcDerivLe 𝒜 h (C.fill (.nest x (Δ₁ + Δ₂))) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, B, R, Γ, hT, hw, hf, _⟩
  let s₀ : Set ℕ := insert 0 (labelsRel R)
  have hs₀ : s₀.Finite := (labelsRel_finite R).insert 0
  obtain ⟨v₁, hv₁'⟩ := Infinite.exists_notMem_finset hs₀.toFinset
  have hv₁ : v₁ ∉ s₀ := by simpa [s₀] using hv₁'
  have hv₁w : v₁ ≠ w := fun e => hv₁ (e ▸ hw)
  rcases exists_relatesLHSTree_disjoint v₁ Δ₁ (hs₀.insert v₁) with ⟨R₁, Γ₁, hL₁, hd₁⟩
  let s₁ : Set ℕ := insert v₁ (s₀ ∪ labelsRel R₁)
  have hs₁ : s₁.Finite := (hs₀.union (labelsRel_finite R₁)).insert v₁
  obtain ⟨v₂, hv₂'⟩ := Infinite.exists_notMem_finset hs₁.toFinset
  have hv₂ : v₂ ∉ s₁ := by simpa [s₁] using hv₂'
  have hv₂w : v₂ ≠ w := fun e => hv₂ (Set.mem_insert_of_mem _ (Or.inl (e ▸ hw)))
  have hv₂v₁ : v₂ ≠ v₁ := fun e => hv₂ (e ▸ Set.mem_insert _ _)
  rcases exists_relatesLHSTree_disjoint v₂ Δ₂ (hs₁.insert v₂) with ⟨R₂, Γ₂, hL₂, hd₂⟩
  have hwR₁ : w ∉ labelsRel R₁ := fun m =>
    Set.disjoint_left.mp hd₁ ⟨m, hv₁w.symm⟩ (Set.mem_insert_of_mem _ hw)
  have hwR₂ : w ∉ labelsRel R₂ := fun m =>
    Set.disjoint_left.mp hd₂ ⟨m, hv₂w.symm⟩
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hw)))
  have hN₁ : RelatesLHSTree w (.nest x Δ₁) (⟨w, x, v₁⟩ ::ₘ R₁) Γ₁ := .nest hv₁w hwR₁ hL₁
  have hN₂ : RelatesLHSTree w (.nest x Δ₂) (⟨w, x, v₂⟩ ::ₘ R₂) Γ₂ := .nest hv₂w hwR₂ hL₂
  have hd₁₂ : Disjoint (labelsRel (⟨w, x, v₁⟩ ::ₘ R₁) \ {w})
      (labelsRel (⟨w, x, v₂⟩ ::ₘ R₂) \ {w}) := by
    refine Set.disjoint_left.mpr fun p ⟨hp₁, hpw⟩ ⟨hp₂, _⟩ => ?_
    have hps₁ : p ∈ s₁ := by
      rcases (by simpa [or_assoc] using hp₁ : p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁) with rfl | rfl | m
      · exact absurd rfl hpw
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inr m)
    rcases (by simpa [or_assoc] using hp₂ : p = w ∨ p = v₂ ∨ p ∈ labelsRel R₂) with rfl | rfl | m
    · exact hpw rfl
    · exact hv₂ hps₁
    · exact (Classical.em (p = v₂)).elim (fun e => hv₂ (e ▸ hps₁))
        fun hpv₂ => Set.disjoint_left.mp hd₂ ⟨m, hpv₂⟩ (Set.mem_insert_of_mem _ hps₁)
  have hd_pre : Disjoint (labelsRel ((⟨w, x, v₁⟩ ::ₘ R₁) + (⟨w, x, v₂⟩ ::ₘ R₂)) \ {w}) s₀ := by
    refine Set.disjoint_left.mpr fun p ⟨hp, hpw⟩ hps₀ => ?_
    rcases (by simpa [or_assoc] using hp :
        p = w ∨ p = v₂ ∨ p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁ ∨ p ∈ labelsRel R₂) with
        rfl | rfl | rfl | rfl | m₁ | m₂
    · exact hpw rfl
    · exact hv₂ (Set.mem_insert_of_mem _ (Or.inl hps₀))
    · exact hpw rfl
    · exact hv₁ hps₀
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₁ ⟨m₁, hpv₁⟩ (Set.mem_insert_of_mem _ hps₀)
    · exact (Classical.em (p = v₂)).elim (fun e => hv₂ (e ▸ Set.mem_insert_of_mem _ (Or.inl hps₀)))
        fun hpv₂ => Set.disjoint_left.mp hd₂ ⟨m₂, hpv₂⟩
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hps₀)))
  have hPre := hf (.add hN₁ hN₂ hd₁₂) hd_pre
  let f : ℕ → ℕ := substLabel v₁ v₂
  have hv₁R₂ : v₁ ∉ labelsRel R₂ \ {v₂} := fun m =>
    Set.disjoint_left.mp hd₂ m (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hL₂' : RelatesLHSTree v₁ Δ₂ (R₂.map (RelAtom.mapLabel f))
      (Γ₂.map (LabeledFormula.mapLabel f)) := by
    simpa [f, subst_self] using relatesLHSTree_mapLabel_inj hL₂ (substLabel_injOn hv₁R₂)
  have hsubR₂' : labelsRel (R₂.map (RelAtom.mapLabel f)) \ {v₁} ⊆ labelsRel R₂ \ {v₂} := by
    rw [labelsRel_map]; rintro p ⟨⟨u, hu, rfl⟩, hpne⟩
    have huv₂ : u ≠ v₂ := fun e => hpne (e ▸ subst_self v₁ v₂)
    simpa [f, subst_ne huv₂] using And.intro hu huv₂
  have hd₁₂' : Disjoint (labelsRel R₁ \ {v₁})
      (labelsRel (R₂.map (RelAtom.mapLabel f)) \ {v₁}) :=
    Set.disjoint_left.mpr fun p ⟨hp₁, hpv₁⟩ hp₂ => Set.disjoint_left.mp hd₂ (hsubR₂' hp₂)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hp₁)))
  have hwR₂' : w ∉ labelsRel (R₂.map (RelAtom.mapLabel f)) := fun m =>
    Set.disjoint_left.mp hd₂ (hsubR₂' ⟨m, hv₁w.symm⟩)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hw)))
  have hwR₁₂ : w ∉ labelsRel (R₁ + R₂.map (RelAtom.mapLabel f)) := fun m =>
    (labelsRel_add _ _ ▸ m).elim hwR₁ hwR₂'
  have hNest' : RelatesLHSTree w (.nest x (Δ₁ + Δ₂))
      (⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f)))
      (Γ₁ + Γ₂.map (LabeledFormula.mapLabel f)) :=
    .nest hv₁w hwR₁₂ (.add hL₁ hL₂' hd₁₂')
  have hd_post : Disjoint (labelsRel (⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f))) \ {w})
      s₀ := by
    refine Set.disjoint_left.mpr fun p ⟨hp, hpw⟩ hps₀ => ?_
    rcases (by simpa [or_assoc] using hp :
        p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁ ∨ p ∈ labelsRel (R₂.map (RelAtom.mapLabel f))) with
        rfl | rfl | m₁ | m₂
    · exact hpw rfl
    · exact hv₁ hps₀
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₁ ⟨m₁, hpv₁⟩ (Set.mem_insert_of_mem _ hps₀)
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₂ (hsubR₂' ⟨m₂, hpv₁⟩)
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hps₀)))
  have hPost := hf hNest' hd_post
  rcases ncalcDerivAt_to_rcalcDerivLe d hPre with ⟨k₁, hk₁, d₁⟩
  have dm := rcalcDerivAt_mapLabel d₁ f
  have hv₂R : v₂ ∉ labelsRel R := fun m =>
    hv₂ (Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert_of_mem _ m)))
  have hv₂Γ : v₂ ∉ labelsCtx Γ := fun m =>
    hv₂ (Set.mem_insert_of_mem _ (Or.inl (hT.labels_sub (Or.inl (Or.inr m)))))
  have hv₂R₁ : v₂ ∉ labelsRel R₁ := fun m => hv₂ (Set.mem_insert_of_mem _ (Or.inr m))
  have hv₂Γ₁ : v₂ ∉ labelsCtx Γ₁ := fun m =>
    (Set.mem_insert_iff.mp (hL₁.relTree_and_labels.2 m)).elim hv₂v₁ hv₂R₁
  have hqv₂ : q ≠ v₂ := fun e =>
    hv₂ (Set.mem_insert_of_mem _ (Or.inl (e ▸ hT.labels_sub (Or.inr rfl))))
  have dm' : RCalcDerivAt 𝒜 k₁
      ⟨⟨w, x, v₁⟩ ::ₘ ⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f) + R),
        Γ₁ + Γ₂.map (LabeledFormula.mapLabel f) + Γ, q, B⟩ := by
    simpa [f, subst_ne hv₂w.symm, subst_ne hv₂v₁.symm, subst_self, subst_ne hqv₂,
      map_rels_subst_fresh hv₂R, map_ctx_subst_fresh hv₂Γ, map_rels_subst_fresh hv₂R₁,
      map_ctx_subst_fresh hv₂Γ₁, Multiset.map_add, Multiset.map_cons, Multiset.cons_add,
      Multiset.add_cons, add_assoc] using dm
  rcases rcalc_ctrRel_hp_admiss dm' with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe
      (by simpa [Multiset.cons_add, add_assoc] using d₂) hPost with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving admissibility of the spine-medial rule in
$\mathbf{N}^*_\Sigma(\mathcal{A})$, merging a sibling $(x)[\Delta_1]$ into the output-bearing
child $(x)[S_2]$. -/
theorem ncalc_med_spine_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : OutputCtx P α} {x : ModalChar α} {Δ₁ : LHSSeq P α} {S₂ : FullSeq P α}
    (d : NCalcDerivAt 𝒜 h (C.fillFull (.step (.nest x Δ₁) x S₂))) :
    NCalcDerivLe 𝒜 h (C.fillFull (.step 0 x (S₂.addRoot Δ₁))) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, Γ, _, hΓR, hw, hf⟩
  let s₀ : Set ℕ := insert 0 (labelsRel R)
  have hs₀ : s₀.Finite := (labelsRel_finite R).insert 0
  obtain ⟨v₁, hv₁'⟩ := Infinite.exists_notMem_finset hs₀.toFinset
  have hv₁ : v₁ ∉ s₀ := by simpa [s₀] using hv₁'
  have hv₁w : v₁ ≠ w := fun e => hv₁ (e ▸ hw)
  rcases exists_relatesLHSTree_disjoint v₁ Δ₁ (hs₀.insert v₁) with ⟨R₁, Γ₁, hL₁, hd₁⟩
  let s₁ : Set ℕ := insert v₁ (s₀ ∪ labelsRel R₁)
  have hs₁ : s₁.Finite := (hs₀.union (labelsRel_finite R₁)).insert v₁
  obtain ⟨v₂, hv₂'⟩ := Infinite.exists_notMem_finset hs₁.toFinset
  have hv₂ : v₂ ∉ s₁ := by simpa [s₁] using hv₂'
  have hv₂w : v₂ ≠ w := fun e => hv₂ (Set.mem_insert_of_mem _ (Or.inl (e ▸ hw)))
  have hv₂v₁ : v₂ ≠ v₁ := fun e => hv₂ (e ▸ Set.mem_insert _ _)
  rcases exists_relatesNestedTree_disjoint v₂ S₂ (hs₁.insert v₂) with ⟨⟨R₂, Γ₂, q₂, B₂⟩, hN₂, hd₂⟩
  have hwR₁ : w ∉ labelsRel R₁ := fun m =>
    Set.disjoint_left.mp hd₁ ⟨m, hv₁w.symm⟩ (Set.mem_insert_of_mem _ hw)
  have hwR₂ : w ∉ labelsRel R₂ := fun m =>
    Set.disjoint_left.mp hd₂ ⟨m, hv₂w.symm⟩
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hw)))
  have hN₁ : RelatesLHSTree w (.nest x Δ₁) (⟨w, x, v₁⟩ ::ₘ R₁) Γ₁ := .nest hv₁w hwR₁ hL₁
  have hd₁₂ : Disjoint (labelsRel (⟨w, x, v₁⟩ ::ₘ R₁) \ {w}) (insert v₂ (labelsRel R₂)) := by
    refine Set.disjoint_left.mpr fun p ⟨hp₁, hpw⟩ hp₂ => ?_
    have hps₁ : p ∈ s₁ := by
      rcases (by simpa [or_assoc] using hp₁ : p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁) with rfl | rfl | m
      · exact absurd rfl hpw
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inr m)
    rcases Set.mem_insert_iff.mp hp₂ with rfl | m
    · exact hv₂ hps₁
    · exact (Classical.em (p = v₂)).elim (fun e => hv₂ (e ▸ hps₁))
        fun hpv₂ => Set.disjoint_left.mp hd₂ ⟨m, hpv₂⟩ (Set.mem_insert_of_mem _ hps₁)
  have hStepPre : RelatesNestedTree w (.step (.nest x Δ₁) x S₂)
      ⟨⟨w, x, v₂⟩ ::ₘ ((⟨w, x, v₁⟩ ::ₘ R₁) + R₂), Γ₁ + Γ₂, q₂, B₂⟩ :=
    .step hN₁ hN₂ hv₂w hwR₂ hd₁₂
  have hd_pre : Disjoint (labelsRel (⟨w, x, v₂⟩ ::ₘ ((⟨w, x, v₁⟩ ::ₘ R₁) + R₂)) \ {w}) s₀ := by
    refine Set.disjoint_left.mpr fun p ⟨hp, hpw⟩ hps₀ => ?_
    rcases (by simpa [or_assoc] using hp :
        p = w ∨ p = v₂ ∨ p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁ ∨ p ∈ labelsRel R₂) with
        rfl | rfl | rfl | rfl | m₁ | m₂
    · exact hpw rfl
    · exact hv₂ (Set.mem_insert_of_mem _ (Or.inl hps₀))
    · exact hpw rfl
    · exact hv₁ hps₀
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₁ ⟨m₁, hpv₁⟩ (Set.mem_insert_of_mem _ hps₀)
    · exact (Classical.em (p = v₂)).elim (fun e => hv₂ (e ▸ Set.mem_insert_of_mem _ (Or.inl hps₀)))
        fun hpv₂ => Set.disjoint_left.mp hd₂ ⟨m₂, hpv₂⟩
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hps₀)))
  have hPre := hf hStepPre hd_pre
  let f : ℕ → ℕ := substLabel v₁ v₂
  have hv₁R₂ : v₁ ∉ labelsRel R₂ \ {v₂} := fun m =>
    Set.disjoint_left.mp hd₂ m (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hN₂' : RelatesNestedTree v₁ S₂
      ⟨R₂.map (RelAtom.mapLabel f), Γ₂.map (LabeledFormula.mapLabel f), f q₂, B₂⟩ := by
    simpa [f, subst_self] using relatesNestedTree_mapLabel_inj hN₂ (substLabel_injOn hv₁R₂)
  have hsubR₂' : labelsRel (R₂.map (RelAtom.mapLabel f)) \ {v₁} ⊆ labelsRel R₂ \ {v₂} := by
    rw [labelsRel_map]; rintro p ⟨⟨u, hu, rfl⟩, hpne⟩
    have huv₂ : u ≠ v₂ := fun e => hpne (e ▸ subst_self v₁ v₂)
    simpa [f, subst_ne huv₂] using And.intro hu huv₂
  have hd₁₂' : Disjoint (labelsRel R₁ \ {v₁})
      (labelsRel (R₂.map (RelAtom.mapLabel f)) \ {v₁}) :=
    Set.disjoint_left.mpr fun p ⟨hp₁, hpv₁⟩ hp₂ => Set.disjoint_left.mp hd₂ (hsubR₂' hp₂)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hp₁)))
  have hwR₂' : w ∉ labelsRel (R₂.map (RelAtom.mapLabel f)) := fun m =>
    Set.disjoint_left.mp hd₂ (hsubR₂' ⟨m, hv₁w.symm⟩)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hw)))
  have hwR₁₂ : w ∉ labelsRel (R₁ + R₂.map (RelAtom.mapLabel f)) := fun m =>
    (labelsRel_add _ _ ▸ m).elim hwR₁ hwR₂'
  have hStepPost : RelatesNestedTree w (.step 0 x (S₂.addRoot Δ₁))
      ⟨⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f)),
        Γ₁ + Γ₂.map (LabeledFormula.mapLabel f), f q₂, B₂⟩ := by
    simpa using RelatesNestedTree.step (x := x) (.zero w)
      (relatesNestedTree_addRoot hL₁ hN₂' hd₁₂') hv₁w hwR₁₂ (by simp)
  have hd_post : Disjoint (labelsRel (⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f))) \ {w})
      s₀ := by
    refine Set.disjoint_left.mpr fun p ⟨hp, hpw⟩ hps₀ => ?_
    rcases (by simpa [or_assoc] using hp :
        p = w ∨ p = v₁ ∨ p ∈ labelsRel R₁ ∨ p ∈ labelsRel (R₂.map (RelAtom.mapLabel f))) with
        rfl | rfl | m₁ | m₂
    · exact hpw rfl
    · exact hv₁ hps₀
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₁ ⟨m₁, hpv₁⟩ (Set.mem_insert_of_mem _ hps₀)
    · exact (Classical.em (p = v₁)).elim (fun e => hv₁ (e ▸ hps₀))
        fun hpv₁ => Set.disjoint_left.mp hd₂ (hsubR₂' ⟨m₂, hpv₁⟩)
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hps₀)))
  have hPost := hf hStepPost hd_post
  rcases ncalcDerivAt_to_rcalcDerivLe d hPre with ⟨k₁, hk₁, d₁⟩
  have dm := rcalcDerivAt_mapLabel d₁ f
  have hv₂R : v₂ ∉ labelsRel R := fun m =>
    hv₂ (Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert_of_mem _ m)))
  have hv₂Γ : v₂ ∉ labelsCtx Γ := fun m =>
    hv₂ (Set.mem_insert_of_mem _ (Or.inl (hΓR m)))
  have hv₂R₁ : v₂ ∉ labelsRel R₁ := fun m => hv₂ (Set.mem_insert_of_mem _ (Or.inr m))
  have hv₂Γ₁ : v₂ ∉ labelsCtx Γ₁ := fun m =>
    (Set.mem_insert_iff.mp (hL₁.relTree_and_labels.2 m)).elim hv₂v₁ hv₂R₁
  have dm' : RCalcDerivAt 𝒜 k₁
      ⟨⟨w, x, v₁⟩ ::ₘ ⟨w, x, v₁⟩ ::ₘ (R₁ + R₂.map (RelAtom.mapLabel f) + R),
        Γ₁ + Γ₂.map (LabeledFormula.mapLabel f) + Γ, f q₂, B₂⟩ := by
    simpa [f, subst_ne hv₂w.symm, subst_ne hv₂v₁.symm, subst_self, map_rels_subst_fresh hv₂R,
      map_ctx_subst_fresh hv₂Γ, map_rels_subst_fresh hv₂R₁, map_ctx_subst_fresh hv₂Γ₁,
      Multiset.map_add, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, add_assoc] using dm
  rcases rcalc_ctrRel_hp_admiss dm' with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe
      (by simpa [Multiset.cons_add, add_assoc] using d₂) hPost with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-- Height-preserving admissibility of contraction $(c)$ in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem ncalc_ctr_hp_admiss {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {C : InputCtx P α} {A : Formula P α} (d : NCalcDerivAt 𝒜 h (C.fill (.inp A + .inp A))) :
    NCalcDerivLe 𝒜 h (C.fill (.inp A)) := by
  rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, D, R, Γ, _, _, hf, _⟩
  have hAA : RelatesNestedTree (0 : ℕ) (C.fill (.inp A + .inp A))
      ⟨R, ⟨w, A⟩ ::ₘ ⟨w, A⟩ ::ₘ Γ, q, D⟩ := by
    simpa [Multiset.cons_add] using hf (.add (.inp w A) (.inp w A) (by simp)) (by simp)
  have hA : RelatesNestedTree (0 : ℕ) (C.fill (.inp A))
      ⟨R, ⟨w, A⟩ ::ₘ Γ, q, D⟩ := by simpa using hf (.inp w A) (by simp)
  rcases ncalcDerivAt_to_rcalcDerivLe d hAA with ⟨k₁, hk₁, d₁⟩
  rcases rcalc_ctrForm_hp_admiss d₁ with ⟨k₂, hk₂, d₂⟩
  rcases rcalcDerivAt_to_ncalcDerivLe d₂ hA with ⟨k₃, hk₃, d₃⟩
  exact ⟨k₃, by omega, d₃⟩

/-! ### Bundled Nested Structural and Invertibility Properties -/

/-- Bundled height-preserving admissibility of the nested structural rules $(\bot_r)$, $(n)$,
$(w)$, $(m)$, and $(c)$, together with height-preserving invertibility of $(\lor_l)$, $(\land_l)$,
$(\langle x \rangle_l)$, $(p_{[x]})$, and $(\supset_l)$ (right premise) in
$\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem nested_properties {L P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    (∀ h (C : OutputCtx P α) (A : Formula P α),
        NCalcDerivAt 𝒜 h (C.fillOut 0 .bot) → NCalcDerivLe 𝒜 h (C.fillOut 0 A)) ∧
    (∀ h (S : FullSeq P α) (x : ModalChar α),
        NCalcDerivAt 𝒜 h S → NCalcDerivLe 𝒜 h (.step 0 x S)) ∧
    (∀ h (C : InputCtx P α) (Δ : LHSSeq P α),
        NCalcDerivAt 𝒜 h (C.fill 0) → NCalcDerivLe 𝒜 h (C.fill Δ)) ∧
    (∀ h (C : InputCtx P α) (A B : Formula P α),
        NCalcDerivAt 𝒜 h (C.fill (.inp (A.or B))) →
          NCalcDerivLe 𝒜 h (C.fill (.inp A)) ∧ NCalcDerivLe 𝒜 h (C.fill (.inp B))) ∧
    (∀ h (C : InputCtx P α) (A B : Formula P α),
        NCalcDerivAt 𝒜 h (C.fill (.inp (A.and B))) →
          NCalcDerivLe 𝒜 h (C.fill (.inp A + .inp B))) ∧
    (∀ h (C : InputCtx P α) (x : ModalChar α) (A : Formula P α),
        NCalcDerivAt 𝒜 h (C.fill (.inp (A.dia x))) →
          NCalcDerivLe 𝒜 h (C.fill (.nest x (.inp A)))) ∧
    (∀ h (r u : L) (S S' : FullSeq P α) (G : NestedPropGraph L P α) (A : Formula P α),
        AddInpAt A r u S S' G → NCalcDerivAt 𝒜 h S → NCalcDerivLe 𝒜 h S') ∧
    (∀ h (C : InputCtx P α) (A B : Formula P α),
        NCalcDerivAt 𝒜 h (C.fill (.inp (A.imp B))) → NCalcDerivLe 𝒜 h (C.fill (.inp B))) ∧
    (∀ h (C : InputCtx P α) (x : ModalChar α) (Δ₁ Δ₂ : LHSSeq P α),
        NCalcDerivAt 𝒜 h (C.fill (.nest x Δ₁ + .nest x Δ₂)) →
          NCalcDerivLe 𝒜 h (C.fill (.nest x (Δ₁ + Δ₂)))) ∧
    (∀ h (C : OutputCtx P α) (x : ModalChar α) (Δ₁ : LHSSeq P α) (S₂ : FullSeq P α),
        NCalcDerivAt 𝒜 h (C.fillFull (.step (.nest x Δ₁) x S₂)) →
          NCalcDerivLe 𝒜 h (C.fillFull (.step 0 x (S₂.addRoot Δ₁)))) ∧
    (∀ h (C : InputCtx P α) (A : Formula P α),
        NCalcDerivAt 𝒜 h (C.fill (.inp A + .inp A)) → NCalcDerivLe 𝒜 h (C.fill (.inp A))) :=
  ⟨fun _ _ A d => ncalc_botR_hp_admiss A d,
   fun _ _ x d => ncalc_nec_hp_admiss x d,
   fun _ _ Δ d => ncalc_wk_hp_admiss Δ d,
   fun _ _ _ _ d => ncalc_orIn_hp_invert d,
   fun _ _ _ _ d => ncalc_andIn_hp_invert d,
   fun _ _ _ _ d => ncalc_diaIn_hp_invert d,
   fun _ _ _ _ _ _ _ hAdd d => ncalc_propBox_hp_invert hAdd d,
   fun _ _ _ _ d => ncalc_impIn_right_hp_invert d,
   fun _ _ _ _ _ d => ncalc_med_hp_admiss d,
   fun _ _ _ _ _ d => ncalc_med_spine_hp_admiss d,
   fun _ _ _ d => ncalc_ctr_hp_admiss d⟩

end Papers.arxiv_2210_17139
end
