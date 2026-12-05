module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12133.NormalFormAlgebra

/-!
# Operational Preordered Algebras, Coherence, and Soundness

Formalization of Sections 5.2 (operational rewriting modulo normal forms) and 5.3 of Răzvan
Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`), under
standard Lean axioms: isomorphism invariance of equational and transition rewriting (`msIso_*`),
one-step and multi-step operational transitions modulo normal-form homomorphisms (`nfStep`,
`nfRewRel`), coherence (`IsCoherent`, `IsCoherent.map_rewRel`), counterexamples to the informal
multi-step gloss of Example  (`CohMultiStepGloss`,
`cohGloss_not_imp_isCoherent`, `isCoherent_not_imp_cohGloss`), the abstract and concrete
operational preordered algebras (`nfPOA`, `nfHomToPOA`, `compRewPOA`, `compRewPOAHom`), and
abstract and concrete soundness of operational semantics (`nfSoundnessHom`, `concreteSoundnessHom`,
`concrete_soundness`).

## Main declarations

- `Papers.arxiv_2204_12133.msIso_eqStep_iff`, `Papers.arxiv_2204_12133.msIso_eqRewRel_iff`,
  `Papers.arxiv_2204_12133.msIso_isTerminating_iff`,
  `Papers.arxiv_2204_12133.msIso_isConfluent_iff`, `Papers.arxiv_2204_12133.msIso_rewStep_iff`
- `Papers.arxiv_2204_12133.nfStep`, `Papers.arxiv_2204_12133.nfRewRel`,
  `Papers.arxiv_2204_12133.IsCoherent`, `Papers.arxiv_2204_12133.IsCoherent.map_rewRel`
- `Papers.arxiv_2204_12133.CohMultiStepGloss`,
  `Papers.arxiv_2204_12133.cohGloss_not_imp_isCoherent`,
  `Papers.arxiv_2204_12133.isCoherent_not_imp_cohGloss`
- `Papers.arxiv_2204_12133.nfPOA`, `Papers.arxiv_2204_12133.nfHomToPOA`,
  `Papers.arxiv_2204_12133.compRewPOA`, `Papers.arxiv_2204_12133.compRewPOAHom`
- `Papers.arxiv_2204_12133.nfSoundnessHom`, `Papers.arxiv_2204_12133.concreteSoundnessHom`,
  `Papers.arxiv_2204_12133.concrete_soundness`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Sections 5.2–5.3:
  - Definition (`\lra_{\Gamma/\beta}`, `\rew_{\Gamma/\beta}`, and `\beta`-coherence,
    lines 2037–2051): `nfStep`, `nfRewRel`, `IsCoherent`, `IsCoherent.map_rewRel`.
  - Example (, lines 2053–2058): `nfStep_eqNFHom_iff`,
    `isCoherent_eqNFHom_iff`, `isCoherent_of_exists_rewStep`, `isCoherent_of_rewStep_empty`,
    `CohMultiStepGloss`, `cohGloss_not_imp_isCoherent`, `isCoherent_not_imp_cohGloss`.
  - Proposition (, lines 2152–2212): `nfPOA`, `nfHomToPOA`.
  - Corollary (Concrete computational `POA`, lines 2214–2219): `compRewPOA`, `compRewPOAHom`.
  - Proposition (, lines 2258–2289): `nfSoundnessHom`.
  - Corollary (, lines 2293–2304): `concreteSoundnessHom`,
    `concrete_soundness`.

## Formalization Notes

- See `README.md#formalization-notes` item 6 (counterexamples in
  `Papers/arxiv_2204_12133/NormalFormErrata.lean`): `concreteSoundnessHom` and
  `concrete_soundness` explicitly require `∀ e ∈ E₀, e.IsUnconditional` and
  `∀ e ∈ E₁, e.IsUnconditional` so that `eqNFIsoInitial` exists.
- See `README.md#formalization-notes` item 7: Example
  (`RewAdj.tex:2053-2058`) glosses `IsCoherent Γ (eqNFHom hConf hTerm)` via
  `CohMultiStepGloss` (multi-step `rewRel` without intermediate `E₁`-normalizations), which
  fails in both directions (`cohGloss_not_imp_isCoherent`, `isCoherent_not_imp_cohGloss`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-! ### 3. Transport of Equational and Transition Rewriting Along Algebra Isomorphisms -/

private lemma eqStep_map_iso {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    {u : msig.Sorts} {b b' : B₁.carrier u} (h : eqStep E₁ B₁ u b b') :
    eqStep E₁ B₂ u (iso.hom u b) (iso.hom u b') := by
  rcases h with ⟨e, he, θ, c, hprem, rfl, rfl⟩
  let lhsB : B₁.carrier e.sort := (B₁.expandConstants θ).eval e.lhs
  let rhsB : B₁.carrier e.sort := (B₁.expandConstants θ).eval e.rhs
  let θ₂ : ∀ t, e.vars t → B₂.carrier t := fun t x ↦ iso.hom t (θ t x)
  have hpres : ∀ {t} (g : GroundTerm (msig.addConstants e.vars) t),
      (B₂.expandConstants θ₂).eval g = iso.hom t ((B₁.expandConstants θ).eval g) :=
    fun g ↦ ((iso.hom.expandConstants θ).term_pres g).symm
  refine ⟨e, he, θ₂, c.mapHom iso.hom, fun a ha ↦ ?_, ?_, ?_⟩
  · erw [hpres a.lhs, hpres a.rhs, hprem a ha]
  · change iso.hom u (c.eval lhsB) = (c.mapHom iso.hom).eval ((B₂.expandConstants θ₂).eval e.lhs)
    rw [c.mapHom_eval iso.hom lhsB]; erw [hpres e.lhs]
  · change iso.hom u (c.eval rhsB) = (c.mapHom iso.hom).eval ((B₂.expandConstants θ₂).eval e.rhs)
    rw [c.mapHom_eval iso.hom rhsB]; erw [hpres e.rhs]

/-- Many-sorted algebra isomorphisms preserve and reflect `eqStep`. -/
theorem msIso_eqStep_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    {u : msig.Sorts} {b b' : B₁.carrier u} :
    eqStep E₁ B₁ u b b' ↔ eqStep E₁ B₂ u (iso.hom u b) (iso.hom u b') :=
  ⟨eqStep_map_iso iso, fun h ↦ by
    have h' := eqStep_map_iso iso.symm h
    change eqStep E₁ B₁ u (iso.inv u (iso.hom u b)) (iso.inv u (iso.hom u b')) at h'
    rwa [iso.hom_inv_apply, iso.hom_inv_apply] at h'⟩

private lemma eqRewRel_map_iso {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    {u : msig.Sorts} {b b' : B₁.carrier u} (h : eqRewRel E₁ B₁ u b b') :
    eqRewRel E₁ B₂ u (iso.hom u b) (iso.hom u b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (eqStep_map_iso iso hs)

/-- Many-sorted algebra isomorphisms preserve and reflect `eqRewRel`. -/
theorem msIso_eqRewRel_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    {u : msig.Sorts} {b b' : B₁.carrier u} :
    eqRewRel E₁ B₁ u b b' ↔ eqRewRel E₁ B₂ u (iso.hom u b) (iso.hom u b') :=
  ⟨eqRewRel_map_iso iso, fun h ↦ by
    have h' := eqRewRel_map_iso iso.symm h
    change eqRewRel E₁ B₁ u (iso.inv u (iso.hom u b)) (iso.inv u (iso.hom u b')) at h'
    rwa [iso.hom_inv_apply, iso.hom_inv_apply] at h'⟩

/-- Many-sorted algebra isomorphisms preserve and reflect `IsNormalForm`. -/
theorem msIso_isNormalForm_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    {u : msig.Sorts} {b : B₁.carrier u} :
    IsNormalForm E₁ B₁ u b ↔ IsNormalForm E₁ B₂ u (iso.hom u b) :=
  ⟨fun hb y hy ↦ hb (iso.inv u y) ((msIso_eqStep_iff iso).mpr (by simpa using hy)),
   fun hb x hx ↦ hb (iso.hom u x) ((msIso_eqStep_iff iso).mp hx)⟩

/-- Many-sorted algebra isomorphisms preserve and reflect `IsTerminating`. -/
theorem msIso_isTerminating_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂) :
    IsTerminating E₁ B₁ ↔ IsTerminating E₁ B₂ :=
  ⟨fun h u ↦ Subrelation.wf (fun {_ _} hs ↦ eqStep_map_iso iso.symm hs)
      (InvImage.wf (iso.inv u) (h u)),
   fun h u ↦ Subrelation.wf (fun {_ _} hs ↦ eqStep_map_iso iso hs)
      (InvImage.wf (iso.hom u) (h u))⟩

private lemma isConfluent_map_iso {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    (hC : IsConfluent E₁ B₁) : IsConfluent E₁ B₂ := fun u a b c hab hac ↦ by
  obtain ⟨d, hbd, hcd⟩ := hC u (iso.inv u a) (iso.inv u b) (iso.inv u c)
    (eqRewRel_map_iso iso.symm hab) (eqRewRel_map_iso iso.symm hac)
  have h₁ : eqRewRel E₁ B₂ u (iso.hom u (iso.inv u b)) (iso.hom u d) := eqRewRel_map_iso iso hbd
  have h₂ : eqRewRel E₁ B₂ u (iso.hom u (iso.inv u c)) (iso.hom u d) := eqRewRel_map_iso iso hcd
  rw [iso.inv_hom_apply] at h₁ h₂
  exact ⟨iso.hom u d, h₁, h₂⟩

/-- Many-sorted algebra isomorphisms preserve and reflect `IsConfluent`. -/
theorem msIso_isConfluent_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂) :
    IsConfluent E₁ B₁ ↔ IsConfluent E₁ B₂ :=
  ⟨isConfluent_map_iso iso, isConfluent_map_iso iso.symm⟩

private lemma stepOp_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    {Ω₁ : ∀ s : sig.SysSorts, B₁.carrier (.inr s) → B₁.carrier (.inr s) → Prop}
    {Ω₂ : ∀ s : sig.SysSorts, B₂.carrier (.inr s) → B₂.carrier (.inr s) → Prop}
    (hΩ : ∀ s x y, Ω₁ s x y → Ω₂ s (iso.hom (.inr s) x) (iso.hom (.inr s) y))
    {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)} (h : stepOp Γ B₁ Ω₁ s b b') :
    stepOp Γ B₂ Ω₂ s (iso.hom (.inr s) b) (iso.hom (.inr s) b') := by
  rcases h with ⟨γ, hγ, θ, c, heq, htr, rfl, rfl⟩
  let lhsB : B₁.carrier (.inr γ.sort) := (B₁.expandConstants θ).eval γ.lhs
  let rhsB : B₁.carrier (.inr γ.sort) := (B₁.expandConstants θ).eval γ.rhs
  let θ₂ : ∀ u, γ.vars u → B₂.carrier u := fun u x ↦ iso.hom u (θ u x)
  have hpres : ∀ {u} (g : GroundTerm (sig.addConstants γ.vars).toMS u),
      (B₂.expandConstants θ₂).eval g = iso.hom u ((B₁.expandConstants θ).eval g) :=
    fun g ↦ ((iso.hom.expandConstants θ).term_pres g).symm
  refine ⟨γ, hγ, θ₂, c.mapHom iso.hom, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_, ?_⟩
  · change (B₂.expandConstants θ₂).eval a.lhs = (B₂.expandConstants θ₂).eval a.rhs
    erw [hpres a.lhs, hpres a.rhs, (diagRel_iff _ _).mp (heq a ha)]
  · erw [hpres a.lhs, hpres a.rhs]; exact hΩ a.sort _ _ (htr a ha)
  · change iso.hom (.inr s) (c.eval lhsB) =
      (c.mapHom iso.hom).eval ((B₂.expandConstants θ₂).eval γ.lhs)
    rw [c.mapHom_eval iso.hom lhsB]; erw [hpres γ.lhs]
  · change iso.hom (.inr s) (c.eval rhsB) =
      (c.mapHom iso.hom).eval ((B₂.expandConstants θ₂).eval γ.rhs)
    rw [c.mapHom_eval iso.hom rhsB]; erw [hpres γ.rhs]

private lemma rewStage_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂) :
    ∀ (k : ℕ) {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)},
      rewStage Γ B₁ k s b b' → rewStage Γ B₂ k s (iso.hom (.inr s) b) (iso.hom (.inr s) b')
  | 0, _, _, _, h0 => by rw [rewStage_zero] at h0 ⊢; rw [h0]
  | k + 1, _, _, _, hk => by
      have ihStar : ∀ (s' : sig.SysSorts) (x y : B₁.carrier (.inr s')),
          Relation.ReflTransGen (rewStage Γ B₁ k s') x y →
          Relation.ReflTransGen (rewStage Γ B₂ k s')
            (iso.hom (.inr s') x) (iso.hom (.inr s') y) := fun s' _ _ hstar ↦ by
        induction hstar with
        | refl => exact .refl
        | tail _ hxy ihs => exact ihs.tail (rewStage_map_iso iso k hxy)
      exact hk.imp (ihStar _ _ _) (stepOp_map_iso iso ihStar)

private lemma rewStep_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)} (h : rewStep Γ B₁ s b b') :
    rewStep Γ B₂ s (iso.hom (.inr s) b) (iso.hom (.inr s) b') := by
  rcases h with ⟨k, hstep⟩
  refine ⟨k, stepOp_map_iso iso (fun s' _ _ hstar ↦ ?_) hstep⟩
  induction hstar with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (rewStage_map_iso iso k hxy)

/-- Many-sorted algebra isomorphisms preserve and reflect one-step transitions `rewStep`. -/
theorem msIso_rewStep_iff {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)} :
    rewStep Γ B₁ s b b' ↔ rewStep Γ B₂ s (iso.hom (.inr s) b) (iso.hom (.inr s) b') :=
  ⟨rewStep_map_iso iso, fun h ↦ by
    have h' := rewStep_map_iso iso.symm h
    change rewStep Γ B₁ s
      (iso.inv (.inr s) (iso.hom (.inr s) b)) (iso.inv (.inr s) (iso.hom (.inr s) b')) at h'
    rwa [iso.hom_inv_apply, iso.hom_inv_apply] at h'⟩

/-! ### 4. Operational Rewriting Modulo Normal Forms and Coherence -/

/-- One-step operational transition `n₁ ⇒_{Γ/β} n₂` on `N`: `n₁.1 ⇒_{Γ/B} b₂` in `B` for some
`b₂` whose `β`-normal form is `n₂`. -/
def nfStep {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (s : sig.SysSorts) (n₁ n₂ : N.toMS.carrier (.inr s)) : Prop :=
  ∃ b₂ : B.carrier (.inr s), rewStep Γ B s n₁.1 b₂ ∧ β (.inr s) b₂ = n₂

lemma nfStep_iff {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (s : sig.SysSorts) (n₁ n₂ : N.toMS.carrier (.inr s)) :
    nfStep Γ β s n₁ n₂ ↔
      ∃ b₂ : B.carrier (.inr s), rewStep Γ B s n₁.1 b₂ ∧ β (.inr s) b₂ = n₂ := Iff.rfl

/-- Multi-step operational transition preorder `n₁ ⇒*_{Γ/β} n₂` (`\rew_{Γ/β}`), defined as the
reflexive-transitive closure of `nfStep Γ β s`. -/
def nfRewRel {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (s : sig.SysSorts) (n₁ n₂ : N.toMS.carrier (.inr s)) : Prop :=
  Relation.ReflTransGen (nfStep Γ β s) n₁ n₂

lemma nfRewRel_def {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (s : sig.SysSorts) (n₁ n₂ : N.toMS.carrier (.inr s)) :
    nfRewRel Γ β s n₁ n₂ ↔ Relation.ReflTransGen (nfStep Γ β s) n₁ n₂ := Iff.rfl

lemma nfRewRel_refl {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (s : sig.SysSorts) (n : N.toMS.carrier (.inr s)) :
    nfRewRel Γ β s n n := .refl

lemma nfRewRel_trans {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    {s : sig.SysSorts} {n₁ n₂ n₃ : N.toMS.carrier (.inr s)}
    (h₁₂ : nfRewRel Γ β s n₁ n₂) (h₂₃ : nfRewRel Γ β s n₂ n₃) :
    nfRewRel Γ β s n₁ n₃ :=
  h₁₂.trans h₂₃

lemma nfStep_imp_nfRewRel {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    {s : sig.SysSorts} {n₁ n₂ : N.toMS.carrier (.inr s)}
    (h : nfStep Γ β s n₁ n₂) : nfRewRel Γ β s n₁ n₂ :=
  .single h

/-- A transition set `Γ` is `β`-coherent when `β` maps every one-step transition in `B` into the
multi-step operational relation `nfRewRel Γ β` on `N`. -/
def IsCoherent {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N) : Prop :=
  ∀ (s : sig.SysSorts) (b₁ b₂ : B.carrier (.inr s)),
    rewStep Γ B s b₁ b₂ → nfRewRel Γ β s (β (.inr s) b₁) (β (.inr s) b₂)

lemma isCoherent_iff {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N) :
    IsCoherent Γ β ↔
      ∀ (s : sig.SysSorts) (b₁ b₂ : B.carrier (.inr s)),
        rewStep Γ B s b₁ b₂ → nfRewRel Γ β s (β (.inr s) b₁) (β (.inr s) b₂) := Iff.rfl

/-- Under `β`-coherence, `β` maps the entire multi-step rewriting relation `rewRel Γ B` into
`nfRewRel Γ β`. -/
theorem IsCoherent.map_rewRel {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) {s : sig.SysSorts} {b₁ b₂ : B.carrier (.inr s)}
    (h : rewRel Γ B s b₁ b₂) : nfRewRel Γ β s (β (.inr s) b₁) (β (.inr s) b₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (hCoh s _ _ hstep)

/-- Specialization of `nfStep` to `eqNFHom` on `initialAlgebra E₀`. -/
theorem nfStep_eqNFHom_iff {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (s : sig.SysSorts) (n₁ n₂ : (eqNFAlgebra E₁ hTerm).toMS.carrier (.inr s)) :
    nfStep Γ (eqNFHom hConf hTerm) s n₁ n₂ ↔
      ∃ u : (initialAlgebra E₀).carrier (.inr s),
        rewStep Γ (initialAlgebra E₀) s n₁.1 u ∧ eqNFHom hConf hTerm (.inr s) u = n₂ :=
  Iff.rfl

/-- Specialization of `IsCoherent` to `eqNFHom` on `initialAlgebra E₀`. -/
theorem isCoherent_eqNFHom_iff {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    IsCoherent Γ (eqNFHom hConf hTerm) ↔
      ∀ (s : sig.SysSorts) (b₁ b₂ : (initialAlgebra E₀).carrier (.inr s)),
        rewStep Γ (initialAlgebra E₀) s b₁ b₂ →
        nfRewRel Γ (eqNFHom hConf hTerm) s
          (eqNFHom hConf hTerm (.inr s) b₁) (eqNFHom hConf hTerm (.inr s) b₂) :=
  Iff.rfl

/-- Vacuous `β`-coherence whenever `rewStep Γ B` is empty on every system sort. -/
theorem isCoherent_of_rewStep_empty {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hempty : ∀ s b₁ b₂, ¬ rewStep Γ B s b₁ b₂) : IsCoherent Γ β :=
  fun s b₁ b₂ h ↦ False.elim (hempty s b₁ b₂ h)

/-- Single-step diagram criterion for `β`-coherence: if every step `b₁ ⇒_{Γ/B} b₂` can be
simulated from `(β b₁).1` by a single step `(β b₁).1 ⇒_{Γ/B} u` with `β u = β b₂` (or already
satisfies `β b₁ = β b₂`), then `Γ` is `β`-coherent. -/
theorem isCoherent_of_exists_rewStep {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hsim : ∀ s b₁ b₂, rewStep Γ B s b₁ b₂ →
      β (.inr s) b₁ = β (.inr s) b₂ ∨
        ∃ u, rewStep Γ B s (β (.inr s) b₁).1 u ∧ β (.inr s) u = β (.inr s) b₂) :
    IsCoherent Γ β := by
  intro s b₁ b₂ hstep
  rcases hsim s b₁ b₂ hstep with heq | ⟨u, hu, hβu⟩
  · rw [heq]; exact .refl
  · exact .single ⟨u, hu, hβu⟩

/-- Isomorphism invariance of `eqNFHom` normal-form carriers. -/
theorem msIso_eqNFHom_apply_eq {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B₁ : MSAlgebra.{u, v₁} msig} {B₂ : MSAlgebra.{u, v₂} msig} (iso : MSIso B₁ B₂)
    (hConf₁ : IsConfluent E₁ B₁) (hTerm₁ : IsTerminating E₁ B₁)
    (hConf₂ : IsConfluent E₁ B₂) (hTerm₂ : IsTerminating E₁ B₂)
    (u : msig.Sorts) (b : B₁.carrier u) :
    (eqNFHom hConf₂ hTerm₂ u (iso.hom u b)).1 =
      iso.hom u (eqNFHom hConf₁ hTerm₁ u b).1 := by
  have hred := eqRewRel_map_iso iso (normalFormOf_spec hTerm₁ u b)
  have hnf := (msIso_isNormalForm_iff iso).mp (normalFormOf hTerm₁ u b).2
  exact congrArg Subtype.val (normalFormOf_unique hConf₂ hTerm₂ hred hnf)

private lemma nfRewRel_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₁ : Set (CondEq sig.toMS)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    (hConf₁ : IsConfluent E₁ B₁) (hTerm₁ : IsTerminating E₁ B₁)
    (hConf₂ : IsConfluent E₁ B₂) (hTerm₂ : IsTerminating E₁ B₂)
    {s : sig.SysSorts} {n₁ n₂ : (eqNFAlgebra E₁ hTerm₁).toMS.carrier (.inr s)}
    (h : nfRewRel Γ (eqNFHom hConf₁ hTerm₁) s n₁ n₂) :
    nfRewRel Γ (eqNFHom hConf₂ hTerm₂) s
      ⟨iso.hom (.inr s) n₁.1, (msIso_isNormalForm_iff iso).mp n₁.2⟩
      ⟨iso.hom (.inr s) n₂.1, (msIso_isNormalForm_iff iso).mp n₂.2⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
      rcases hs with ⟨b₂, hstep, rfl⟩
      exact ih.tail ⟨iso.hom (.inr s) b₂, rewStep_map_iso iso hstep,
        Subtype.ext (msIso_eqNFHom_apply_eq iso hConf₁ hTerm₁ hConf₂ hTerm₂ (.inr s) b₂)⟩

/-- Transport of `nfRewRel` for `eqNFHom` along an `MSIso`. -/
theorem msIso_nfRewRel_eqNFHom_iff {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₁ : Set (CondEq sig.toMS)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    (hConf₁ : IsConfluent E₁ B₁) (hTerm₁ : IsTerminating E₁ B₁)
    (hConf₂ : IsConfluent E₁ B₂) (hTerm₂ : IsTerminating E₁ B₂)
    {s : sig.SysSorts} {n₁ n₂ : (eqNFAlgebra E₁ hTerm₁).toMS.carrier (.inr s)} :
    nfRewRel Γ (eqNFHom hConf₁ hTerm₁) s n₁ n₂ ↔
      nfRewRel Γ (eqNFHom hConf₂ hTerm₂) s
        ⟨iso.hom (.inr s) n₁.1, (msIso_isNormalForm_iff iso).mp n₁.2⟩
        ⟨iso.hom (.inr s) n₂.1, (msIso_isNormalForm_iff iso).mp n₂.2⟩ :=
  ⟨nfRewRel_map_iso iso hConf₁ hTerm₁ hConf₂ hTerm₂, fun h ↦ by
    have h' := nfRewRel_map_iso iso.symm hConf₂ hTerm₂ hConf₁ hTerm₁ h
    have eq₁ : (⟨iso.symm.hom (.inr s) (iso.hom (.inr s) n₁.1),
        (msIso_isNormalForm_iff iso.symm).mp ((msIso_isNormalForm_iff iso).mp n₁.2)⟩ :
        (eqNFAlgebra E₁ hTerm₁).toMS.carrier (.inr s)) = n₁ :=
      Subtype.ext (iso.hom_inv_apply (.inr s) n₁.1)
    have eq₂ : (⟨iso.symm.hom (.inr s) (iso.hom (.inr s) n₂.1),
        (msIso_isNormalForm_iff iso.symm).mp ((msIso_isNormalForm_iff iso).mp n₂.2)⟩ :
        (eqNFAlgebra E₁ hTerm₁).toMS.carrier (.inr s)) = n₂ :=
      Subtype.ext (iso.hom_inv_apply (.inr s) n₂.1)
    rwa [eq₁, eq₂] at h'⟩

private lemma isCoherent_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₁ : Set (CondEq sig.toMS)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    (hConf₁ : IsConfluent E₁ B₁) (hTerm₁ : IsTerminating E₁ B₁)
    (hConf₂ : IsConfluent E₁ B₂) (hTerm₂ : IsTerminating E₁ B₂)
    (hCoh : IsCoherent Γ (eqNFHom hConf₁ hTerm₁)) :
    IsCoherent Γ (eqNFHom hConf₂ hTerm₂) := by
  intro s b₁ b₂ hstep
  have hrel := nfRewRel_map_iso iso hConf₁ hTerm₁ hConf₂ hTerm₂
    (hCoh s _ _ (rewStep_map_iso iso.symm hstep))
  have eq₁ : (⟨iso.hom (.inr s) (eqNFHom hConf₁ hTerm₁ (.inr s) (iso.symm.hom (.inr s) b₁)).1,
      (msIso_isNormalForm_iff iso).mp
        (eqNFHom hConf₁ hTerm₁ (.inr s) (iso.symm.hom (.inr s) b₁)).2⟩ :
      (eqNFAlgebra E₁ hTerm₂).toMS.carrier (.inr s)) = eqNFHom hConf₂ hTerm₂ (.inr s) b₁ := by
    refine Subtype.ext ?_
    have h := msIso_eqNFHom_apply_eq iso hConf₁ hTerm₁ hConf₂ hTerm₂ (.inr s)
      (iso.inv (.inr s) b₁)
    rw [iso.inv_hom_apply] at h; exact h.symm
  have eq₂ : (⟨iso.hom (.inr s) (eqNFHom hConf₁ hTerm₁ (.inr s) (iso.symm.hom (.inr s) b₂)).1,
      (msIso_isNormalForm_iff iso).mp
        (eqNFHom hConf₁ hTerm₁ (.inr s) (iso.symm.hom (.inr s) b₂)).2⟩ :
      (eqNFAlgebra E₁ hTerm₂).toMS.carrier (.inr s)) = eqNFHom hConf₂ hTerm₂ (.inr s) b₂ := by
    refine Subtype.ext ?_
    have h := msIso_eqNFHom_apply_eq iso hConf₁ hTerm₁ hConf₂ hTerm₂ (.inr s)
      (iso.inv (.inr s) b₂)
    rw [iso.inv_hom_apply] at h; exact h.symm
  rwa [eq₁, eq₂] at hrel

/-- Transport of `IsCoherent` for `eqNFHom` along an `MSIso`. -/
theorem msIso_isCoherent_eqNFHom_iff {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₁ : Set (CondEq sig.toMS)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    (hConf₁ : IsConfluent E₁ B₁) (hTerm₁ : IsTerminating E₁ B₁)
    (hConf₂ : IsConfluent E₁ B₂) (hTerm₂ : IsTerminating E₁ B₂) :
    IsCoherent Γ (eqNFHom hConf₁ hTerm₁) ↔ IsCoherent Γ (eqNFHom hConf₂ hTerm₂) :=
  ⟨isCoherent_map_iso iso hConf₁ hTerm₁ hConf₂ hTerm₂,
   isCoherent_map_iso iso.symm hConf₂ hTerm₂ hConf₁ hTerm₁⟩

/-! ### 5. Abstract and Concrete Operational Preordered Algebras -/

/-- System-sort `Preorder` structure induced by `nfRewRel Γ β s`. -/
@[instance_reducible] def nfPreorder {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N) (s : sig.SysSorts) :
    Preorder (N.toMS.carrier (.inr s)) where
  le := nfRewRel Γ β s
  le_refl := nfRewRel_refl Γ β s
  le_trans _ _ _ := nfRewRel_trans

private lemma map_β_incl_id {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {N : NFAlgebra B} (β : NFHom B N) :
    ∀ {w : List msig.Sorts} (xs : ArgList N.toMS.carrier w),
      (xs.map N.incl).map β = xs
  | _, .nil => rfl
  | _, .cons _ ns => by simp [map_β_incl_id β ns]

private lemma nfStep_op_single {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) {w₁ w₂ : List (sig.DataSorts ⊕ sig.SysSorts)}
    {s₀ s : sig.SysSorts} (f : sig.op (w₁ ++ .inr s₀ :: w₂) (.inr s))
    (left : ArgList N.toMS.carrier w₁) (right : ArgList N.toMS.carrier w₂)
    {n₁ n₂ : N.toMS.carrier (.inr s₀)} (hstep : nfStep Γ β s₀ n₁ n₂) :
    nfRewRel Γ β s
      (N.toMS.op f (left.append (.cons n₁ right)))
      (N.toMS.op f (left.append (.cons n₂ right))) := by
  rcases hstep with ⟨m₂, hm₂, hβm₂⟩
  let leftB : ArgList B.carrier w₁ := left.map N.incl
  let rightB : ArgList B.carrier w₂ := right.map N.incl
  let ctx : SysAlgContext sig B s₀ s := .step f leftB .hole rightB
  have hN := hCoh.map_rewRel (ctx.rewRel_congr Γ B (.single hm₂))
  simp only [ctx, SysAlgContext.eval_step, SysAlgContext.eval_hole] at hN
  have hlhs : β (.inr s) (B.op f (leftB.append (.cons n₁.1 rightB))) =
      N.toMS.op f (left.append (.cons n₁ right)) := by
    rw [β.hom.map_op, AlgContext.argList_map_append]
    simp [leftB, rightB, map_β_incl_id β]
  have hrhs : β (.inr s) (B.op f (leftB.append (.cons m₂ rightB))) =
      N.toMS.op f (left.append (.cons n₂ right)) := by
    rw [β.hom.map_op, AlgContext.argList_map_append]
    simp [leftB, rightB, map_β_incl_id β, hβm₂]
  rwa [hlhs, hrhs] at hN

private lemma nfRewRel_op_single {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) {w₁ w₂ : List (sig.DataSorts ⊕ sig.SysSorts)}
    {s₀ s : sig.SysSorts} (f : sig.op (w₁ ++ .inr s₀ :: w₂) (.inr s))
    (left : ArgList N.toMS.carrier w₁) (right : ArgList N.toMS.carrier w₂)
    {n₁ n₂ : N.toMS.carrier (.inr s₀)} (hrel : nfRewRel Γ β s₀ n₁ n₂) :
    nfRewRel Γ β s
      (N.toMS.op f (left.append (.cons n₁ right)))
      (N.toMS.op f (left.append (.cons n₂ right))) := by
  induction hrel with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (nfStep_op_single hCoh f left right hs)

/-- Pointwise argument congruence of `nfRewRel Γ β` on prefix-appended argument lists under
`β`-coherence. -/
theorem nfRewRel_op_congr_aux {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) {s : sig.SysSorts} :
    ∀ {w₁ w₂ : List (sig.DataSorts ⊕ sig.SysSorts)}
      (f : sig.op (w₁ ++ w₂) (.inr s))
      (left : ArgList N.toMS.carrier w₁)
      {xs ys : ArgList N.toMS.carrier w₂},
      PointwiseRel sig N.toMS.carrier (nfPreorder Γ β) xs ys →
      nfRewRel Γ β s (N.toMS.op f (left.append xs)) (N.toMS.op f (left.append ys))
  | _, [], _, _, .nil, .nil, _ => .refl
  | w₁, u :: w₂, f, left, .cons x xs, .cons y ys, .cons hxy hrest => by
      let f' : sig.op ((w₁ ++ [u]) ++ w₂) (.inr s) :=
        cast (congrArg (fun w ↦ sig.op w (.inr s)) (List.append_assoc w₁ [u] w₂).symm) f
      have hcast : ∀ (zs : ArgList N.toMS.carrier w₂) (z : N.toMS.carrier u),
          N.toMS.op f (left.append (.cons z zs)) =
            N.toMS.op f' ((left.append (.cons z .nil)).append zs) := fun zs z ↦
        eq_op_of_heq (B := N.toMS) (List.append_assoc w₁ [u] w₂).symm (cast_heq _ f).symm
          (eq_append_snoc_heq z zs left)
      have h1 : nfRewRel Γ β s
          (N.toMS.op f (left.append (.cons x xs)))
          (N.toMS.op f (left.append (.cons y xs))) := by
        cases u with
        | inl _ => change x = y at hxy; subst hxy; exact .refl
        | inr _ => exact nfRewRel_op_single hCoh f left xs hxy
      have h2 : nfRewRel Γ β s
          (N.toMS.op f (left.append (.cons y xs)))
          (N.toMS.op f (left.append (.cons y ys))) := by
        rw [hcast xs y, hcast ys y]
        exact nfRewRel_op_congr_aux hCoh f' (left.append (.cons y .nil)) hrest
      exact h1.trans h2

/-- Abstract operational preordered algebra `(N, ⇒*_{Γ/β})` constructed when `Γ` is
`β`-coherent. -/
def nfPOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) : POAlgebra.{u, v} sig where
  toMS := N.toMS
  le := nfPreorder Γ β
  monotone' {w _} f _ _ h :=
    nfRewRel_op_congr_aux hCoh (w₁ := []) (w₂ := w) f .nil h

@[simp] lemma nfPOA_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) : (nfPOA Γ β hCoh).toMS = N.toMS := rfl

@[simp] lemma nfPOA_le {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) (s : sig.SysSorts) (n₁ n₂ : N.toMS.carrier (.inr s)) :
    ((nfPOA Γ β hCoh).le s).le n₁ n₂ ↔ nfRewRel Γ β s n₁ n₂ := Iff.rfl

/-- Under `β`-coherence, `β` defines a `POA` homomorphism `rewPOA Γ B → nfPOA Γ β hCoh`. -/
def nfHomToPOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) : POAHom (rewPOA Γ B) (nfPOA Γ β hCoh) where
  toMS := β.hom
  monotone' _ _ _ h := hCoh.map_rewRel h

@[simp] lemma nfHomToPOA_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) : (nfHomToPOA Γ β hCoh).toMS = β.hom := rfl

@[simp] lemma nfHomToPOA_apply {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) (u : sig.DataSorts ⊕ sig.SysSorts) (b : B.carrier u) :
    nfHomToPOA Γ β hCoh u b = β u b := rfl

/-- Concrete operational preordered algebra `(N_{E₁ / E₀}, ⇒*_{Γ/⟦_⟧})` on normal forms of `E₁`
modulo `E₀` when `Γ` is coherent with respect to `eqNFHom hConf hTerm`. -/
noncomputable def compRewPOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) : POAlgebra.{u, u} sig :=
  nfPOA Γ (eqNFHom hConf hTerm) hCoh

/-- Canonical `POA` homomorphism `(0_{E₀}, ⇒*_{Γ/E₀}) → compRewPOA Γ hConf hTerm hCoh` given by
`eqNFHom hConf hTerm`. -/
noncomputable def compRewPOAHom {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) :
    POAHom (rewPOA Γ (initialAlgebra E₀)) (compRewPOA Γ hConf hTerm hCoh) :=
  nfHomToPOA Γ (eqNFHom hConf hTerm) hCoh

/-! ### 6. Abstract and Concrete Soundness of Operational Semantics -/

/-- Abstract soundness of operational rewriting: under `β`-coherence, every many-sorted algebra
homomorphism `β' : N.toMS → B'` lifts to a `POA` homomorphism `nfPOA Γ β hCoh → rewPOA Γ B'`. -/
def nfSoundnessHom {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) {B' : MSAlgebra.{u, v₂} sig.toMS} (β' : MSHom N.toMS B') :
    POAHom (nfPOA Γ β hCoh) (rewPOA Γ B') where
  toMS := β'
  monotone' s {_ _} hrel := by
    let ψ : POAHom (rewPOA Γ B) (rewPOA Γ B') :=
      rewLiftHom Γ (rewPOA_models Γ B') (β'.comp β.hom)
    induction hrel with
    | refl => exact rewRel_refl Γ B' s _
    | @tail b m _ hstep ih =>
        rcases hstep with ⟨b₂, hb₂, hβb₂⟩
        have hψ : rewRel Γ B' s (ψ (.inr s) b.1) (ψ (.inr s) b₂) :=
          ψ.monotone s (.single hb₂)
        have hl : ψ (.inr s) b.1 = β' (.inr s) b := by
          change β' (.inr s) (β (.inr s) b.1) = β' (.inr s) b
          rw [β.apply_incl (.inr s) b]
        have hr : ψ (.inr s) b₂ = β' (.inr s) m := by
          change β' (.inr s) (β (.inr s) b₂) = β' (.inr s) m
          rw [hβb₂]
        rw [hl, hr] at hψ
        exact rewRel_trans ih hψ

@[simp] lemma nfSoundnessHom_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) {B' : MSAlgebra.{u, v₂} sig.toMS} (β' : MSHom N.toMS B') :
    (nfSoundnessHom Γ β hCoh β').toMS = β' := rfl

@[simp] lemma nfSoundnessHom_apply {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {N : NFAlgebra B} (β : NFHom B N)
    (hCoh : IsCoherent Γ β) {B' : MSAlgebra.{u, v₂} sig.toMS} (β' : MSHom N.toMS B')
    (u : sig.DataSorts ⊕ sig.SysSorts) (n : N.toMS.carrier u) :
    nfSoundnessHom Γ β hCoh β' u n = β' u n := rfl

/-- Concrete soundness `POA` homomorphism `nfPOA Γ (eqNFHom hConf hTerm) hCoh →
rewPOA Γ (initialAlgebra (E₀ ∪ E₁))` induced by `(eqNFIsoInitial ...).inv`. -/
noncomputable def concreteSoundnessHom {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) :
    POAHom (nfPOA Γ (eqNFHom hConf hTerm) hCoh) (rewPOA Γ (initialAlgebra (E₀ ∪ E₁))) :=
  nfSoundnessHom Γ (eqNFHom hConf hTerm) hCoh (eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv

@[simp] lemma concreteSoundnessHom_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) :
    (concreteSoundnessHom Γ hE₀ hE₁ hConf hTerm hCoh).toMS =
      (eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv := rfl

/-- Concrete soundness of the hybrid computational method: under coherence of `Γ` with respect to
`eqNFHom hConf hTerm`, the inverse isomorphism `N_{E₁ / E₀} → 0_{E₀ ∪ E₁}` maps operational
transitions `nfRewRel` into denotational transitions `rewRel` on `initialAlgebra (E₀ ∪ E₁)`. -/
theorem concrete_soundness {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm))
    {s : sig.SysSorts} {n₁ n₂ : (eqNFAlgebra E₁ hTerm).toMS.carrier (.inr s)}
    (h : nfRewRel Γ (eqNFHom hConf hTerm) s n₁ n₂) :
    rewRel Γ (initialAlgebra (E₀ ∪ E₁)) s
      ((eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv (.inr s) n₁)
      ((eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv (.inr s) n₂) :=
  (concreteSoundnessHom Γ hE₀ hE₁ hConf hTerm hCoh).monotone s h

/-! ### 6. Counterexamples to the Multi-Step Gloss in Example  -/

/-- Literal multi-step gloss of `IsCoherent` stated in Example
(`RewAdj.tex:2053-2058`): every one-step transition `t₁ →_{Γ/E₀} t₂` can be matched from the
normal form `⟦t₁⟧` by multi-step `⇒*_{Γ/E₀}` to some `u` with `⟦u⟧ = ⟦t₂⟧` (omitting
intermediate `E₁`-normalizations). -/
def CohMultiStepGloss {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) : Prop :=
  ∀ (s : sig.SysSorts) (t₁ t₂ : (initialAlgebra E₀).carrier (.inr s)),
    rewStep Γ (initialAlgebra E₀) s t₁ t₂ →
    ∃ u : (initialAlgebra E₀).carrier (.inr s),
      rewRel Γ (initialAlgebra E₀) s (eqNFHom hConf hTerm (.inr s) t₁).1 u ∧
      eqNFHom hConf hTerm (.inr s) u = eqNFHom hConf hTerm (.inr s) t₂

private lemma nullary_algContext_eq {Op : List (PEmpty.{1} ⊕ Unit) → PEmpty.{1} ⊕ Unit → Type}
    (hNull : ∀ {w u}, Op w u → w = [])
    {B : MSAlgebra.{0, 0} (POASignature.mk PEmpty.{1} Unit Op).toMS}
    {hole : PEmpty.{1} ⊕ Unit} :
    ∀ {out : PEmpty.{1} ⊕ Unit} (c : AlgContext _ B hole out) (b : B.carrier hole),
      hole = out ∧ HEq (c.eval b) b
  | _, .hole, _ => ⟨rfl, HEq.rfl⟩
  | _, .step (w₁ := w₁) f _ _ _, _ => by
      have hw := hNull f
      cases w₁ <;> simp at hw

private lemma nullary_sysAlgContext_eq {Op : List (PEmpty.{1} ⊕ Unit) → PEmpty.{1} ⊕ Unit → Type}
    (hNull : ∀ {w u}, Op w u → w = [])
    {B : MSAlgebra.{0, 0} (POASignature.mk PEmpty.{1} Unit Op).toMS}
    {hole : Unit} :
    ∀ {out : Unit} (c : SysAlgContext ⟨PEmpty.{1}, Unit, Op⟩ B hole out)
      (b : B.carrier (.inr hole)),
      hole = out ∧ c.eval b = b
  | _, .hole, _ => ⟨rfl, rfl⟩
  | _, .step (w₁ := w₁) f _ _ _, _ => by
      have hw := hNull f
      cases w₁ <;> simp at hw

private lemma rewRel_map_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)}
    (h : rewRel Γ B₁ s b b') :
    rewRel Γ B₂ s (iso.hom (.inr s) b) (iso.hom (.inr s) b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (rewStep_map_iso iso hs)

private lemma rewRel_of_iso {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B₁ : MSAlgebra.{u, v₁} sig.toMS} {B₂ : MSAlgebra.{u, v₂} sig.toMS} (iso : MSIso B₁ B₂)
    {s : sig.SysSorts} {b b' : B₁.carrier (.inr s)} :
    rewRel Γ B₁ s b b' ↔ rewRel Γ B₂ s (iso.hom (.inr s) b) (iso.hom (.inr s) b') :=
  ⟨rewRel_map_iso iso, fun h ↦ by
    have h' := rewRel_map_iso iso.symm h
    change rewRel Γ B₁ s
      (iso.inv (.inr s) (iso.hom (.inr s) b)) (iso.inv (.inr s) (iso.hom (.inr s) b')) at h'
    rwa [iso.hom_inv_apply, iso.hom_inv_apply] at h'⟩

/-- Three-element value carrier for the first `CohMultiStepGloss` counterexample. -/
inductive CohEx1Val : Type where
  | a | b | c
  deriving DecidableEq

/-- Constant symbols `{a, b, c}` for the first `CohMultiStepGloss` counterexample. -/
inductive CohEx1Op : List (PEmpty.{1} ⊕ Unit) → PEmpty.{1} ⊕ Unit → Type where
  | a : CohEx1Op [] (.inr ())
  | b : CohEx1Op [] (.inr ())
  | c : CohEx1Op [] (.inr ())

private lemma cohEx1Op_nullary : ∀ {w u}, CohEx1Op w u → w = []
  | _, _, .a | _, _, .b | _, _, .c => rfl

/-- Three-constant signature for the first `CohMultiStepGloss` counterexample. -/
@[reducible] def cohEx1Sig : POASignature.{0} := ⟨PEmpty.{1}, Unit, CohEx1Op⟩

/-- Three-element algebra over `cohEx1Sig`. -/
@[reducible] def cohEx1Alg : MSAlgebra.{0, 0} cohEx1Sig.toMS where
  carrier | .inl e => PEmpty.elim e | .inr () => CohEx1Val
  op {w s} fn args := match w, s, fn, args with
    | _, _, .a, .nil => .a
    | _, _, .b, .nil => .b
    | _, _, .c, .nil => .c

private def cohEx1Reify : CohEx1Val → GroundTerm cohEx1Sig.toMS (.inr ())
  | .a => .app CohEx1Op.a .nil
  | .b => .app CohEx1Op.b .nil
  | .c => .app CohEx1Op.c .nil

private noncomputable def cohEx1Iso :
    MSIso (initialAlgebra (∅ : Set (CondEq cohEx1Sig.toMS))) cohEx1Alg :=
  msIsoOfBijective (initialAlgebra.lift ∅ (fun _ h ↦ False.elim h)) fun u ↦ by
    rcases u with e | ⟨⟩
    · exact PEmpty.elim e
    · refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ⟨Quot.mk _ (cohEx1Reify y), by cases y <;> rfl⟩⟩
      obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁
      obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
      rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
      rcases t₁ with e | ⟨fn₁, args₁⟩; · exact e.elim
      rcases t₂ with e | ⟨fn₂, args₂⟩; · exact e.elim
      cases fn₁ <;> cases args₁ <;> cases fn₂ <;> cases args₂ <;> cases hq <;> rfl

/-- Empty variable family over `cohEx1Sig`. -/
abbrev CohEx1EmptyVars : PEmpty.{1} ⊕ Unit → Type := fun _ ↦ PEmpty

/-- Equation `a = b` over `cohEx1Sig`. -/
@[reducible] def cohEx1EqAB : CondEq cohEx1Sig.toMS where
  vars := CohEx1EmptyVars; premises := []; sort := .inr ()
  lhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.a) .nil
  rhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.b) .nil

/-- Transition `b → a` over `cohEx1Sig`. -/
@[reducible] def cohEx1RuleBA : CondTrans cohEx1Sig where
  vars := CohEx1EmptyVars; premises := []; sort := ()
  lhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.b) .nil
  rhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.a) .nil

/-- Transition `a → c` over `cohEx1Sig`. -/
@[reducible] def cohEx1RuleAC : CondTrans cohEx1Sig where
  vars := CohEx1EmptyVars; premises := []; sort := ()
  lhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.a) .nil
  rhs := .app (cohEx1Sig.toMS.injOp CohEx1Op.c) .nil

/-- Equation set `E₁ = {a = b}` for the first `CohMultiStepGloss` counterexample. -/
def cohEx1E1 : Set (CondEq cohEx1Sig.toMS) := {cohEx1EqAB}

/-- Transition set `Γ = {b → a, a → c}` for the first `CohMultiStepGloss` counterexample. -/
def cohEx1Gamma : Set (CondTrans cohEx1Sig) := {cohEx1RuleBA, cohEx1RuleAC}

private lemma cohEx1_eqStep_iff {u : PEmpty.{1} ⊕ Unit} {x y : cohEx1Alg.carrier u} :
    eqStep cohEx1E1 cohEx1Alg u x y ↔
      ∃ h : u = .inr (),
        cast (congrArg cohEx1Alg.carrier h) x = .a ∧
        cast (congrArg cohEx1Alg.carrier h) y = .b := by
  constructor
  · rintro ⟨e, he, θ, c, _, hx, hy⟩
    rcases he with rfl
    obtain ⟨rfl, hc⟩ := nullary_algContext_eq cohEx1Op_nullary c
      ((cohEx1Alg.expandConstants θ).eval cohEx1EqAB.lhs)
    obtain ⟨_, hc2⟩ := nullary_algContext_eq cohEx1Op_nullary c
      ((cohEx1Alg.expandConstants θ).eval cohEx1EqAB.rhs)
    rw [eq_of_heq hc] at hx; rw [eq_of_heq hc2] at hy
    exact ⟨rfl, hx, hy⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨cohEx1EqAB, rfl, fun _ e ↦ e.elim, .hole, (fun _ h ↦ by cases h), rfl, rfl⟩

private lemma cohEx1_alg_isTerminating : IsTerminating cohEx1E1 cohEx1Alg := by
  rintro (e | ⟨⟩); · exact e.elim
  let m : CohEx1Val → ℕ | .a => 1 | .b => 0 | .c => 0
  refine Subrelation.wf (fun {y x} h ↦ ?_) (InvImage.wf m Nat.lt_wfRel.wf)
  obtain ⟨_, hx, hy⟩ := cohEx1_eqStep_iff.mp h
  change m y < m x
  have hx' : x = .a := hx; have hy' : y = .b := hy
  rw [hx', hy']; decide

private lemma cohEx1_alg_isConfluent : IsConfluent cohEx1E1 cohEx1Alg :=
  cohEx1_alg_isTerminating.isConfluent_of_isLocallyConfluent fun u x y z hxy hxz ↦ by
    obtain ⟨rfl, hx₁, hy⟩ := cohEx1_eqStep_iff.mp hxy
    obtain ⟨_, hx₂, hz⟩ := cohEx1_eqStep_iff.mp hxz
    have heq : y = z := by
      have : y = .b := hy
      have : z = .b := hz
      subst_vars; rfl
    rw [heq]; exact ⟨z, .refl, .refl⟩

private lemma cohEx1_rewStep_iff {x y : CohEx1Val} :
    rewStep cohEx1Gamma cohEx1Alg () x y ↔ (x = .b ∧ y = .a) ∨ (x = .a ∧ y = .c) := by
  constructor
  · rintro ⟨_, γ, hγ, θ, c, _, _, hx, hy⟩
    rcases hγ with rfl | rfl
    · obtain ⟨_, hc⟩ := nullary_sysAlgContext_eq cohEx1Op_nullary c
        ((cohEx1Alg.expandConstants θ).eval cohEx1RuleBA.lhs)
      obtain ⟨_, hc2⟩ := nullary_sysAlgContext_eq cohEx1Op_nullary c
        ((cohEx1Alg.expandConstants θ).eval cohEx1RuleBA.rhs)
      rw [hc] at hx; rw [hc2] at hy
      exact Or.inl ⟨hx, hy⟩
    · obtain ⟨_, hc⟩ := nullary_sysAlgContext_eq cohEx1Op_nullary c
        ((cohEx1Alg.expandConstants θ).eval cohEx1RuleAC.lhs)
      obtain ⟨_, hc2⟩ := nullary_sysAlgContext_eq cohEx1Op_nullary c
        ((cohEx1Alg.expandConstants θ).eval cohEx1RuleAC.rhs)
      rw [hc] at hx; rw [hc2] at hy
      exact Or.inr ⟨hx, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, cohEx1RuleBA, Or.inl rfl, fun _ e ↦ e.elim, .hole,
        (fun _ h ↦ by change _ ∈ POAAtom.eqSet _ at h; rw [POAAtom.mem_eqSet_iff] at h; cases h),
        (fun _ h ↦ by
          change _ ∈ POAAtom.transSet _ at h; rw [POAAtom.mem_transSet_iff] at h; cases h),
        rfl, rfl⟩
    · exact ⟨0, cohEx1RuleAC, Or.inr rfl, fun _ e ↦ e.elim, .hole,
        (fun _ h ↦ by change _ ∈ POAAtom.eqSet _ at h; rw [POAAtom.mem_eqSet_iff] at h; cases h),
        (fun _ h ↦ by
          change _ ∈ POAAtom.transSet _ at h; rw [POAAtom.mem_transSet_iff] at h; cases h),
        rfl, rfl⟩

private lemma cohEx1_alg_nf_b :
    (eqNFHom cohEx1_alg_isConfluent cohEx1_alg_isTerminating (.inr ()) .b).1 = .b :=
  congrArg Subtype.val (normalFormOf_unique cohEx1_alg_isConfluent cohEx1_alg_isTerminating
    .refl fun y hy ↦ by obtain ⟨_, hx, _⟩ := cohEx1_eqStep_iff.mp hy; cases hx)

private lemma cohEx1_alg_nf_c :
    (eqNFHom cohEx1_alg_isConfluent cohEx1_alg_isTerminating (.inr ()) .c).1 = .c :=
  congrArg Subtype.val (normalFormOf_unique cohEx1_alg_isConfluent cohEx1_alg_isTerminating
    .refl fun y hy ↦ by obtain ⟨_, hx, _⟩ := cohEx1_eqStep_iff.mp hy; cases hx)

private lemma cohEx1_alg_nf_a :
    (eqNFHom cohEx1_alg_isConfluent cohEx1_alg_isTerminating (.inr ()) .a).1 = .b :=
  congrArg Subtype.val (normalFormOf_unique cohEx1_alg_isConfluent cohEx1_alg_isTerminating
    (.single (cohEx1_eqStep_iff.mpr ⟨rfl, rfl, rfl⟩))
    fun y hy ↦ by obtain ⟨_, hx, _⟩ := cohEx1_eqStep_iff.mp hy; cases hx)

/-- `CohMultiStepGloss` does **not** imply `IsCoherent` (`RewAdj.tex:2053-2058`): for `E₀ = ∅`,
`E₁ = {a = b}`, and `Γ = {b → a, a → c}`, every `rewStep` satisfies the multi-step gloss (`b → a`
in `0` steps, `a → c` via `b → a → c` in `2` steps), yet `nfStep` from `b` only reaches `b`, so
`¬ IsCoherent Γ ⟦_⟧`. -/
theorem cohGloss_not_imp_isCoherent :
    ∃ (sig : POASignature.{0}) (Γ : Set (CondTrans sig)) (E₀ E₁ : Set (CondEq sig.toMS))
      (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀)),
      CohMultiStepGloss Γ hConf hTerm ∧ ¬ IsCoherent Γ (eqNFHom hConf hTerm) := by
  have hTerm := (msIso_isTerminating_iff cohEx1Iso).mpr cohEx1_alg_isTerminating
  have hConf := (msIso_isConfluent_iff cohEx1Iso).mpr cohEx1_alg_isConfluent
  refine ⟨cohEx1Sig, cohEx1Gamma, ∅, cohEx1E1, hConf, hTerm, ?_, ?_⟩
  · intro ⟨⟩ t₁ t₂ ht
    have ht' := (msIso_rewStep_iff cohEx1Iso).mp ht
    have hnf : ∀ x : (initialAlgebra (∅ : Set (CondEq cohEx1Sig.toMS))).carrier (.inr ()),
        cohEx1Iso.hom (.inr ()) (eqNFHom hConf hTerm (.inr ()) x).1 =
          (eqNFHom cohEx1_alg_isConfluent cohEx1_alg_isTerminating (.inr ())
            (cohEx1Iso.hom (.inr ()) x)).1 :=
      fun x ↦ (msIso_eqNFHom_apply_eq cohEx1Iso hConf hTerm
        cohEx1_alg_isConfluent cohEx1_alg_isTerminating (.inr ()) x).symm
    rcases cohEx1_rewStep_iff.mp ht' with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨t₁, ?_, Subtype.ext ?_⟩
      · refine (rewRel_of_iso cohEx1Iso).mpr ?_
        rw [hnf, hx, cohEx1_alg_nf_b]; exact .refl
      · have hinj : ∀ {x y : (initialAlgebra (∅ : Set (CondEq cohEx1Sig.toMS))).carrier (.inr ())},
            cohEx1Iso.hom (.inr ()) x = cohEx1Iso.hom (.inr ()) y → x = y := fun h ↦ by
          have h' := congrArg (cohEx1Iso.inv (.inr ())) h
          simpa using h'
        exact hinj (by rw [hnf, hnf, hx, hy, cohEx1_alg_nf_b, cohEx1_alg_nf_a])
    · refine ⟨t₂, ?_, rfl⟩
      refine (rewRel_of_iso cohEx1Iso).mpr ?_
      rw [hnf, hx, cohEx1_alg_nf_a]
      exact (Relation.ReflTransGen.single (cohEx1_rewStep_iff.mpr (Or.inl ⟨rfl, rfl⟩))).tail
        (cohEx1_rewStep_iff.mpr (Or.inr ⟨rfl, hy⟩))
  · intro hCoh
    have hCohAlg := (msIso_isCoherent_eqNFHom_iff cohEx1Iso hConf hTerm
      cohEx1_alg_isConfluent cohEx1_alg_isTerminating).mp hCoh
    have hrel := hCohAlg () .a .c (cohEx1_rewStep_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    have hinv : ∀ {n₁ n₂ : (eqNFAlgebra cohEx1E1 cohEx1_alg_isTerminating).toMS.carrier (.inr ())},
        nfRewRel cohEx1Gamma (eqNFHom cohEx1_alg_isConfluent cohEx1_alg_isTerminating) () n₁ n₂ →
        n₁.1 = .b → n₂.1 = .b := by
      intro n₁ n₂ hr hb
      induction hr with
      | refl => exact hb
      | tail _ hs ih =>
          rcases hs with ⟨b₂, hbstep, rfl⟩
          rcases cohEx1_rewStep_iff.mp hbstep with ⟨h1, rfl⟩ | ⟨h1, _⟩
          · exact cohEx1_alg_nf_a
          · rw [ih] at h1; cases h1
    have hcb : CohEx1Val.c = .b :=
      cohEx1_alg_nf_c.symm.trans (hinv hrel cohEx1_alg_nf_a)
    cases hcb

/-- Five-element value carrier for the second `CohMultiStepGloss` counterexample. -/
inductive CohEx2Val : Type where
  | a | b | c0 | c | d
  deriving DecidableEq

/-- Constant symbols `{a, b, c0, c, d}` for the second `CohMultiStepGloss` counterexample. -/
inductive CohEx2Op : List (PEmpty.{1} ⊕ Unit) → PEmpty.{1} ⊕ Unit → Type where
  | a : CohEx2Op [] (.inr ())
  | b : CohEx2Op [] (.inr ())
  | c0 : CohEx2Op [] (.inr ())
  | c : CohEx2Op [] (.inr ())
  | d : CohEx2Op [] (.inr ())

private lemma cohEx2Op_nullary : ∀ {w u}, CohEx2Op w u → w = []
  | _, _, .a | _, _, .b | _, _, .c0 | _, _, .c | _, _, .d => rfl

/-- Five-constant signature for the second `CohMultiStepGloss` counterexample. -/
@[reducible] def cohEx2Sig : POASignature.{0} := ⟨PEmpty.{1}, Unit, CohEx2Op⟩

/-- Five-element algebra over `cohEx2Sig`. -/
@[reducible] def cohEx2Alg : MSAlgebra.{0, 0} cohEx2Sig.toMS where
  carrier | .inl e => PEmpty.elim e | .inr () => CohEx2Val
  op {w s} fn args := match w, s, fn, args with
    | _, _, .a, .nil => .a | _, _, .b, .nil => .b | _, _, .c0, .nil => .c0
    | _, _, .c, .nil => .c | _, _, .d, .nil => .d

private def cohEx2Reify : CohEx2Val → GroundTerm cohEx2Sig.toMS (.inr ())
  | .a => .app CohEx2Op.a .nil | .b => .app CohEx2Op.b .nil
  | .c0 => .app CohEx2Op.c0 .nil | .c => .app CohEx2Op.c .nil | .d => .app CohEx2Op.d .nil

private noncomputable def cohEx2Iso :
    MSIso (initialAlgebra (∅ : Set (CondEq cohEx2Sig.toMS))) cohEx2Alg :=
  msIsoOfBijective (initialAlgebra.lift ∅ (fun _ h ↦ False.elim h)) fun u ↦ by
    rcases u with e | ⟨⟩
    · exact PEmpty.elim e
    · refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ⟨Quot.mk _ (cohEx2Reify y), by cases y <;> rfl⟩⟩
      obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁
      obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
      rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
      rcases t₁ with e | ⟨fn₁, args₁⟩; · exact e.elim
      rcases t₂ with e | ⟨fn₂, args₂⟩; · exact e.elim
      cases fn₁ <;> cases args₁ <;> cases fn₂ <;> cases args₂ <;> cases hq <;> rfl

/-- Empty variable family over `cohEx2Sig`. -/
abbrev CohEx2EmptyVars : PEmpty.{1} ⊕ Unit → Type := fun _ ↦ PEmpty

/-- Equation `a = b` over `cohEx2Sig`. -/
@[reducible] def cohEx2EqAB : CondEq cohEx2Sig.toMS where
  vars := CohEx2EmptyVars; premises := []; sort := .inr ()
  lhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.a) .nil
  rhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.b) .nil

/-- Equation `c₀ = c` over `cohEx2Sig`. -/
@[reducible] def cohEx2EqC0C : CondEq cohEx2Sig.toMS where
  vars := CohEx2EmptyVars; premises := []; sort := .inr ()
  lhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.c0) .nil
  rhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.c) .nil

/-- Transition `c₀ → d` over `cohEx2Sig`. -/
@[reducible] def cohEx2RuleC0D : CondTrans cohEx2Sig where
  vars := CohEx2EmptyVars; premises := []; sort := ()
  lhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.c0) .nil
  rhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.d) .nil

/-- Transition `c → a` over `cohEx2Sig`. -/
@[reducible] def cohEx2RuleCA : CondTrans cohEx2Sig where
  vars := CohEx2EmptyVars; premises := []; sort := ()
  lhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.c) .nil
  rhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.a) .nil

/-- Transition `b → d` over `cohEx2Sig`. -/
@[reducible] def cohEx2RuleBD : CondTrans cohEx2Sig where
  vars := CohEx2EmptyVars; premises := []; sort := ()
  lhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.b) .nil
  rhs := .app (cohEx2Sig.toMS.injOp CohEx2Op.d) .nil

/-- Equation set `E₁ = {a = b, c₀ = c}` for the second `CohMultiStepGloss` counterexample. -/
def cohEx2E1 : Set (CondEq cohEx2Sig.toMS) := {cohEx2EqAB, cohEx2EqC0C}

/-- Transition set `Γ = {c₀ → d, c → a, b → d}` for the second counterexample. -/
def cohEx2Gamma : Set (CondTrans cohEx2Sig) :=
  {cohEx2RuleC0D, cohEx2RuleCA, cohEx2RuleBD}

private lemma cohEx2_eqStep_iff {u : PEmpty.{1} ⊕ Unit} {x y : cohEx2Alg.carrier u} :
    eqStep cohEx2E1 cohEx2Alg u x y ↔
      ∃ h : u = .inr (),
        (cast (congrArg cohEx2Alg.carrier h) x = .a ∧
         cast (congrArg cohEx2Alg.carrier h) y = .b) ∨
        (cast (congrArg cohEx2Alg.carrier h) x = .c0 ∧
         cast (congrArg cohEx2Alg.carrier h) y = .c) := by
  constructor
  · rintro ⟨e, he, θ, c, _, hx, hy⟩
    rcases he with rfl | rfl
    · obtain ⟨rfl, hc⟩ := nullary_algContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2EqAB.lhs)
      obtain ⟨_, hc2⟩ := nullary_algContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2EqAB.rhs)
      rw [eq_of_heq hc] at hx; rw [eq_of_heq hc2] at hy
      exact ⟨rfl, Or.inl ⟨hx, hy⟩⟩
    · obtain ⟨rfl, hc⟩ := nullary_algContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2EqC0C.lhs)
      obtain ⟨_, hc2⟩ := nullary_algContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2EqC0C.rhs)
      rw [eq_of_heq hc] at hx; rw [eq_of_heq hc2] at hy
      exact ⟨rfl, Or.inr ⟨hx, hy⟩⟩
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨cohEx2EqAB, Or.inl rfl, fun _ e ↦ e.elim, .hole, (fun _ h ↦ by cases h), rfl, rfl⟩
    · exact ⟨cohEx2EqC0C, Or.inr rfl, fun _ e ↦ e.elim, .hole, (fun _ h ↦ by cases h), rfl, rfl⟩

private lemma cohEx2_alg_isTerminating : IsTerminating cohEx2E1 cohEx2Alg := by
  rintro (e | ⟨⟩); · exact e.elim
  let m : CohEx2Val → ℕ | .a | .c0 => 1 | .b | .c | .d => 0
  refine Subrelation.wf (fun {y x} h ↦ ?_) (InvImage.wf m Nat.lt_wfRel.wf)
  obtain ⟨_, hxy⟩ := cohEx2_eqStep_iff.mp h
  change m y < m x
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    (have hx' : x = _ := hx; have hy' : y = _ := hy; rw [hx', hy']; decide)

private lemma cohEx2_alg_isConfluent : IsConfluent cohEx2E1 cohEx2Alg :=
  cohEx2_alg_isTerminating.isConfluent_of_isLocallyConfluent fun u x y z hxy hxz ↦ by
    obtain ⟨rfl, h1⟩ := cohEx2_eqStep_iff.mp hxy
    obtain ⟨_, h2⟩ := cohEx2_eqStep_iff.mp hxz
    rcases h1 with ⟨hx₁, hy⟩ | ⟨hx₁, hy⟩ <;> rcases h2 with ⟨hx₂, hz⟩ | ⟨hx₂, hz⟩
    · have : y = z := by have : y = .b := hy; have : z = .b := hz; subst_vars; rfl
      rw [this]; exact ⟨z, .refl, .refl⟩
    · have hx₁' : x = .a := hx₁; have hx₂' : x = .c0 := hx₂; rw [hx₁'] at hx₂'; cases hx₂'
    · have hx₁' : x = .c0 := hx₁; have hx₂' : x = .a := hx₂; rw [hx₁'] at hx₂'; cases hx₂'
    · have : y = z := by have : y = .c := hy; have : z = .c := hz; subst_vars; rfl
      rw [this]; exact ⟨z, .refl, .refl⟩

private lemma cohEx2_rewStep_iff {x y : CohEx2Val} :
    rewStep cohEx2Gamma cohEx2Alg () x y ↔
      (x = .c0 ∧ y = .d) ∨ (x = .c ∧ y = .a) ∨ (x = .b ∧ y = .d) := by
  constructor
  · rintro ⟨_, γ, hγ, θ, c, _, _, hx, hy⟩
    rcases hγ with rfl | rfl | rfl
    · obtain ⟨_, hc⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleC0D.lhs)
      obtain ⟨_, hc2⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleC0D.rhs)
      rw [hc] at hx; rw [hc2] at hy
      exact Or.inl ⟨hx, hy⟩
    · obtain ⟨_, hc⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleCA.lhs)
      obtain ⟨_, hc2⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleCA.rhs)
      rw [hc] at hx; rw [hc2] at hy
      exact Or.inr (Or.inl ⟨hx, hy⟩)
    · obtain ⟨_, hc⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleBD.lhs)
      obtain ⟨_, hc2⟩ := nullary_sysAlgContext_eq cohEx2Op_nullary c
        ((cohEx2Alg.expandConstants θ).eval cohEx2RuleBD.rhs)
      rw [hc] at hx; rw [hc2] at hy
      exact Or.inr (Or.inr ⟨hx, hy⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, cohEx2RuleC0D, Or.inl rfl, fun _ e ↦ e.elim, .hole,
        (fun _ h ↦ by change _ ∈ POAAtom.eqSet _ at h; rw [POAAtom.mem_eqSet_iff] at h; cases h),
        (fun _ h ↦ by
          change _ ∈ POAAtom.transSet _ at h; rw [POAAtom.mem_transSet_iff] at h; cases h),
        rfl, rfl⟩
    · exact ⟨0, cohEx2RuleCA, Or.inr (Or.inl rfl), fun _ e ↦ e.elim, .hole,
        (fun _ h ↦ by change _ ∈ POAAtom.eqSet _ at h; rw [POAAtom.mem_eqSet_iff] at h; cases h),
        (fun _ h ↦ by
          change _ ∈ POAAtom.transSet _ at h; rw [POAAtom.mem_transSet_iff] at h; cases h),
        rfl, rfl⟩
    · exact ⟨0, cohEx2RuleBD, Or.inr (Or.inr rfl), fun _ e ↦ e.elim, .hole,
        (fun _ h ↦ by change _ ∈ POAAtom.eqSet _ at h; rw [POAAtom.mem_eqSet_iff] at h; cases h),
        (fun _ h ↦ by
          change _ ∈ POAAtom.transSet _ at h; rw [POAAtom.mem_transSet_iff] at h; cases h),
        rfl, rfl⟩

private lemma cohEx2_alg_nf (v : CohEx2Val) :
    (eqNFHom cohEx2_alg_isConfluent cohEx2_alg_isTerminating (.inr ()) v).1 =
      match v with | .a | .b => .b | .c0 | .c => .c | .d => .d := by
  refine congrArg Subtype.val (normalFormOf_unique cohEx2_alg_isConfluent cohEx2_alg_isTerminating
    ?_ fun y hy ↦ ?_)
  · cases v
    · exact .single (cohEx2_eqStep_iff.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · exact .refl
    · exact .single (cohEx2_eqStep_iff.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
    · exact .refl
    · exact .refl
  · obtain ⟨_, hxy⟩ := cohEx2_eqStep_iff.mp hy
    cases v <;> rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩ <;> cases hx

/-- `IsCoherent` does **not** imply `CohMultiStepGloss` (`RewAdj.tex:2053-2058`): for `E₀ = ∅`,
`E₁ = {a = b, c₀ = c}`, and `Γ = {c₀ → d, c → a, b → d}`, `Γ` is `⟦_⟧`-coherent (`c → a`,
`⟦a⟧ = b → d`), yet `c₀ →_{Γ} d` has no `u` with `c ⇒*_{Γ/∅} u` and `⟦u⟧ = d`. -/
theorem isCoherent_not_imp_cohGloss :
    ∃ (sig : POASignature.{0}) (Γ : Set (CondTrans sig)) (E₀ E₁ : Set (CondEq sig.toMS))
      (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀)),
      IsCoherent Γ (eqNFHom hConf hTerm) ∧ ¬ CohMultiStepGloss Γ hConf hTerm := by
  have hTerm := (msIso_isTerminating_iff cohEx2Iso).mpr cohEx2_alg_isTerminating
  have hConf := (msIso_isConfluent_iff cohEx2Iso).mpr cohEx2_alg_isConfluent
  refine ⟨cohEx2Sig, cohEx2Gamma, ∅, cohEx2E1, hConf, hTerm, ?_, ?_⟩
  · refine (msIso_isCoherent_eqNFHom_iff cohEx2Iso hConf hTerm
      cohEx2_alg_isConfluent cohEx2_alg_isTerminating).mpr ?_
    intro ⟨⟩ b₁ b₂ hstep
    rcases cohEx2_rewStep_iff.mp hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (Relation.ReflTransGen.single
          ⟨.a, by rw [cohEx2_alg_nf]; exact cohEx2_rewStep_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            rfl⟩).tail ?_
      exact ⟨.d, by rw [cohEx2_alg_nf]; exact cohEx2_rewStep_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        rfl⟩
    · exact Relation.ReflTransGen.single
        ⟨.a, by rw [cohEx2_alg_nf]; exact cohEx2_rewStep_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
    · exact Relation.ReflTransGen.single
        ⟨.d, by rw [cohEx2_alg_nf]; exact cohEx2_rewStep_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩
  · intro hGloss
    obtain ⟨u, hu, heq⟩ := hGloss () (cohEx2Iso.inv (.inr ()) .c0) (cohEx2Iso.inv (.inr ()) .d)
      ((msIso_rewStep_iff cohEx2Iso).mpr (by
        rw [cohEx2Iso.inv_hom_apply, cohEx2Iso.inv_hom_apply]
        exact cohEx2_rewStep_iff.mpr (Or.inl ⟨rfl, rfl⟩)))
    have hnf : ∀ x : (initialAlgebra (∅ : Set (CondEq cohEx2Sig.toMS))).carrier (.inr ()),
        cohEx2Iso.hom (.inr ()) (eqNFHom hConf hTerm (.inr ()) x).1 =
          (eqNFHom cohEx2_alg_isConfluent cohEx2_alg_isTerminating (.inr ())
            (cohEx2Iso.hom (.inr ()) x)).1 :=
      fun x ↦ (msIso_eqNFHom_apply_eq cohEx2Iso hConf hTerm
        cohEx2_alg_isConfluent cohEx2_alg_isTerminating (.inr ()) x).symm
    have hu' := (rewRel_of_iso cohEx2Iso).mp hu
    rw [hnf, cohEx2Iso.inv_hom_apply, cohEx2_alg_nf] at hu'
    have hreach : ∀ y, rewRel cohEx2Gamma cohEx2Alg () .c y → y = .c ∨ y = .a := by
      intro y hy
      induction hy with
      | refl => exact Or.inl rfl
      | tail _ hs ih =>
          rcases cohEx2_rewStep_iff.mp hs with ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩
          · rcases ih with h | h <;> rw [h1] at h <;> cases h
          · exact Or.inr rfl
          · rcases ih with h | h <;> rw [h1] at h <;> cases h
    have heq' := congrArg (fun n ↦ cohEx2Iso.hom (.inr ()) n.1) heq
    dsimp only at heq'
    rw [hnf, hnf, cohEx2Iso.inv_hom_apply, cohEx2_alg_nf, cohEx2_alg_nf] at heq'
    rcases hreach _ hu' with huc | hua
    · rw [huc] at heq'; cases heq'
    · rw [hua] at heq'; cases heq'

end Papers.arxiv_2204_12133



