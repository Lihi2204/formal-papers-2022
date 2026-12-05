module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.CompletenessCO

/-!
# Natural Deduction System for `COv` over Generalized Causal Teams (`SUBSGENCOV`)

Formalizes Section 5.2 of `arXiv:2201.08750v1`: `ProvableCOVG` (`COV_system_df`, inheriting
`xs.Nodup` and `2 ≤ xs.length` in `recur` from `co-system-df`), structural properties, soundness
(`soundGCT`, `soundCT`), `derivable_rules_covvee`, resolutions `FormulaCOV.resolutions`, normal form
(`normal_form_derivable`), finite reduction (`exists_finset_semEquivGCT`), and completeness
(`TEOCOMPLCOU`). -/

@[expose] public section

namespace Papers.arxiv_2201_08750

open Relation

universe u v

section DeductionCOV
variable {sig : CausalSignature.{u, v}}

/-! ### The `COv` Natural Deduction System over Generalized Causal Teams (`COV_system_df`) -/

/-- Natural deduction system `Γ ⊢ φ` for `COv` over generalized causal teams (`COV_system_df`),
extending `CO` with `orCom`, `orAss`, `orRpl`, `cfOrDst`, `cfOrDstInv`, and `⋎` rules while
restricting `orE`, `negI`, `negE`, `raa`, and `negCfE` to `CO` formulas `α`. -/
inductive ProvableCOVG : Set (FormulaCOV sig) → FormulaCOV sig → Prop where
  | ax {Γ} {φ : FormulaCOV sig} (h : φ ∈ Γ) : ProvableCOVG Γ φ
  | valDef (Γ : Set (FormulaCOV sig)) (w : sig.Dom) : ProvableCOVG Γ
      (FormulaCOV.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCOVG Γ (.eq w x) → ProvableCOVG Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCOVG Γ φ → ProvableCOVG Γ ψ → ProvableCOVG Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCOVG Γ (.and φ ψ) → ProvableCOVG Γ φ
  | andER {Γ φ ψ} : ProvableCOVG Γ (.and φ ψ) → ProvableCOVG Γ ψ
  | orIL {Γ φ ψ} : ProvableCOVG Γ φ → ProvableCOVG Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCOVG Γ ψ → ProvableCOVG Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCOVG Γ (.or φ ψ) →
      ProvableCOVG (insert φ Γ) α.toCOV → ProvableCOVG (insert ψ Γ) α.toCOV →
      ProvableCOVG Γ α.toCOV
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCOVG (insert α.toCOV Γ) (FormulaCO.bot sig).toCOV → ProvableCOVG Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ : FormulaCOV sig} :
      ProvableCOVG Γ α.toCOV → ProvableCOVG Γ (.neg α) → ProvableCOVG Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCOVG (insert (.neg α) Γ) (FormulaCO.bot sig).toCOV → ProvableCOVG Γ α.toCOV
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCOVG Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOV sig} (hcf : θ.IsCfFree) :
      ProvableCOVG Γ (FormulaCO.eqSeq sig ant).toCOV → ProvableCOVG Γ θ → ProvableCOVG Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ : FormulaCOV sig) (hinc : ¬ IsConsistentAnt ant) :
      ProvableCOVG Γ (.cf ant φ)
  | cfBotE {Γ ant} {φ : FormulaCOV sig} (hcons : IsConsistentAnt ant) :
      ProvableCOVG Γ (.cf ant (FormulaCO.bot sig).toCOV) → ProvableCOVG Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCOVG Γ (.cf ant₁ φ) →
      ProvableCOVG {(FormulaCO.eqSeq sig ant₁).toCOV} (FormulaCO.eqSeq sig ant₂).toCOV →
      ProvableCOVG {(FormulaCO.eqSeq sig ant₂).toCOV} (FormulaCO.eqSeq sig ant₁).toCOV →
      ProvableCOVG Γ (.cf ant₂ φ)
  | cfRplC {Γ ant φ ψ} :
      ProvableCOVG Γ (.cf ant φ) → ProvableCOVG {φ} ψ → ProvableCOVG Γ (.cf ant ψ)
  | cfAndI {Γ ant φ ψ} :
      ProvableCOVG Γ (.cf ant φ) → ProvableCOVG Γ (.cf ant ψ) → ProvableCOVG Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant} {α : FormulaCO sig} :
      ProvableCOVG Γ (.neg (.cf ant α)) → ProvableCOVG Γ (.cf ant (.neg α))
  | cfExtr {Γ ant₁ ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCOVG Γ (.cf ant₁ (.cf ant₂ φ)) → ProvableCOVG Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCOVG Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCOVG Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCOVG Γ (affects sig xs[i] xs[i + 1]).toCOV) →
      ProvableCOVG Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCOVG Γ (.or φ ψ) → ProvableCOVG Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCOVG Γ (.or (.or φ ψ) χ) → ProvableCOVG Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCOVG Γ (.or φ ψ) → ProvableCOVG (insert φ Γ) χ → ProvableCOVG Γ (.or χ ψ)
  | cfOrDst {Γ ant φ ψ} :
      ProvableCOVG Γ (.cf ant (.or φ ψ)) → ProvableCOVG Γ (.or (.cf ant φ) (.cf ant ψ))
  | cfOrDstInv {Γ ant φ ψ} :
      ProvableCOVG Γ (.or (.cf ant φ) (.cf ant ψ)) → ProvableCOVG Γ (.cf ant (.or φ ψ))
  | vveeIL {Γ φ ψ} : ProvableCOVG Γ φ → ProvableCOVG Γ (.vvee φ ψ)
  | vveeIR {Γ φ ψ} : ProvableCOVG Γ ψ → ProvableCOVG Γ (.vvee φ ψ)
  | vveeE {Γ φ ψ χ} : ProvableCOVG Γ (.vvee φ ψ) →
      ProvableCOVG (insert φ Γ) χ → ProvableCOVG (insert ψ Γ) χ → ProvableCOVG Γ χ
  | orVveeDst {Γ φ ψ χ} :
      ProvableCOVG Γ (.or φ (.vvee ψ χ)) → ProvableCOVG Γ (.vvee (.or φ ψ) (.or φ χ))
  | cfVveeDst {Γ ant ψ χ} :
      ProvableCOVG Γ (.cf ant (.vvee ψ χ)) → ProvableCOVG Γ (.vvee (.cf ant ψ) (.cf ant χ))

/-! ### Structural Properties and Embedding from `ProvableCO` -/

private theorem ProvableCOVG.covg_map {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (R : Set (FormulaCOV sig) → Set (FormulaCOV sig) → Prop)
    (hax : ∀ {A B ψ}, R A B → ψ ∈ A → ProvableCOVG B ψ)
    (hins : ∀ {A B χ}, R A B → R (insert χ A) (insert χ B))
    (hR : R Γ Δ) (h : ProvableCOVG Γ φ) : ProvableCOVG Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact hax hR hm | orRpl _ _ i1 i2 => exact orRpl (i1 hR) (i2 (hins hR))
  | orE _ _ _ i0 i1 i2 => exact orE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | negI _ ih => exact negI (ih (hins hR)) | raa _ ih => exact raa (ih (hins hR))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hR) h12 h21 | cfRplC _ hc ih => exact cfRplC (ih hR) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hR
  | vveeE _ _ _ i0 i1 i2 => exact vveeE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih; first
        | exact valUnq ‹_› (ih hR) | exact andEL (ih hR) | exact andER (ih hR) | exact orIL (ih hR)
        | exact orIR (ih hR) | exact cfBotE ‹_› (ih hR) | exact negCfE (ih hR) | exact orCom (ih hR)
        | exact cfExtr ‹_› (ih hR) | exact cfExp ‹_› (ih hR) | exact orAss (ih hR)
        | exact cfOrDst (ih hR) | exact cfOrDstInv (ih hR) | exact vveeIL (ih hR)
        | exact vveeIR (ih hR) | exact orVveeDst (ih hR) | exact cfVveeDst (ih hR) )
    | ( rename_i i1 i2; first
        | exact andI (i1 hR) (i2 hR) | exact negE (i1 hR) (i2 hR)
        | exact cfI ‹_› (i1 hR) (i2 hR) | exact cfAndI (i1 hR) (i2 hR) )

theorem ProvableCOVG.mono {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCOVG Γ φ) : ProvableCOVG Δ φ :=
  covg_map (· ⊆ ·) (fun h hm ↦ ax (h hm)) (fun h ↦ Set.insert_subset_insert h) hsub h

/-- Simultaneous premise substitution / generalized cut in `ProvableCOVG`. -/
theorem ProvableCOVG.subst {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCOVG Δ γ) : ProvableCOVG Δ φ :=
  covg_map (fun A B ↦ ∀ γ ∈ A, ProvableCOVG B γ) (fun h hm ↦ h _ hm)
    (fun h _ hm ↦ (Set.mem_insert_iff.mp hm).elim (· ▸ ax (Or.inl rfl))
      fun h' ↦ (h _ h').mono (Set.subset_insert _ _)) hsub h

theorem ProvableCOVG.cut {Γ : Set (FormulaCOV sig)} {φ ψ : FormulaCOV sig}
    (hφ : ProvableCOVG Γ φ) (hψ : ProvableCOVG (insert φ Γ) ψ) : ProvableCOVG Γ ψ :=
  hψ.subst fun _ hm ↦ (Set.mem_insert_iff.mp hm).elim (· ▸ hφ) ax

private lemma compact_pair {Γ : Set (FormulaCOV sig)} {P₁ P₂ Q : Set (FormulaCOV sig) → Prop}
    (m₁ : ∀ {A B}, A ⊆ B → P₁ A → P₁ B) (m₂ : ∀ {A B}, A ⊆ B → P₂ A → P₂ B)
    (i1 : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ P₁ s)
    (i2 : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ P₂ s)
    (f : ∀ {Δ}, P₁ Δ → P₂ Δ → Q Δ) : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ Q s := by
  classical
  obtain ⟨s₁, h1, p1⟩ := i1; obtain ⟨s₂, h2, p2⟩ := i2
  exact ⟨s₁ ∪ s₂, by simp [h1, h2], f (m₁ (Finset.coe_subset.mpr Finset.subset_union_left) p1)
    (m₂ (Finset.coe_subset.mpr Finset.subset_union_right) p2)⟩

private lemma compact_erase_cov {Γ : Set (FormulaCOV sig)} {α φ : FormulaCOV sig}
    (ih : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ insert α Γ ∧ ProvableCOVG ↑s φ) :
    ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ ProvableCOVG (insert α ↑s) φ := by
  classical
  obtain ⟨s, hs, hp⟩ := ih
  exact ⟨s.erase α, fun _ hx ↦ let hm := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
      (Set.mem_insert_iff.mp (hs hm.2)).resolve_left hm.1, hp.mono fun x hx ↦
    if h : x = α then h ▸ Or.inl rfl else Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)⟩

private lemma compact_elim2 {Γ : Set (FormulaCOV sig)} {φ ψ₁ ψ₂ χ α₁ α₂ : FormulaCOV sig}
    (i0 : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ ProvableCOVG ↑s φ)
    (i1 : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ insert α₁ Γ ∧ ProvableCOVG ↑s ψ₁)
    (i2 : ∃ s : Finset (FormulaCOV sig), ↑s ⊆ insert α₂ Γ ∧ ProvableCOVG ↑s ψ₂)
    (f : ∀ {Δ}, ProvableCOVG Δ φ → ProvableCOVG (insert α₁ Δ) ψ₁ →
      ProvableCOVG (insert α₂ Δ) ψ₂ → ProvableCOVG Δ χ) :
    ∃ s : Finset (FormulaCOV sig), ↑s ⊆ Γ ∧ ProvableCOVG ↑s χ :=
  compact_pair ProvableCOVG.mono
    (fun h p ↦ ⟨p.1.mono (Set.insert_subset_insert h), p.2.mono (Set.insert_subset_insert h)⟩)
    i0 (compact_pair (fun h p ↦ ProvableCOVG.mono (Set.insert_subset_insert h) p)
      (fun h p ↦ ProvableCOVG.mono (Set.insert_subset_insert h) p)
      (compact_erase_cov i1) (compact_erase_cov i2) And.intro) fun p ⟨q1, q2⟩ ↦ f p q1 q2

/-- Compactness of `ProvableCOVG`: every derivation uses only finitely many premises. -/
theorem ProvableCOVG.compact {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) :
    ∃ s : Finset (FormulaCOV sig), (s : Set _) ⊆ Γ ∧ ProvableCOVG (s : Set _) φ := by
  classical
  induction h with
  | @ax Γ φ hm => exact ⟨{φ}, by simpa using hm, ax (by simp)⟩
  | orE _ _ _ i0 i1 i2 => exact compact_elim2 i0 i1 i2 orE
  | vveeE _ _ _ i0 i1 i2 => exact compact_elim2 i0 i1 i2 vveeE
  | negI _ ih => exact (compact_erase_cov ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, negI hp⟩
  | raa _ ih => exact (compact_erase_cov ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, raa hp⟩
  | cfRplA _ h12 h21 ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplA hp h12 h21⟩
  | cfRplC _ hc ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplC hp hc⟩
  | recur xs hnd hlen _ ih =>
    choose f hf hp using fun i : Fin (xs.length - 1) ↦ ih i.1 (by omega)
    exact ⟨Finset.univ.biUnion f, fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx; hf i hi,
      recur xs hnd hlen fun i hi ↦ (hp ⟨i, by omega⟩).mono
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ _)))⟩
  | orRpl _ _ i1 i2 =>
    exact compact_pair mono (fun h p ↦ ProvableCOVG.mono (Set.insert_subset_insert h) p)
      i1 (compact_erase_cov i2) orRpl
  | _ =>
    first
    | exact ⟨∅, by simp, valDef _ _⟩ | exact ⟨∅, by simp, cfEff ‹_›⟩
    | exact ⟨∅, by simp, exFalsoCf _ ‹_›⟩
    | ( rename_i ih; refine ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, ?_⟩; first
        | exact valUnq ‹_› hp | exact andEL hp | exact andER hp | exact orIL hp | exact orIR hp
        | exact cfBotE ‹_› hp | exact negCfE hp | exact cfExtr ‹_› hp | exact cfExp ‹_› hp
        | exact orCom hp | exact orAss hp | exact cfOrDst hp | exact cfOrDstInv hp
        | exact vveeIL hp | exact vveeIR hp | exact orVveeDst hp | exact cfVveeDst hp )
    | ( rename_i i1 i2; first
        | exact compact_pair mono mono i1 i2 andI | exact compact_pair mono mono i1 i2 negE
        | exact compact_pair mono mono i1 i2 (cfI ‹_›) | exact compact_pair mono mono i1 i2 cfAndI )

theorem ProvableCOVG.botE {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ (FormulaCO.bot sig).toCOV) : ProvableCOVG Γ φ :=
  let h' := FormulaCO.bot_def sig ▸ h; negE (andEL h') (andER h')

theorem ProvableCOVG.top (Γ : Set (FormulaCOV sig)) : ProvableCOVG Γ (FormulaCO.top sig).toCOV :=
  (FormulaCO.top_def sig).symm ▸ negI (ax (Or.inl rfl))

theorem ProvableCOVG.bigAnd_iff {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)} :
    ProvableCOVG Γ (FormulaCOV.bigAnd sig l) ↔ ∀ φ ∈ l, ProvableCOVG Γ φ := match l with
  | [] => by simpa using top Γ | [φ] => by simp
  | _ :: ψ :: rest => by
    have ih := bigAnd_iff (Γ := Γ) (l := ψ :: rest)
    simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
    exact ⟨fun h ↦ ⟨andEL h, ih.mp (andER h)⟩, fun ⟨h1, h2⟩ ↦ andI h1 (ih.mpr h2)⟩

theorem ProvableCOVG.bigVveeI {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)}
    {φ : FormulaCOV sig} (hmem : φ ∈ l) (h : ProvableCOVG Γ φ) :
    ProvableCOVG Γ (FormulaCOV.bigVvee sig l) := match l with
  | [] => (List.not_mem_nil hmem).elim | [_] => (List.mem_singleton.mp hmem) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hmem).elim (· ▸ vveeIL h) fun hm ↦ vveeIR (bigVveeI hm h)

theorem ProvableCOVG.bigVveeE {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)}
    {χ : FormulaCOV sig} (h : ProvableCOVG Γ (FormulaCOV.bigVvee sig l))
    (hbr : ∀ φ ∈ l, ProvableCOVG (insert φ Γ) χ) : ProvableCOVG Γ χ := match l with
  | [] => botE h | [φ] => cut h (hbr φ List.mem_cons_self)
  | φ :: _ :: _ => vveeE h (hbr φ List.mem_cons_self) (bigVveeE (ax (Or.inl rfl)) fun ψ hψ ↦
      (hbr ψ (List.mem_cons_of_mem _ hψ)).mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- Every `ProvableCO` derivation embeds faithfully into `ProvableCOVG`. -/
theorem ProvableCOVG.of_provableCO {Δ : Set (FormulaCO sig)} {α : FormulaCO sig}
    (h : ProvableCO Δ α) : ProvableCOVG (FormulaCO.toCOV '' Δ) α.toCOV := by
  induction h with
  | ax hm => exact ax ⟨_, hm, rfl⟩
  | valDef _ w => rw [toCOV_bigOr, List.map_map]; exact valDef _ w
  | valUnq hne _ ih =>
    simpa only [FormulaCO.toCOV_eq, FormulaCO.neq_def, FormulaCO.toCOV_neg] using valUnq hne ih
  | orE _ _ _ i0 i1 i2 => rw [Set.image_insert_eq] at i1 i2; exact orE i0 i1 i2
  | negI _ ih => rw [Set.image_insert_eq] at ih; exact negI ih
  | raa _ ih => rw [Set.image_insert_eq] at ih; exact raa ih
  | cfI hcf _ _ i1 i2 => exact cfI ((FormulaCOV.isCfFree_toCOV _).mpr hcf) i1 i2
  | cfRplA _ _ _ ih i12 i21 => rw [Set.image_singleton] at i12 i21; exact cfRplA ih i12 i21
  | cfRplC _ _ ih ic => rw [Set.image_singleton] at ic; exact cfRplC ih ic
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen ih
  | _ =>
    first
    | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih; first
        | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih )
    | ( rename_i i1 i2; first | exact andI i1 i2 | exact negE i1 i2 | exact cfAndI i1 i2 )

theorem ProvableCOVG.of_provableCO_subset {Δ : Set (FormulaCO sig)} {Γ : Set (FormulaCOV sig)}
    {α : FormulaCO sig} (hsub : FormulaCO.toCOV '' Δ ⊆ Γ) (h : ProvableCO Δ α) :
    ProvableCOVG Γ α.toCOV := (of_provableCO h).mono hsub

/-! ### Soundness over Generalized and Standard Causal Teams -/

private lemma interveneGenCausalTeam_singleton_cov (ant : List (Σ w : sig.Dom, sig.Ran w))
    (st : RecCausalState sig) : interveneGenCausalTeam ant {st} = {interveneState ant st} := by
  ext x; simp [mem_interveneGenCausalTeam_iff, eq_comm]

private lemma interveneGenCausalTeam_comp_cov {ant₁ ant₂ ant : List (Σ w : sig.Dom, sig.Ran w)}
    (h : ∀ st, interveneState ant₂ (interveneState ant₁ st) = interveneState ant st)
    (T : GenCausalTeam sig) : interveneGenCausalTeam ant₂ (interveneGenCausalTeam ant₁ T) =
      interveneGenCausalTeam ant T := by
  ext st; simp only [mem_interveneGenCausalTeam_iff]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h0⟩ ↦ ⟨s, hs, (h s).symm.trans h0⟩,
    fun ⟨s, hs, h0⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, (h s).trans h0⟩⟩

private lemma mem_teamComp_eq_exists {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp)
    {st : RecCausalState sig} (hst : st ∈ T) : ∃ s₀ ∈ S, s₀.assign = st.assign :=
  GenCausalTeam.mem_teamComp_iff.mp (htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)

private lemma or_teamComp_mp {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp)
    {m₁ m₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ {U V : GenCausalTeam sig}, U.teamComp = V.teamComp → m₁ U → m₁ V)
    (ih2 : ∀ {U V : GenCausalTeam sig}, U.teamComp = V.teamComp → m₂ U → m₂ V)
    (hS : ∃ S₁ S₂ : GenCausalTeam sig, S₁ ∪ S₂ = S ∧ m₁ S₁ ∧ m₂ S₂) :
    ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ m₁ T₁ ∧ m₂ T₂ := by
  obtain ⟨S₁, S₂, hU, h1, h2⟩ := hS
  have hsub {W : GenCausalTeam sig} (hWS : W ⊆ S) :
      W.teamComp = GenCausalTeam.teamComp {st ∈ T | st.assign ∈ W.teamComp} := by
    ext s; simp only [GenCausalTeam.mem_teamComp_iff, Set.mem_sep_iff]
    exact ⟨fun ⟨st, hst, hs⟩ ↦ let ⟨st', hst', ha'⟩ := mem_teamComp_eq_exists htc.symm (hWS hst)
        ⟨st', ⟨hst', st, hst, hs ▸ ha'.symm⟩, ha'.trans hs⟩,
      fun ⟨_, ⟨_, s₀, hs₀, ha⟩, hs⟩ ↦ ⟨s₀, hs₀, ha.trans hs⟩⟩
  refine ⟨_, _, ?_, ih1 (hsub (hU ▸ Set.subset_union_left)) h1,
    ih2 (hsub (hU ▸ Set.subset_union_right)) h2⟩
  ext st; simp only [Set.mem_union, Set.mem_sep_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hst ↦ (GenCausalTeam.teamComp_union S₁ S₂ ▸ hU ▸
    htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩).imp (⟨hst, ·⟩) (⟨hst, ·⟩)⟩

private theorem modelsGCT_mp_teamComp_co {α : FormulaCO sig} (hcf : α.IsCfFree)
    {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp) (hS : α.ModelsGCT S) :
    α.ModelsGCT T := by
  induction α generalizing S T with
  | eq => exact fun _ h ↦ (mem_teamComp_eq_exists htc h).elim fun _ ⟨_, ha⟩ ↦ ha ▸ hS _ ‹_›
  | neg _ ih =>
    exact fun _ h hb ↦ (mem_teamComp_eq_exists htc h).elim fun s ⟨_, ha⟩ ↦
      hS s ‹_› (ih hcf (by simp [ha]) hb)
  | and _ _ i1 i2 => exact ⟨i1 hcf.1 htc hS.1, i2 hcf.2 htc hS.2⟩
  | or _ _ i1 i2 => exact or_teamComp_mp htc (i1 hcf.1) (i2 hcf.2) hS
  | cf => exact False.elim hcf

private theorem modelsGCT_mp_teamComp_cov {φ : FormulaCOV sig} (hcf : φ.IsCfFree)
    {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp) (hS : φ.ModelsGCT S) :
    φ.ModelsGCT T := by
  induction φ generalizing S T with
  | eq => exact fun _ h ↦ (mem_teamComp_eq_exists htc h).elim fun _ ⟨_, ha⟩ ↦ ha ▸ hS _ ‹_›
  | neg =>
    exact fun _ h hb ↦ (mem_teamComp_eq_exists htc h).elim fun s ⟨_, ha⟩ ↦
      hS s ‹_› (modelsGCT_mp_teamComp_co hcf (by simp [ha]) hb)
  | and _ _ i1 i2 => exact ⟨i1 hcf.1 htc hS.1, i2 hcf.2 htc hS.2⟩
  | or _ _ i1 i2 => exact or_teamComp_mp htc (i1 hcf.1) (i2 hcf.2) hS
  | vvee _ _ i1 i2 => exact hS.elim (Or.inl ∘ i1 hcf.1 htc) (Or.inr ∘ i2 hcf.2 htc)
  | cf => exact False.elim hcf

private theorem interveneState_equiv_of_semEntailsGCT_cov
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h12 : FormulaCOV.SemEntailsGCT {(FormulaCO.eqSeq sig ant₁).toCOV}
      (FormulaCO.eqSeq sig ant₂).toCOV)
    (h21 : FormulaCOV.SemEntailsGCT {(FormulaCO.eqSeq sig ant₂).toCOV}
      (FormulaCO.eqSeq sig ant₁).toCOV)
    (hc₂ : IsConsistentAnt ant₂) : IsConsistentAnt ant₁ ∧
      ∀ st : RecCausalState sig, (interveneState ant₁ st).Equiv (interveneState ant₂ st) := by
  classical
  have toCO {a b} (h : FormulaCOV.SemEntailsGCT {(FormulaCO.eqSeq sig a).toCOV}
      (FormulaCO.eqSeq sig b).toCOV) := (ProvableCO.completenessGCT {FormulaCO.eqSeq sig a}
    (FormulaCO.eqSeq sig b)).mp fun T hT ↦ (FormulaCO.modelsGCT_toCOV T _).mp
    (h T fun _ hm ↦ hm ▸ (FormulaCO.modelsGCT_toCOV T _).mpr (hT _ rfl))
  let st₀ : RecCausalState sig := ⟨fun _ ↦ Classical.arbitrary _, ⟨∅, fun _ ↦ ∅, fun _ h ↦ h,
    fun _ _ ↦ rfl, fun _ _ ↦ Classical.arbitrary _, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun _ hv ↦ (TransGen.head'_iff.mp hv).elim fun _ ⟨h, _⟩ ↦ h, fun _ h ↦ h.elim⟩
  refine ⟨by_contra fun hinc ↦ Set.singleton_ne_empty (interveneState ant₂ st₀)
    ((FormulaCO.modelsGCT_bot _).mp (interveneGenCausalTeam_singleton_cov ant₂ st₀ ▸
      ProvableCO.soundGCT (.cfRplA (.exFalsoCf (Γ := ∅) (.bot sig) hinc) (toCO h12) (toCO h21))
        {st₀} (fun _ hm ↦ False.elim hm) hc₂)), fun st ↦ ?_⟩
  have h2 := ProvableCO.soundGCT (.cfRplA (.ax (Set.mem_singleton (FormulaCO.cf ant₁ (.and
    (FormulaCO.eqAssign (interveneState ant₁ st).assign) (phiEqns (interveneState ant₁ st).eqns)))))
    (toCO h12) (toCO h21)) {st} (fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ fun _ ↦ by
      rw [interveneGenCausalTeam_singleton_cov]
      exact ⟨(FormulaCO.modelsGCT_eqAssign _ _).mpr fun _ h ↦ congrArg RecCausalState.assign h,
        (modelsGCT_phiEqns _ _).mpr fun _ h ↦ h ▸ .refl _⟩) hc₂
  rw [interveneGenCausalTeam_singleton_cov] at h2
  exact ⟨((FormulaCO.modelsGCT_eqAssign _ _).mp h2.1 _ rfl).symm,
    ((modelsGCT_phiEqns _ _).mp h2.2 _ rfl).symm⟩

private lemma modelsGCT_insert_mono {Γ : Set (FormulaCOV sig)} {S T : GenCausalTeam sig}
    {χ : FormulaCOV sig} (hS : S ⊆ T) (hχ : χ.ModelsGCT S) (hΓ : ∀ γ ∈ Γ, γ.ModelsGCT T) :
    ∀ γ ∈ insert χ Γ, FormulaCOV.ModelsGCT S γ := fun _ h ↦
  (Set.mem_insert_iff.mp h).elim (· ▸ hχ) fun hm ↦ FormulaCOV.modelsGCT_mono hS (hΓ _ hm)

private lemma bot_contra_cov {Γ : Set (FormulaCOV sig)} {T : GenCausalTeam sig}
    {st : RecCausalState sig} (hst : st ∈ T) (hΓ : ∀ γ ∈ Γ, γ.ModelsGCT T) {ψ : FormulaCOV sig}
    (hψ : ψ.ModelsGCT {st}) (ih : FormulaCOV.SemEntailsGCT (insert ψ Γ) (FormulaCO.bot sig).toCOV) :
    False := Set.singleton_ne_empty st ((FormulaCO.modelsGCT_bot _).mp
  ((FormulaCO.modelsGCT_toCOV {st} _).mp (ih {st} (modelsGCT_insert_mono
    (Set.singleton_subset_iff.mpr hst) hψ hΓ))))

/-- Soundness of `ProvableCOVG` over generalized causal teams (`Γ ⊢ φ → Γ ⊨^g φ`). -/
theorem ProvableCOVG.soundGCT {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) : FormulaCOV.SemEntailsGCT Γ φ := by
  induction h with
  | ax hm => exact fun _ g ↦ g _ hm | andI _ _ i1 i2 => exact fun _ g ↦ ⟨i1 _ g, i2 _ g⟩
  | valDef _ w =>
    exact fun T _ ↦ by simpa only [← FormulaCO.modelsGCT_toCOV, toCOV_bigOr, List.map_map,
      Function.comp_def, FormulaCO.toCOV_eq] using ProvableCO.soundGCT (.valDef ∅ w) T (by simp)
  | valUnq hne _ ih => exact fun T hΓ st hst h ↦ hne ((ih T hΓ st hst).symm.trans (h st rfl))
  | andEL _ ih => exact fun T hΓ ↦ (ih T hΓ).1 | andER _ ih => exact fun T hΓ ↦ (ih T hΓ).2
  | orIL _ ih => exact fun T hΓ ↦ ⟨T, ∅, Set.union_empty T, ih T hΓ, FormulaCOV.modelsGCT_empty _⟩
  | orIR _ ih => exact fun T hΓ ↦ ⟨∅, T, Set.empty_union T, FormulaCOV.modelsGCT_empty _, ih T hΓ⟩
  | orE _ _ _ i0 i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hU, h1, h2⟩ := i0 T hΓ
    exact (FormulaCO.modelsGCT_toCOV T _).mpr (hU ▸ FormulaCO.modelsGCT_union
      ((FormulaCO.modelsGCT_toCOV T₁ _).mp (i1 T₁ (modelsGCT_insert_mono (hU ▸
        Set.subset_union_left) h1 hΓ))) ((FormulaCO.modelsGCT_toCOV T₂ _).mp (i2 T₂
        (modelsGCT_insert_mono (hU ▸ Set.subset_union_right) h2 hΓ))))
  | negI _ ih =>
    exact fun T hΓ st hst hα ↦ bot_contra_cov hst hΓ ((FormulaCO.modelsGCT_toCOV _ _).mpr hα) ih
  | negE _ _ i1 i2 =>
    exact fun T hΓ ↦ (Set.eq_empty_iff_forall_notMem.mpr fun st hst ↦ i2 T hΓ st hst
      ((FormulaCO.modelsGCT_toCOV {st} _).mp (FormulaCOV.modelsGCT_mono
        (Set.singleton_subset_iff.mpr hst) (i1 T hΓ)))) ▸ FormulaCOV.modelsGCT_empty _
  | raa _ ih =>
    exact fun T hΓ ↦ (FormulaCO.modelsGCT_toCOV T _).mpr
      ((FormulaCO.modelsGCT_iff_singleton _ T).mpr fun st hst ↦ Classical.byContradiction fun hn ↦
        bot_contra_cov hst hΓ (FormulaCO.toCOV_neg _ ▸ (FormulaCO.modelsGCT_toCOV _ _).mpr
          ((FormulaCO.modelsGCT_neg_singleton _ _).mpr hn)) ih)
  | cfEff hmem =>
    intro T _ hcons _ hst; obtain ⟨st₀, _, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    simp [interveneAssign_eq st₀.eqns st₀.isRec, (antToMap_eq_some_iff hcons _ _).mpr hmem]
  | @cfI _ ant θ hcf _ _ i1 i2 =>
    intro T hΓ hcons; refine modelsGCT_mp_teamComp_cov hcf ?_ (i2 T hΓ)
    have hid st (h : st ∈ T) := interveneAssign_eq_self_of_compatible st.isRec hcons st.compat
      ((FormulaCO.modelsGCT_eqSeq T ant).mp ((FormulaCO.modelsGCT_toCOV T _).mp (i1 T hΓ)) st h)
    ext s; simp only [GenCausalTeam.mem_teamComp_iff, mem_interveneGenCausalTeam_iff]
    exact ⟨fun ⟨st, h, hs⟩ ↦ ⟨_, ⟨st, h, rfl⟩, (hid st h).trans hs⟩,
      fun ⟨_, ⟨st, h, rfl⟩, ha⟩ ↦ ⟨st, h, (hid st h).symm.trans ha⟩⟩
  | exFalsoCf _ hinc => exact fun _ _ hcons ↦ (hinc hcons).elim
  | @cfBotE _ ant _ hcons _ ih =>
    exact fun T hΓ ↦ (Set.eq_empty_iff_forall_notMem.mpr fun st h ↦ Set.notMem_empty _
      ((FormulaCO.modelsGCT_bot _).mp ((FormulaCO.modelsGCT_toCOV _ _).mp (ih T hΓ hcons)) ▸
        mem_interveneGenCausalTeam_iff.mpr ⟨st, h, rfl⟩)) ▸ FormulaCOV.modelsGCT_empty _
  | @cfRplA _ ant₁ ant₂ φ _ _ _ ih ih12 ih21 =>
    intro T hΓ hc₂; obtain ⟨hc₁, heqv⟩ := interveneState_equiv_of_semEntailsGCT_cov ih12 ih21 hc₂
    exact (FormulaCOV.modelsGCT_equiv ((GenCausalTeam.equiv_iff_forall_exists _ _).mpr
      ⟨by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩,
       by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩⟩)).mp (ih T hΓ hc₁)
  | cfRplC _ _ ih ihc => exact fun T hΓ hc ↦ ihc _ (by rintro _ rfl; exact ih T hΓ hc)
  | cfAndI _ _ i1 i2 => exact fun T hΓ hcons ↦ ⟨i1 T hΓ hcons, i2 T hΓ hcons⟩
  | negCfE _ ih =>
    intro T hΓ _ st hst hm; obtain ⟨st₀, hst₀, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    exact ih T hΓ st₀ hst₀ fun _ ↦ interveneGenCausalTeam_singleton_cov _ _ ▸ hm
  | cfExtr hcons _ ih =>
    intro T hΓ hc; have h₂ : IsConsistentAnt _ := fun p hp q hq ↦
      hc p (List.mem_append_right _ hp) q (List.mem_append_right _ hq)
    rw [← interveneGenCausalTeam_comp_cov (interveneState_interveneState_of_consistent hcons h₂)]
    exact ih T hΓ hcons h₂
  | cfExp hdisj _ ih =>
    intro T hΓ hc₁ hc₂
    rw [interveneGenCausalTeam_comp_cov (interveneState_interveneState_of_disjoint hdisj hc₁ hc₂)]
    refine ih T hΓ ?_; rintro ⟨pw, px⟩ hp ⟨qw, qx⟩ hq hpq; dsimp at hpq; subst hpq
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    exacts [hc₁ _ hp _ hq rfl, (hdisj.notMem_of_mem_left ⟨px, hp⟩ ⟨qx, hq⟩).elim,
      (hdisj.notMem_of_mem_left ⟨qx, hq⟩ ⟨px, hp⟩).elim, hc₂ _ hp _ hq rfl]
  | recur xs hnd hlen _ ih =>
    intro T hΓ st hst haff
    have hr k (hk : k < xs.length) (hp : 0 < k) :
        TransGen st.eqns.causalDigraph.Adj (xs[0]'(by omega)) (xs[k]'hk) := by
      induction k with | zero => omega | succ k ihk =>
        have ha := transGen_adj_of_modelsGCT_affects (mt hnd.getElem_inj_iff.mp (by omega))
          ((FormulaCO.modelsGCT_toCOV _ _).mp
            (FormulaCOV.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) (ih k hk T hΓ)))
        exact if h0 : k = 0 then h0 ▸ ha else (ihk (by omega) (Nat.pos_of_ne_zero h0)).trans ha
    exact st.isRec _ ((hr (xs.length - 1) (by omega) (by omega)).trans
      (transGen_adj_of_modelsGCT_affects (mt hnd.getElem_inj_iff.mp (by omega)) haff))
  | orCom _ ih =>
    exact fun T hΓ ↦ let ⟨T₁, T₂, hU, h1, h2⟩ := ih T hΓ
      ⟨T₂, T₁, Set.union_comm T₁ T₂ ▸ hU, h2, h1⟩
  | orAss _ ih =>
    exact fun T hΓ ↦ let ⟨_, T₃, hU, ⟨T₁, T₂, h12, h1, h2⟩, h3⟩ := ih T hΓ
      ⟨T₁, T₂ ∪ T₃, by rw [← Set.union_assoc, h12, hU], h1, T₂, T₃, rfl, h2, h3⟩
  | orRpl _ _ i1 i2 =>
    exact fun T hΓ ↦ let ⟨T₁, T₂, hU, h1, h2⟩ := i1 T hΓ
      ⟨T₁, T₂, hU, i2 T₁ (modelsGCT_insert_mono (hU ▸ Set.subset_union_left) h1 hΓ), h2⟩
  | @cfOrDst _ ant _ _ _ ih =>
    intro T hΓ; by_cases hc : IsConsistentAnt ant
    · obtain ⟨S₁, S₂, hU, h1, h2⟩ := ih T hΓ hc
      have hm {S} : interveneGenCausalTeam ant {st ∈ T | interveneState ant st ∈ S} ⊆ S :=
        fun _ h ↦ (mem_interveneGenCausalTeam_iff.mp h).elim fun _ h₀ ↦ h₀.2 ▸ h₀.1.2
      refine ⟨_, _, ?_, fun _ ↦ FormulaCOV.modelsGCT_mono hm h1,
        fun _ ↦ FormulaCOV.modelsGCT_mono hm h2⟩
      ext st; simp only [Set.mem_union, Set.mem_sep_iff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hst ↦ (hU ▸ mem_interveneGenCausalTeam_iff.mpr
        ⟨st, hst, rfl⟩).elim (fun h ↦ Or.inl ⟨hst, h⟩) (fun h ↦ Or.inr ⟨hst, h⟩)⟩
    · exact ⟨T, ∅, Set.union_empty T, fun h ↦ (hc h).elim, FormulaCOV.modelsGCT_empty _⟩
  | cfOrDstInv _ ih =>
    exact fun T hΓ hc ↦ let ⟨T₁, T₂, hU, h1, h2⟩ := ih T hΓ
      ⟨_, _, by rw [← interveneGenCausalTeam_union, hU], h1 hc, h2 hc⟩
  | vveeIL _ ih => exact fun _ g ↦ .inl (ih _ g) | vveeIR _ ih => exact fun _ g ↦ .inr (ih _ g)
  | vveeE _ _ _ i0 i1 i2 =>
    exact fun T hΓ ↦ (i0 T hΓ).elim (fun h1 ↦ i1 T (modelsGCT_insert_mono .rfl h1 hΓ))
      (fun h2 ↦ i2 T (modelsGCT_insert_mono .rfl h2 hΓ))
  | orVveeDst _ ih =>
    exact fun T hΓ ↦ let ⟨T₁, T₂, hU, h1, h2⟩ := ih T hΓ
      h2.elim (fun hψ ↦ Or.inl ⟨T₁, T₂, hU, h1, hψ⟩) (fun hχ ↦ Or.inr ⟨T₁, T₂, hU, h1, hχ⟩)
  | @cfVveeDst _ ant _ _ _ ih =>
    intro T hΓ; by_cases hc : IsConsistentAnt ant
    · exact (ih T hΓ hc).elim (fun hψ ↦ Or.inl fun _ ↦ hψ) (fun hχ ↦ Or.inr fun _ ↦ hχ)
    · exact Or.inl fun h ↦ (hc h).elim

/-- Soundness of `ProvableCOVG` over causal teams (`Γ ⊢ φ → Γ ⊨^c φ`). -/
theorem ProvableCOVG.soundCT {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) : FormulaCOV.SemEntailsCT Γ φ := fun T hΓ ↦
  (FormulaCOV.modelsCT_iff_modelsGCT_toGen T φ).mpr
    (h.soundGCT T.toGen fun γ hγ ↦ (FormulaCOV.modelsCT_iff_modelsGCT_toGen T γ).mp (hΓ γ hγ))

/-! ### Derivable Rules (`derivable_rules_covvee` (i)–(v)) -/

/-- Derivable rule (i): commutativity `φ ⋎ ψ ⊢ ψ ⋎ φ`. -/
theorem ProvableCOVG.vveeCom {Γ} {φ ψ : FormulaCOV sig} (h : ProvableCOVG Γ (.vvee φ ψ)) :
    ProvableCOVG Γ (.vvee ψ φ) := vveeE h (vveeIR (ax (.inl rfl))) (vveeIL (ax (.inl rfl)))
/-- Derivable rule (i): associativity `(φ ⋎ ψ) ⋎ χ ⊢ φ ⋎ (ψ ⋎ χ)`. -/
theorem ProvableCOVG.vveeAss {Γ} {φ ψ χ : FormulaCOV sig}
    (h : ProvableCOVG Γ (.vvee (.vvee φ ψ) χ)) : ProvableCOVG Γ (.vvee φ (.vvee ψ χ)) :=
  vveeE h (vveeE (ax (.inl rfl)) (vveeIL (ax (.inl rfl))) (vveeIR (vveeIL (ax (.inl rfl)))))
    (vveeIR (vveeIR (ax (.inl rfl))))
/-- Derivable rule (ii): `φ ∧ (ψ ⋎ χ) ⊣⊢ (φ ∧ ψ) ⋎ (φ ∧ χ)`. -/
theorem ProvableCOVG.andVveeDst_iff {Γ} {φ ψ χ : FormulaCOV sig} :
    ProvableCOVG Γ (.and φ (.vvee ψ χ)) ↔ ProvableCOVG Γ (.vvee (.and φ ψ) (.and φ χ)) :=
  ⟨fun h ↦ vveeE (andER h) (vveeIL (andI ((andEL h).mono (Set.subset_insert _ _)) (ax (.inl rfl))))
    (vveeIR (andI ((andEL h).mono (Set.subset_insert _ _)) (ax (.inl rfl)))), fun h ↦
    vveeE h (andI (andEL (ax (.inl rfl))) (vveeIL (andER (ax (.inl rfl)))))
      (andI (andEL (ax (.inl rfl))) (vveeIR (andER (ax (.inl rfl)))))⟩
theorem ProvableCOVG.andVveeDstLeft {Γ} {φ ψ χ : FormulaCOV sig}
    (h : ProvableCOVG Γ (.and (.vvee φ ψ) χ)) : ProvableCOVG Γ (.vvee (.and φ χ) (.and ψ χ)) :=
  vveeE (andEL h) (vveeIL (andI (ax (.inl rfl)) ((andER h).mono (Set.subset_insert _ _))))
    (vveeIR (andI (ax (.inl rfl)) ((andER h).mono (Set.subset_insert _ _))))
/-- Derivable rule (iii): `φ ∧ (ψ ∨ χ) ⊢ (φ ∧ ψ) ∨ (φ ∧ χ)`. -/
theorem ProvableCOVG.andOrDst {Γ} {φ ψ χ : FormulaCOV sig}
    (h : ProvableCOVG Γ (.and φ (.or ψ χ))) : ProvableCOVG Γ (.or (.and φ ψ) (.and φ χ)) :=
  let hL {ξ} := (andEL h).mono (Set.subset_insert ξ Γ)
  orCom (orRpl (orCom (orRpl (andER h) (andI hL (ax (.inl rfl))))) (andI hL (ax (.inl rfl))))
theorem ProvableCOVG.andOrDstLeft {Γ} {φ ψ χ : FormulaCOV sig}
    (h : ProvableCOVG Γ (.and (.or φ ψ) χ)) : ProvableCOVG Γ (.or (.and φ χ) (.and ψ χ)) :=
  let hR {ξ} := (andER h).mono (Set.subset_insert ξ Γ)
  orCom (orRpl (orCom (orRpl (andEL h) (andI (ax (.inl rfl)) hR))) (andI (ax (.inl rfl)) hR))
/-- Right-hand tensor-disjunction replacement: `φ ∨ ψ, [ψ] ⊢ χ` yields `φ ∨ χ`. -/
theorem ProvableCOVG.orRplR {Γ} {φ ψ χ : FormulaCOV sig} (h : ProvableCOVG Γ (.or φ ψ))
    (hχ : ProvableCOVG (insert ψ Γ) χ) : ProvableCOVG Γ (.or φ χ) := orCom (orRpl (orCom h) hχ)
/-- Derivable rule (iv): `φ ∨ (ψ ⋎ χ) ⊣⊢ (φ ∨ ψ) ⋎ (φ ∨ χ)`. -/
theorem ProvableCOVG.orVveeDst_iff {Γ} {φ ψ χ : FormulaCOV sig} :
    ProvableCOVG Γ (.or φ (.vvee ψ χ)) ↔ ProvableCOVG Γ (.vvee (.or φ ψ) (.or φ χ)) :=
  ⟨orVveeDst, fun h ↦ vveeE h (orRplR (ax (.inl rfl)) (vveeIL (ax (.inl rfl))))
    (orRplR (ax (.inl rfl)) (vveeIR (ax (.inl rfl))))⟩
theorem ProvableCOVG.orVveeDstLeft {Γ} {φ ψ χ : FormulaCOV sig}
    (h : ProvableCOVG Γ (.or (.vvee φ ψ) χ)) : ProvableCOVG Γ (.vvee (.or φ χ) (.or ψ χ)) :=
  vveeE (orVveeDst (orCom h)) (vveeIL (orCom (ax (.inl rfl)))) (vveeIR (orCom (ax (.inl rfl))))
/-- Derivable rule (v): `ant □→ (ψ ⋎ χ) ⊣⊢ (ant □→ ψ) ⋎ (ant □→ χ)`. -/
theorem ProvableCOVG.cfVveeDst_iff {Γ ant} {ψ χ : FormulaCOV sig} :
    ProvableCOVG Γ (.cf ant (.vvee ψ χ)) ↔ ProvableCOVG Γ (.vvee (.cf ant ψ) (.cf ant χ)) :=
  ⟨cfVveeDst, fun h ↦ vveeE h (cfRplC (ax (.inl rfl)) (vveeIL (ax rfl)))
    (cfRplC (ax (.inl rfl)) (vveeIR (ax rfl)))⟩
private theorem ProvableCOVG.bigVvee_dst {f : FormulaCOV sig → FormulaCOV sig}
    (hf : ∀ {Δ ψ χ}, ProvableCOVG Δ (f (.vvee ψ χ)) → ProvableCOVG Δ (.vvee (f ψ) (f χ)))
    {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)} (hl : l ≠ [])
    (h : ProvableCOVG Γ (f (FormulaCOV.bigVvee sig l))) :
    ProvableCOVG Γ (FormulaCOV.bigVvee sig (l.map f)) := match l with
  | [] => (hl rfl).elim | [_] => h
  | _ :: ψ :: rest => vveeE (hf h) (vveeIL (ax (.inl rfl)))
      (vveeIR (bigVvee_dst hf (List.cons_ne_nil ψ rest) (ax (.inl rfl))))
theorem ProvableCOVG.cfBigVveeDst {Γ ant} {l : List (FormulaCOV sig)} (hl : l ≠ [])
    (h : ProvableCOVG Γ (.cf ant (FormulaCOV.bigVvee sig l))) :
    ProvableCOVG Γ (FormulaCOV.bigVvee sig (l.map (.cf ant))) := bigVvee_dst cfVveeDst hl h
theorem ProvableCOVG.orBigVveeDst {Γ} {φ : FormulaCOV sig} {l : List (FormulaCOV sig)}
    (hl : l ≠ []) (h : ProvableCOVG Γ (.or φ (FormulaCOV.bigVvee sig l))) :
    ProvableCOVG Γ (FormulaCOV.bigVvee sig (l.map (.or φ))) := bigVvee_dst orVveeDst hl h
theorem ProvableCOVG.bigVveeOrDst {Γ} {l : List (FormulaCOV sig)} {ψ : FormulaCOV sig}
    (hl : l ≠ []) (h : ProvableCOVG Γ (.or (FormulaCOV.bigVvee sig l) ψ)) :
    ProvableCOVG Γ (FormulaCOV.bigVvee sig (l.map (.or · ψ))) := bigVvee_dst orVveeDstLeft hl h

/-! ### Resolutions `R(φ)` and Normal Form (`normal_form_derivable`) -/

namespace FormulaCOV
/-- The finite list `R(φ)` of `CO` resolutions of a `COv` formula `φ`. -/
def resolutions : FormulaCOV sig → List (FormulaCO sig)
  | .eq w x => [.eq w x] | .neg α => [.neg α]
  | .and ψ χ => ψ.resolutions.flatMap fun α ↦ χ.resolutions.map (.and α)
  | .or ψ χ => ψ.resolutions.flatMap fun α ↦ χ.resolutions.map (.or α)
  | .vvee ψ χ => ψ.resolutions ++ χ.resolutions
  | .cf ant ψ => ψ.resolutions.map (.cf ant)

@[simp] lemma resolutions_eq (w) (x : sig.Ran w) : (eq w x).resolutions = [.eq w x] := rfl
@[simp] lemma resolutions_neg (α : FormulaCO sig) : (neg α).resolutions = [.neg α] := rfl
@[simp] lemma resolutions_and (ψ χ : FormulaCOV sig) :
    (and ψ χ).resolutions = ψ.resolutions.flatMap fun α ↦ χ.resolutions.map (.and α) := rfl
@[simp] lemma resolutions_or (ψ χ : FormulaCOV sig) :
    (or ψ χ).resolutions = ψ.resolutions.flatMap fun α ↦ χ.resolutions.map (.or α) := rfl
@[simp] lemma resolutions_vvee (ψ χ : FormulaCOV sig) :
    (vvee ψ χ).resolutions = ψ.resolutions ++ χ.resolutions := rfl
@[simp] lemma resolutions_cf (ant) (ψ : FormulaCOV sig) :
    (cf ant ψ).resolutions = ψ.resolutions.map (.cf ant) := rfl

/-- Every `COv` formula has a nonempty list of `CO` resolutions. -/
theorem resolutions_ne_nil (φ : FormulaCOV sig) : φ.resolutions ≠ [] := by
  induction φ with
  | eq | neg => simp
  | and _ _ h1 h2 | or _ _ h1 h2 =>
    simpa [List.flatMap_eq_nil_iff, h2] using List.exists_mem_of_ne_nil _ h1
  | vvee _ _ h1 _ => simp [h1] | cf _ _ ih => simp [ih]
end FormulaCOV

private lemma mono_ins {Γ : Set (FormulaCOV sig)} {φ ψ : FormulaCOV sig} (h : ProvableCOVG {φ} ψ) :
    ProvableCOVG (insert φ Γ) ψ := h.mono (Set.singleton_subset_iff.mpr (.inl rfl))

private lemma cut_res {Γ : Set (FormulaCOV sig)} {ψ : FormulaCOV sig} {α : FormulaCO sig}
    (hα : α ∈ ψ.resolutions) (ih : ProvableCOVG {FormulaCOV.bigVvee sig (ψ.resolutions.map
      FormulaCO.toCOV)} ψ) (h : ProvableCOVG Γ α.toCOV) : ProvableCOVG Γ ψ :=
  (ProvableCOVG.bigVveeI (List.mem_map_of_mem hα) h).cut (mono_ins ih)

/-- Normal form theorem (`normal_form_derivable`), forward direction: `φ ⊢ bigVvee R(φ)`. -/
theorem ProvableCOVG.normal_form_derivable_mp (φ : FormulaCOV sig) :
    ProvableCOVG {φ} (FormulaCOV.bigVvee sig (φ.resolutions.map FormulaCO.toCOV)) := by
  induction φ with
  | eq | neg => exact ax rfl
  | and ψ χ ihψ ihχ =>
    refine bigVveeE (cut (andEL (ax rfl)) (mono_ins ihψ)) fun _ ha ↦ ?_
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp ha
    refine bigVveeE (cut (andER (ax (.inr rfl))) (mono_ins ihχ)) fun _ hb ↦ ?_
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hb
    exact bigVveeI (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map_of_mem hβ⟩))
      (andI (ax (.inr (.inl rfl))) (ax (.inl rfl)))
  | or ψ χ ihψ ihχ =>
    refine bigVveeE (bigVveeOrDst (by simp [ψ.resolutions_ne_nil])
      (orRplR (orRpl (ax rfl) (mono_ins ihψ)) (mono_ins ihχ))) fun _ ha ↦ ?_
    obtain ⟨_, ha₀, rfl⟩ := List.mem_map.mp ha; obtain ⟨α, hα, rfl⟩ := List.mem_map.mp ha₀
    refine bigVveeE (orBigVveeDst (by simp [χ.resolutions_ne_nil]) (ax (.inl rfl))) fun _ hb ↦ ?_
    obtain ⟨_, hb₀, rfl⟩ := List.mem_map.mp hb; obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hb₀
    exact bigVveeI (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map_of_mem hβ⟩))
      (ax (.inl rfl))
  | vvee ψ χ ihψ ihχ =>
    rw [FormulaCOV.resolutions_vvee, List.map_append]; exact vveeE (ax rfl)
      (bigVveeE (mono_ins ihψ) fun _ h ↦ bigVveeI (List.mem_append_left _ h) (ax (.inl rfl)))
      (bigVveeE (mono_ins ihχ) fun _ h ↦ bigVveeI (List.mem_append_right _ h) (ax (.inl rfl)))
  | cf ant ψ ihψ =>
    simpa only [FormulaCOV.resolutions_cf, List.map_map, Function.comp_def, FormulaCO.toCOV_cf]
      using cfBigVveeDst (by simp [ψ.resolutions_ne_nil]) (cfRplC (ax rfl) ihψ)

/-- Normal form theorem (`normal_form_derivable`), backward direction: `bigVvee R(φ) ⊢ φ`. -/
theorem ProvableCOVG.normal_form_derivable_mpr (φ : FormulaCOV sig) :
    ProvableCOVG {FormulaCOV.bigVvee sig (φ.resolutions.map FormulaCO.toCOV)} φ := by
  induction φ with
  | eq | neg => exact ax rfl
  | and ψ χ ihψ ihχ =>
    refine bigVveeE (ax rfl) fun _ hγ ↦ ?_
    obtain ⟨_, hδ, rfl⟩ := List.mem_map.mp hγ; obtain ⟨α, hα, β, hβ, rfl⟩ := by simpa using hδ
    exact andI (cut_res hα ihψ (andEL (ax (.inl rfl)))) (cut_res hβ ihχ (andER (ax (.inl rfl))))
  | or ψ χ ihψ ihχ =>
    refine bigVveeE (ax rfl) fun _ hγ ↦ ?_
    obtain ⟨_, hδ, rfl⟩ := List.mem_map.mp hγ; obtain ⟨α, hα, β, hβ, rfl⟩ := by simpa using hδ
    exact orRplR (orRpl (ax (.inl rfl)) (cut_res hα ihψ (ax (.inl rfl))))
      (cut_res hβ ihχ (ax (.inl rfl)))
  | vvee ψ χ ihψ ihχ =>
    refine bigVveeE (ax rfl) fun _ hγ ↦ ?_
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
    exact (List.mem_append.mp hα).elim (fun h ↦ vveeIL (cut_res h ihψ (ax (.inl rfl))))
      fun h ↦ vveeIR (cut_res h ihχ (ax (.inl rfl)))
  | cf ant ψ ihψ =>
    refine bigVveeE (ax rfl) fun _ hγ ↦ ?_
    obtain ⟨_, hδ, rfl⟩ := List.mem_map.mp hγ; obtain ⟨α, hα, rfl⟩ := by simpa using hδ
    exact cfRplC (ax (.inl rfl)) (cut_res hα ihψ (ax rfl))

/-- Combined normal form equivalence (`normal_form_derivable`): `φ ⊣⊢ bigVvee R(φ)`. -/
theorem ProvableCOVG.normal_form_derivable (φ : FormulaCOV sig) :
    ProvableCOVG {φ} (FormulaCOV.bigVvee sig (φ.resolutions.map FormulaCO.toCOV)) ∧
      ProvableCOVG {FormulaCOV.bigVvee sig (φ.resolutions.map FormulaCO.toCOV)} φ :=
  ⟨normal_form_derivable_mp φ, normal_form_derivable_mpr φ⟩

/-! ### Finite-Signature Reduction and Completeness (`TEOCOMPLCOU`) -/

/-- Finite-signature reduction: every `Γ` has a finite `s ⊆ Γ` satisfied by the same GCTs. -/
theorem exists_finset_semEquivGCT (Γ : Set (FormulaCOV sig)) :
    ∃ s : Finset (FormulaCOV sig), (s : Set _) ⊆ Γ ∧
      ∀ T : GenCausalTeam sig, (∀ γ ∈ Γ, γ.ModelsGCT T) ↔ ∀ γ ∈ s, γ.ModelsGCT T := by
  classical
  let B : Set (GenCausalTeam sig) := {T | ¬ ∀ γ ∈ Γ, γ.ModelsGCT T}
  have hB (T : B) : ∃ γ ∈ Γ, ¬ γ.ModelsGCT T.1 := (not_forall.mp T.2).imp fun _ ↦ not_imp.mp
  let s : Finset (FormulaCOV sig) := Finset.univ.image fun T : B ↦ (hB T).choose
  have hs : (s : Set _) ⊆ Γ := fun _ hγ ↦
    let ⟨T, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ); h ▸ (hB T).choose_spec.1
  exact ⟨s, hs, fun T ↦ ⟨fun hΓ _ hγ ↦ hΓ _ (hs hγ), fun hT ↦ by_contra fun hn ↦
    (hB ⟨T, hn⟩).choose_spec.2 (hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩⟩

private theorem splitting_prop_bigVvee (Δ : Set (FormulaCO sig)) {l : List (FormulaCOV sig)}
    (hl : l ≠ []) (h : FormulaCOV.SemEntailsGCT (FormulaCO.toCOV '' Δ) (FormulaCOV.bigVvee sig l)) :
    ∃ χ ∈ l, FormulaCOV.SemEntailsGCT (FormulaCO.toCOV '' Δ) χ := match l with
  | [] => (hl rfl).elim | [χ] => ⟨χ, List.mem_cons_self, h⟩
  | χ₁ :: χ₂ :: rest => (FormulaCOV.splitting_prop Δ χ₁ _ h).elim (⟨χ₁, List.mem_cons_self, ·⟩)
      fun h₂ ↦ let ⟨χ, hχ, hs⟩ := splitting_prop_bigVvee Δ (List.cons_ne_nil χ₂ rest) h₂
        ⟨χ, List.mem_cons_of_mem _ hχ, hs⟩

private theorem completenessGCT_singleton (φ ψ : FormulaCOV sig)
    (h : FormulaCOV.SemEntailsGCT {φ} ψ) : ProvableCOVG {φ} ψ := by
  have hnf : FormulaCOV.SemEntailsGCT {FormulaCOV.bigVvee sig (φ.resolutions.map FormulaCO.toCOV)}
      (FormulaCOV.bigVvee sig (ψ.resolutions.map FormulaCO.toCOV)) := fun T hT ↦
    (ProvableCOVG.soundGCT (.normal_form_derivable_mp ψ)) T fun _ hγ ↦ hγ ▸
      h T fun _ hδ ↦ hδ ▸ (ProvableCOVG.soundGCT (.normal_form_derivable_mpr φ)) T hT
  refine ProvableCOVG.bigVveeE (.normal_form_derivable_mp φ) fun χ hχ ↦ ?_
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hχ
  obtain ⟨χ', hχ', hsemχ⟩ := splitting_prop_bigVvee {γ} (by simp [ψ.resolutions_ne_nil]) fun T hT ↦
    hnf T fun _ hm ↦ hm ▸ (FormulaCOV.modelsGCT_bigVvee_of_ne_nil T
      (by simp [φ.resolutions_ne_nil])).mpr ⟨γ.toCOV, hχ, hT _ ⟨γ, rfl, rfl⟩⟩
  obtain ⟨β, _, rfl⟩ := List.mem_map.mp hχ'
  exact mono_ins ((ProvableCOVG.normal_form_derivable_mpr ψ).subst fun _ hm ↦ hm ▸
    ProvableCOVG.bigVveeI hχ' (ProvableCOVG.of_provableCO_subset (by simp)
      ((ProvableCO.completenessGCT {γ} β).mp fun T hT ↦ (FormulaCO.modelsGCT_toCOV T β).mp
        (hsemχ T fun _ ⟨δ, hδ, heq⟩ ↦ heq ▸ (FormulaCO.modelsGCT_toCOV T δ).mpr (hT _ hδ)))))

/-- Completeness of `ProvableCOVG` over generalized causal teams (`TEOCOMPLCOU`):
`Γ ⊨^g ψ ↔ Γ ⊢ ψ` for any premise set `Γ : Set (FormulaCOV sig)` and formula `ψ`. -/
theorem ProvableCOVG.completenessGCT (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    FormulaCOV.SemEntailsGCT Γ ψ ↔ ProvableCOVG Γ ψ := by
  refine ⟨fun hsem ↦ ?_, ProvableCOVG.soundGCT⟩
  obtain ⟨s, hsSub, heqv⟩ := exists_finset_semEquivGCT Γ
  have hΓφ := bigAnd_iff.mpr fun γ hγ ↦ ax (hsSub (Finset.mem_toList.mp hγ)) (Γ := Γ)
  exact (completenessGCT_singleton (FormulaCOV.bigAnd sig s.toList) ψ fun T hT ↦ hsem T
    ((heqv T).mpr fun γ hγ ↦ (FormulaCOV.modelsGCT_bigAnd T s.toList).mp (hT _ rfl) γ
      (Finset.mem_toList.mpr hγ))).subst fun _ hm ↦ hm ▸ hΓφ

end DeductionCOV

end Papers.arxiv_2201_08750
