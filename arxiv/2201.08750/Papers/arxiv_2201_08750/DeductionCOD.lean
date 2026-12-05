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

/-! # Natural Deduction System for `COd` over Generalized Causal Teams
Formalizes Section 5.3 of `arXiv:2201.08750v1`: `ProvableCODG`,
`instantiation_form`, `soundGCT`/`soundCT`, `plug_mono`, `derivable_rules_cod`,
`cod_constancy_nf`, `instantiation_prop`, `instantiation_2_form`, and `completenessGCT`. -/

@[expose] public section
namespace Papers.arxiv_2201_08750
open FormulaCOD (conAtom modelsGCT_conAtom modelsGCT_bigAnd modelsGCT_conAtom_iff_vvee)
open FormulaCO (modelsGCT_toCOD modelsGCT_bot modelsGCT_toCOV)
universe u v
variable {sig : CausalSignature.{u, v}}

/-! ### The `COd` Natural Deduction System (`system_cod_g`) and Structural Properties -/
/-- Natural deduction system `Γ ⊢ φ` for `COd` over generalized causal teams (`system_cod_g`). -/
inductive ProvableCODG : Set (FormulaCOD sig) → FormulaCOD sig → Prop where
  | ax {Γ φ} (h : φ ∈ Γ) : ProvableCODG Γ φ
  | valDef (Γ : Set (FormulaCOD sig)) (w : sig.Dom) : ProvableCODG Γ
      (FormulaCOD.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCODG Γ (.eq w x) → ProvableCODG Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCODG Γ φ → ProvableCODG Γ ψ → ProvableCODG Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCODG Γ (.and φ ψ) → ProvableCODG Γ φ
  | andER {Γ φ ψ} : ProvableCODG Γ (.and φ ψ) → ProvableCODG Γ ψ
  | orIL {Γ φ ψ} : ProvableCODG Γ φ → ProvableCODG Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCODG Γ ψ → ProvableCODG Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCODG Γ (.or φ ψ) →
      ProvableCODG (insert φ Γ) α.toCOD → ProvableCODG (insert ψ Γ) α.toCOD → ProvableCODG Γ α.toCOD
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCODG (insert α.toCOD Γ) (FormulaCO.bot sig).toCOD → ProvableCODG Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ} :
      ProvableCODG Γ α.toCOD → ProvableCODG Γ (.neg α) → ProvableCODG Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCODG (insert (.neg α) Γ) (FormulaCO.bot sig).toCOD → ProvableCODG Γ α.toCOD
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCODG Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOD sig} (hcf : θ.IsCfFree) :
      ProvableCODG Γ (FormulaCO.eqSeq sig ant).toCOD → ProvableCODG Γ θ → ProvableCODG Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ) (hinc : ¬ IsConsistentAnt ant) : ProvableCODG Γ (.cf ant φ)
  | cfBotE {Γ ant φ} (hcons : IsConsistentAnt ant) :
      ProvableCODG Γ (.cf ant (FormulaCO.bot sig).toCOD) → ProvableCODG Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCODG Γ (.cf ant₁ φ) →
      ProvableCODG {(FormulaCO.eqSeq sig ant₁).toCOD} (FormulaCO.eqSeq sig ant₂).toCOD →
      ProvableCODG {(FormulaCO.eqSeq sig ant₂).toCOD} (FormulaCO.eqSeq sig ant₁).toCOD →
      ProvableCODG Γ (.cf ant₂ φ)
  | cfRplC {Γ a φ ψ} : ProvableCODG Γ (.cf a φ) → ProvableCODG {φ} ψ → ProvableCODG Γ (.cf a ψ)
  | cfAndI {Γ ant φ ψ} :
      ProvableCODG Γ (.cf ant φ) → ProvableCODG Γ (.cf ant ψ) → ProvableCODG Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant α} : ProvableCODG Γ (.neg (.cf ant α)) → ProvableCODG Γ (.cf ant (.neg α))
  | cfExtr {Γ} {ant₁ : List (Σ w : sig.Dom, sig.Ran w)} {ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCODG Γ (.cf ant₁ (.cf ant₂ φ)) → ProvableCODG Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCODG Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCODG Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCODG Γ (affects sig xs[i] xs[i + 1]).toCOD) →
      ProvableCODG Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCODG Γ (.or φ ψ) → ProvableCODG Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCODG Γ (.or (.or φ ψ) χ) → ProvableCODG Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCODG Γ (.or φ ψ) → ProvableCODG (insert φ Γ) χ → ProvableCODG Γ (.or χ ψ)
  | cfOrDst {Γ a φ ψ} : ProvableCODG Γ (.cf a (.or φ ψ)) → ProvableCODG Γ (.or (.cf a φ) (.cf a ψ))
  | cfOrDstInv {Γ a φ ψ} :
      ProvableCODG Γ (.or (.cf a φ) (.cf a ψ)) → ProvableCODG Γ (.cf a (.or φ ψ))
  | conI {Γ w} {x : sig.Ran w} : ProvableCODG Γ (.eq w x) → ProvableCODG Γ (conAtom w)
  | depE {Γ xs y} : ProvableCODG Γ (.dep xs y) →
      (∀ x ∈ xs, ProvableCODG Γ (conAtom x)) → ProvableCODG Γ (conAtom y)
  | conE {Γ ψ} (C : CODCtx sig) (w : sig.Dom) : ProvableCODG Γ (C.plug (conAtom w)) →
      (∀ x : sig.Ran w, ProvableCODG (insert (C.plug (.eq w x)) Γ) ψ) → ProvableCODG Γ ψ
  | depI {Γ xs y} :
      ProvableCODG (Γ ∪ (conAtom '' {x | x ∈ xs})) (conAtom y) → ProvableCODG Γ (.dep xs y)

namespace ProvableCODG
private theorem codg_map {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (R : Set (FormulaCOD sig) → Set (FormulaCOD sig) → Prop)
    (hax : ∀ {A B ψ}, R A B → ψ ∈ A → ProvableCODG B ψ)
    (hins : ∀ {A B χ}, R A B → R (insert χ A) (insert χ B))
    (huni : ∀ {A B S}, R A B → R (A ∪ S) (B ∪ S)) (hR : R Γ Δ) (h : ProvableCODG Γ φ) :
    ProvableCODG Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact hax hR hm | depI _ ih => exact depI (ih (huni hR))
  | orRpl _ _ i1 i2 => exact orRpl (i1 hR) (i2 (hins hR))
  | orE _ _ _ i0 i1 i2 => exact orE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | negI _ ih => exact negI (ih (hins hR)) | raa _ ih => exact raa (ih (hins hR))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hR) h12 h21 | cfRplC _ hc ih => exact cfRplC (ih hR) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hR
  | depE _ _ i1 i2 => exact depE (i1 hR) fun x hx ↦ i2 x hx hR
  | conE C w _ _ i1 i2 => exact conE C w (i1 hR) fun x ↦ i2 x (hins hR)
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih
        first
        | exact valUnq ‹_› (ih hR) | exact andEL (ih hR) | exact andER (ih hR) | exact orIL (ih hR)
        | exact orIR (ih hR) | exact cfBotE ‹_› (ih hR) | exact negCfE (ih hR) | exact orCom (ih hR)
        | exact cfExtr ‹_› (ih hR) | exact cfExp ‹_› (ih hR) | exact orAss (ih hR)
        | exact cfOrDst (ih hR) | exact cfOrDstInv (ih hR) | exact conI (ih hR) )
    | ( rename_i i1 i2
        first
        | exact andI (i1 hR) (i2 hR) | exact negE (i1 hR) (i2 hR)
        | exact cfI ‹_› (i1 hR) (i2 hR) | exact cfAndI (i1 hR) (i2 hR) )

/-- Weakening, substitution, cut, and compactness for `ProvableCODG`. -/
theorem mono {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig} (hsub : Γ ⊆ Δ)
    (h : ProvableCODG Γ φ) : ProvableCODG Δ φ := codg_map (· ⊆ ·) (fun h hm ↦ ax (h hm))
  (fun h ↦ Set.insert_subset_insert h) (fun h ↦ Set.union_subset_union_left _ h) hsub h
theorem subst {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig} (h : ProvableCODG Γ φ)
    (hsub : ∀ γ ∈ Γ, ProvableCODG Δ γ) : ProvableCODG Δ φ :=
  codg_map (fun A B ↦ ∀ γ ∈ A, ProvableCODG B γ) (fun h hm ↦ h _ hm) (fun h _ hm ↦ hm.elim
    (· ▸ ax (Or.inl rfl)) fun h' ↦ (h _ h').mono (Set.subset_insert _ _)) (fun h _ hm ↦ hm.elim
    (fun h' ↦ (h _ h').mono Set.subset_union_left) fun h' ↦ ax (Or.inr h')) hsub h
theorem cut {Γ : Set (FormulaCOD sig)} {φ ψ : FormulaCOD sig} (hφ : ProvableCODG Γ φ)
    (hψ : ProvableCODG (insert φ Γ) ψ) : ProvableCODG Γ ψ := hψ.subst fun _ hm ↦ hm.elim (· ▸ hφ) ax
private lemma mono_ins {Γ Δ : Set (FormulaCOD sig)} {χ φ : FormulaCOD sig} (h : Γ ⊆ Δ)
    (p : ProvableCODG (insert χ Γ) φ) : ProvableCODG (insert χ Δ) φ :=
  p.mono (Set.insert_subset_insert h)
private lemma mono_sub {Γ : Set (FormulaCOD sig)} {χ φ : FormulaCOD sig} (h : ProvableCODG {χ} φ) :
    ProvableCODG (insert χ Γ) φ := h.mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
private lemma compact_pair {Γ : Set (FormulaCOD sig)} {P₁ P₂ Q : Set (FormulaCOD sig) → Prop}
    (m₁ : ∀ {A B}, A ⊆ B → P₁ A → P₁ B) (m₂ : ∀ {A B}, A ⊆ B → P₂ A → P₂ B)
    (i1 : ∃ s : Finset (FormulaCOD sig), ↑s ⊆ Γ ∧ P₁ s)
    (i2 : ∃ s : Finset (FormulaCOD sig), ↑s ⊆ Γ ∧ P₂ s) (f : ∀ {Δ}, P₁ Δ → P₂ Δ → Q Δ) :
    ∃ s : Finset (FormulaCOD sig), ↑s ⊆ Γ ∧ Q s := by
  classical
  obtain ⟨s₁, h1, p1⟩ := i1; obtain ⟨s₂, h2, p2⟩ := i2
  exact ⟨s₁ ∪ s₂, by simp [h1, h2], f (m₁ (by simp) p1) (m₂ (by simp) p2)⟩
private lemma compact_erase {Γ : Set (FormulaCOD sig)} {α φ : FormulaCOD sig}
    (ih : ∃ s : Finset (FormulaCOD sig), ↑s ⊆ insert α Γ ∧ ProvableCODG ↑s φ) :
    ∃ s : Finset (FormulaCOD sig), ↑s ⊆ Γ ∧ ProvableCODG (insert α ↑s) φ := by
  classical
  obtain ⟨s, hs, hp⟩ := ih
  exact ⟨s.erase α, fun _ hx ↦ let hm := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
    (Set.mem_insert_iff.mp (hs hm.2)).resolve_left hm.1, hp.mono fun x hx ↦
      if h : x = α then h ▸ Or.inl rfl else Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)⟩
theorem compact {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig} (h : ProvableCODG Γ φ) :
    ∃ s : Finset (FormulaCOD sig), (s : Set (FormulaCOD sig)) ⊆ Γ ∧ ProvableCODG (s : Set _) φ := by
  classical
  induction h with
  | @ax Γ φ hm => exact ⟨{φ}, by simpa using hm, ax (Finset.mem_singleton_self _)⟩
  | orE _ _ _ i0 i1 i2 =>
    exact compact_pair mono (fun {_ _} h p ↦ ⟨mono_ins h p.1, mono_ins h p.2⟩) i0
      (compact_pair mono_ins mono_ins (compact_erase i1) (compact_erase i2) And.intro)
      fun h0 ⟨h1, h2⟩ ↦ orE h0 h1 h2
  | negI _ ih => exact (compact_erase ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, negI hp⟩
  | raa _ ih => exact (compact_erase ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, raa hp⟩
  | cfRplA _ h12 h21 ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplA hp h12 h21⟩
  | cfRplC _ hc ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplC hp hc⟩
  | recur xs hnd hlen _ ih =>
    choose f hf hp using fun i : Fin (xs.length - 1) ↦ ih i.1 (by omega)
    exact ⟨Finset.univ.biUnion f, fun _ hx ↦ let ⟨i, h⟩ := Finset.mem_biUnion.mp hx; hf i h.2,
      recur xs hnd hlen fun i hi ↦ (hp ⟨i, by omega⟩).mono
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ _)))⟩
  | orRpl _ _ i1 i2 => exact compact_pair mono mono_ins i1 (compact_erase i2) orRpl
  | @depE _ xs _ _ _ i1 i2 =>
    choose f hf hp using fun i : Fin xs.length ↦ i2 xs[i] (List.getElem_mem i.isLt)
    exact compact_pair mono (fun {_ _} h p x hx ↦ (p x hx).mono h) i1 ⟨Finset.univ.biUnion f,
      fun _ hx ↦ let ⟨i, h⟩ := Finset.mem_biUnion.mp hx; hf i h.2, fun _ hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact (hp ⟨k, hk⟩).mono
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ _)))⟩ depE
  | conE C w _ _ i1 i2 =>
    choose f hf hp using fun x : sig.Ran w ↦ compact_erase (i2 x)
    exact compact_pair mono (fun {_ _} h p x ↦ mono_ins h (p x)) i1 ⟨Finset.univ.biUnion f,
      fun _ hx ↦ let ⟨x, h⟩ := Finset.mem_biUnion.mp hx; hf x h.2, fun x ↦ mono_ins
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ x))) (hp x)⟩
      (conE C w)
  | @depI Γ xs y _ ih =>
    obtain ⟨s, hs, hp⟩ := ih; exact ⟨s.filter (· ∈ Γ), fun _ hx ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2, depI (hp.mono fun _ h ↦ (hs h).elim
        (fun hΓ ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h, hΓ⟩))) Or.inr)⟩
  | _ =>
    first
    | exact ⟨∅, by simp, valDef _ _⟩ | exact ⟨∅, by simp, cfEff ‹_›⟩
    | exact ⟨∅, by simp, exFalsoCf _ ‹_›⟩
    | ( rename_i ih; refine ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, ?_⟩
        first
        | exact valUnq ‹_› hp | exact andEL hp | exact andER hp | exact orIL hp | exact orIR hp
        | exact cfBotE ‹_› hp | exact negCfE hp | exact cfExtr ‹_› hp | exact cfExp ‹_› hp
        | exact orCom hp | exact orAss hp | exact cfOrDst hp | exact cfOrDstInv hp | exact conI hp )
    | ( rename_i i1 i2
        first
        | exact compact_pair mono mono i1 i2 andI | exact compact_pair mono mono i1 i2 negE
        | exact compact_pair mono mono i1 i2 (cfI ‹_›) | exact compact_pair mono mono i1 i2 cfAndI )

/-- Propositional rules (`botE`, `top`, `bigAnd_iff`, `bigOrI`, `bigOrE`) and `CO` embedding. -/
theorem botE {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODG Γ (FormulaCO.bot sig).toCOD) : ProvableCODG Γ φ :=
  let h' := FormulaCO.bot_def sig ▸ h; negE (andEL h') (andER h')
theorem top (Γ : Set (FormulaCOD sig)) : ProvableCODG Γ (FormulaCO.top sig).toCOD :=
  (FormulaCO.top_def sig).symm ▸ negI (ax (Or.inl rfl))
theorem bigAnd_iff {Γ : Set (FormulaCOD sig)} {l : List (FormulaCOD sig)} :
    ProvableCODG Γ (FormulaCOD.bigAnd sig l) ↔ ∀ φ ∈ l, ProvableCODG Γ φ := match l with
  | [] => by simpa using top Γ | [φ] => by simp
  | _ :: ψ :: rest => by
    have ih := bigAnd_iff (Γ := Γ) (l := ψ :: rest)
    simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
    exact ⟨fun h ↦ ⟨andEL h, ih.mp (andER h)⟩, fun ⟨h1, h2⟩ ↦ andI h1 (ih.mpr h2)⟩
theorem bigOrI {Γ : Set (FormulaCOD sig)} {l : List (FormulaCOD sig)} {φ : FormulaCOD sig}
    (hmem : φ ∈ l) (h : ProvableCODG Γ φ) : ProvableCODG Γ (FormulaCOD.bigOr sig l) := match l with
  | [] => (List.not_mem_nil hmem).elim | [_] => (List.mem_singleton.mp hmem) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hmem).elim (· ▸ orIL h) fun hm ↦ orIR (bigOrI hm h)
theorem bigOrE {Γ : Set (FormulaCOD sig)} {l : List (FormulaCOD sig)} {α : FormulaCO sig}
    (h : ProvableCODG Γ (FormulaCOD.bigOr sig l))
    (hbr : ∀ φ ∈ l, ProvableCODG (insert φ Γ) α.toCOD) : ProvableCODG Γ α.toCOD := match l with
  | [] => botE h | [φ] => cut h (hbr φ List.mem_cons_self)
  | φ :: _ :: _ => orE h (hbr φ List.mem_cons_self) (bigOrE (ax (Or.inl rfl)) fun χ hχ ↦
      mono_ins (Set.subset_insert _ _) (hbr χ (.tail _ hχ)))
theorem of_provableCO {Δ : Set (FormulaCO sig)} {α : FormulaCO sig}
    (h : ProvableCO Δ α) : ProvableCODG (FormulaCO.toCOD '' Δ) α.toCOD := by induction h with
  | ax hm => exact ax (Set.mem_image_of_mem _ hm)
  | valDef _ w => simpa [toCOD_bigOr, Function.comp_def] using valDef _ w
  | orE _ _ _ i0 i1 i2 => rw [Set.image_insert_eq] at i1 i2; exact orE i0 i1 i2
  | negI _ ih => rw [Set.image_insert_eq] at ih; exact negI ih
  | raa _ ih => rw [Set.image_insert_eq] at ih; exact raa ih
  | cfI hcf _ _ i1 i2 => exact cfI ((FormulaCOD.isCfFree_toCOD _).mpr hcf) i1 i2
  | cfRplA _ _ _ ih h1 h2 => exact cfRplA ih (Set.image_singleton ▸ h1) (Set.image_singleton ▸ h2)
  | cfRplC _ _ ih ihc => exact cfRplC ih (Set.image_singleton ▸ ihc)
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen ih
  | _ =>
    first
    | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih
        first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih )
    | ( rename_i i1 i2; first | exact andI i1 i2 | exact negE i1 i2 | exact cfAndI i1 i2 )
theorem of_provableCO_subset {Δ : Set (FormulaCO sig)} {Γ : Set (FormulaCOD sig)}
    {α : FormulaCO sig} (hsub : FormulaCO.toCOD '' Δ ⊆ Γ) (h : ProvableCO Δ α) :
    ProvableCODG Γ α.toCOD := (of_provableCO h).mono hsub
end ProvableCODG

/-! ### Template Instantiation (`instantiation_form`) and Soundness -/
open CODTemplate in
/-- Zero-hole embedding `ofFormula`, context conversion `toTemplate`, and `instantiation_form`. -/
def CODTemplate.ofFormula : FormulaCOD sig → CODTemplate sig []
  | .eq w x => .eq w x | .dep xs y => .dep xs y | .neg α => .neg α | .cf a φ => .cf a (ofFormula φ)
  | .and φ ψ => .and (ofFormula φ) (ofFormula ψ) | .or φ ψ => .or (ofFormula φ) (ofFormula ψ)
@[simp] theorem CODTemplate.erase_ofFormula (φ : FormulaCOD sig) : (ofFormula φ).erase = φ := by
  induction φ <;> simp [ofFormula, *]
@[simp] theorem CODTemplate.instantiate_ofFormula (φ : FormulaCOD sig)
    (f : ∀ i : Fin ([] : List sig.Dom).length, sig.Ran (([] : List sig.Dom)[i])) :
    (ofFormula φ).instantiate f = φ := by induction φ generalizing f <;> simp [ofFormula, *]
/-- Convert a one-hole positive context `C` at variable `w` into a single-hole `CODTemplate`. -/
def CODCtx.toTemplate (C : CODCtx sig) (w : sig.Dom) : CODTemplate sig [w] := match C with
  | .hole => .hole w | .andLeft C r => .and (C.toTemplate w) (.ofFormula r)
  | .andRight l C => .and (.ofFormula l) (C.toTemplate w) | .cfConseq a C => .cf a (C.toTemplate w)
  | .orLeft C r => .or (C.toTemplate w) (.ofFormula r)
  | .orRight l C => .or (.ofFormula l) (C.toTemplate w)
@[simp] theorem CODTemplate.erase_toTemplate (C : CODCtx sig) (w : sig.Dom) :
    (C.toTemplate w).erase = C.plug (conAtom w) := by induction C <;> simp [CODCtx.toTemplate, *]
@[simp] theorem CODTemplate.instantiate_toTemplate (C : CODCtx sig) (w : sig.Dom)
    (f : ∀ i : Fin ([w] : List sig.Dom).length, sig.Ran (([w] : List sig.Dom)[i])) :
    (C.toTemplate w).instantiate f = C.plug (.eq w (f 0)) := by
  have hl : splitLeft (xs := [w]) (ys := []) f = f := by funext i; rw [Fin.fin_one_eq_zero i]; rfl
  have hr : splitRight (xs := []) (ys := [w]) f = f := by funext j; rw [Fin.fin_one_eq_zero j]; rfl
  induction C with
  | hole => rfl | cfConseq _ _ ih => simp [CODCtx.toTemplate, ih]
  | andLeft _ _ ih | orLeft _ _ ih => simp [CODCtx.toTemplate, hl, ih]
  | andRight _ _ ih | orRight _ _ ih => simp [CODCtx.toTemplate, hr, ih]
theorem instantiation_form {xs : List sig.Dom} (T : CODTemplate sig xs) (S : GenCausalTeam sig) :
    T.erase.ModelsGCT S ↔
      ∃ f : ∀ i : Fin xs.length, sig.Ran xs[i], (T.instantiate f).ModelsGCT S := by
  induction T generalizing S with
  | hole w =>
    rw [CODTemplate.erase_hole, ← FormulaCOD.conAtom_def, modelsGCT_conAtom_iff_vvee,
      FormulaCOV.modelsGCT_bigVvee_of_ne_nil S (by simp [Finset.univ_nonempty.ne_empty])]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, exists_exists_eq_and,
      FormulaCOV.modelsGCT_eq, CODTemplate.instantiate_hole, FormulaCOD.modelsGCT_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ (Fin.fin_one_eq_zero i).symm ▸ x, by simpa using hx⟩,
      fun ⟨f, hf⟩ ↦ ⟨f 0, hf⟩⟩
  | eq | dep | neg => exact ⟨fun h ↦ ⟨fun i ↦ i.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @and _ _ _ _ ih1 ih2 =>
    simp only [CODTemplate.erase_and, FormulaCOD.modelsGCT_and, ih1, ih2]
    exact ⟨fun ⟨⟨f₁, h1⟩, ⟨f₂, h2⟩⟩ ↦ ⟨CODTemplate.joinMap f₁ f₂, by simpa using ⟨h1, h2⟩⟩,
      fun ⟨f, h⟩ ↦ ⟨⟨CODTemplate.splitLeft f, by simpa using h.1⟩,
        ⟨CODTemplate.splitRight f, by simpa using h.2⟩⟩⟩
  | @or _ _ _ _ ih1 ih2 =>
    simp only [CODTemplate.erase_or, FormulaCOD.modelsGCT_or]
    exact ⟨fun ⟨_, _, hU, h1, h2⟩ ↦ let ⟨f₁, hf1⟩ := (ih1 _).mp h1; let ⟨f₂, hf2⟩ := (ih2 _).mp h2
      ⟨CODTemplate.joinMap f₁ f₂, _, _, hU, by simpa using hf1, by simpa using hf2⟩,
      fun ⟨_, _, _, hU, h1, h2⟩ ↦ ⟨_, _, hU, (ih1 _).mpr ⟨_, h1⟩, (ih2 _).mpr ⟨_, h2⟩⟩⟩
  | cf ant _ ih =>
    classical
    simp only [CODTemplate.erase_cf, FormulaCOD.modelsGCT_cf]
    exact ⟨fun h ↦ if hc : IsConsistentAnt ant then let ⟨f, hf⟩ := (ih _).mp (h hc)
      ⟨f, by simp [hf]⟩ else ⟨fun _ ↦ Classical.arbitrary _, fun hc' ↦ (hc hc').elim⟩,
      fun ⟨f, hf⟩ hc ↦ (ih _).mpr ⟨f, by simpa using hf hc⟩⟩

private lemma interveneGCT_sing (ant : List (Σ w : sig.Dom, sig.Ran w)) (st : RecCausalState sig) :
    interveneGenCausalTeam ant {st} = {interveneState ant st} := by
  ext x; simp [mem_interveneGenCausalTeam_iff, eq_comm]
private lemma interveneGCT_comp {ant₁ ant₂ ant : List (Σ w : sig.Dom, sig.Ran w)}
    (h : ∀ st, interveneState ant₂ (interveneState ant₁ st) = interveneState ant st) (T) :
    interveneGenCausalTeam ant₂ (interveneGenCausalTeam ant₁ T) = interveneGenCausalTeam ant T := by
  ext _; simp only [mem_interveneGenCausalTeam_iff]; exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h0⟩ ↦
    ⟨s, hs, (h s).symm.trans h0⟩, fun ⟨s, hs, h0⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, (h s).trans h0⟩⟩
private lemma mem_of_teamComp_eq {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp)
    {st : RecCausalState sig} (hst : st ∈ T) : ∃ s ∈ S, s.assign = st.assign :=
  GenCausalTeam.mem_teamComp_iff.mp (htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)
private lemma modelsGCT_sing_mp_co {α : FormulaCO sig} (hcf : α.IsCfFree)
    {a b : RecCausalState sig} (ha : a.assign = b.assign) (h : α.ModelsGCT {a}) :
    α.ModelsGCT {b} := match α with
  | .eq _ _ => fun _ hb ↦ hb ▸ ha ▸ h a rfl
  | .neg β => fun _ hb hn ↦ h a rfl (modelsGCT_sing_mp_co (α := β) hcf ha.symm (hb ▸ hn))
  | .and _ _ => ⟨modelsGCT_sing_mp_co hcf.1 ha h.1, modelsGCT_sing_mp_co hcf.2 ha h.2⟩
  | .or α β => let ⟨T₁, T₂, hU, h1, h2⟩ := h; ((Set.mem_union a T₁ T₂).mp (hU ▸ rfl)).elim
      (fun m ↦ ⟨{b}, ∅, Set.union_empty _, modelsGCT_sing_mp_co hcf.1 ha (α.modelsGCT_mono
        (fun _ h ↦ h ▸ m) h1), β.modelsGCT_empty⟩) fun m ↦ ⟨∅, {b}, Set.empty_union _,
        α.modelsGCT_empty, modelsGCT_sing_mp_co hcf.2 ha (β.modelsGCT_mono (fun _ h ↦ h ▸ m) h2)⟩
  | .cf _ _ => hcf.elim
private lemma modelsGCT_mp_of_teamComp_eq_cod {θ : FormulaCOD sig} (hcf : θ.IsCfFree)
    {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp) (hS : θ.ModelsGCT S) :
    θ.ModelsGCT T := match θ with
  | .eq _ _ => fun _ h ↦ (mem_of_teamComp_eq htc h).elim fun _ ⟨hs, ha⟩ ↦ ha ▸ hS _ hs
  | .dep _ _ => fun _ h1 _ h2 hag ↦ (mem_of_teamComp_eq htc h1).elim fun _ ⟨s1, a1⟩ ↦
      (mem_of_teamComp_eq htc h2).elim fun _ ⟨s2, a2⟩ ↦ a1 ▸ a2 ▸ hS _ s1 _ s2 fun w hw ↦
        a1.symm ▸ a2.symm ▸ hag w hw
  | .neg _ => fun _ h hb ↦ (mem_of_teamComp_eq htc h).elim fun _ ⟨hs, ha⟩ ↦
      hS _ hs (modelsGCT_sing_mp_co hcf ha.symm hb)
  | .and _ _ => ⟨modelsGCT_mp_of_teamComp_eq_cod hcf.1 htc hS.1,
      modelsGCT_mp_of_teamComp_eq_cod hcf.2 htc hS.2⟩
  | .or _ _ => let ⟨T₁, T₂, hU, h1, h2⟩ := hS
    have hsub {W : GenCausalTeam sig} (hWS : W ⊆ S) : W.teamComp = GenCausalTeam.teamComp
        {st ∈ T | st.assign ∈ W.teamComp} := Set.ext fun s ↦ by
      simp only [GenCausalTeam.mem_teamComp_iff, Set.mem_sep_iff]
      exact ⟨fun ⟨st, hst, hs⟩ ↦ (mem_of_teamComp_eq htc.symm (hWS hst)).elim fun st' h' ↦
          ⟨st', ⟨h'.1, st, hst, hs ▸ h'.2.symm⟩, h'.2.trans hs⟩,
        fun ⟨_, ⟨_, s₀, hs₀, ha⟩, hs⟩ ↦ ⟨s₀, hs₀, ha.trans hs⟩⟩
    ⟨_, _, Set.ext fun st ↦ ⟨fun h ↦ h.elim And.left And.left, fun hst ↦
      (GenCausalTeam.teamComp_union T₁ T₂ ▸ hU ▸ htc ▸ GenCausalTeam.mem_teamComp_iff.mpr
        ⟨st, hst, rfl⟩).imp (⟨hst, ·⟩) (⟨hst, ·⟩)⟩,
      modelsGCT_mp_of_teamComp_eq_cod hcf.1 (hsub (hU ▸ Set.subset_union_left)) h1,
      modelsGCT_mp_of_teamComp_eq_cod hcf.2 (hsub (hU ▸ Set.subset_union_right)) h2⟩
  | .cf _ _ => hcf.elim
private lemma interveneState_equiv_of_eqSeq_cod {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h12 : FormulaCOD.SemEntailsGCT {(FormulaCO.eqSeq sig ant₁).toCOD}
      (FormulaCO.eqSeq sig ant₂).toCOD) (h21 : FormulaCOD.SemEntailsGCT
      {(FormulaCO.eqSeq sig ant₂).toCOD} (FormulaCO.eqSeq sig ant₁).toCOD)
    (hc₂ : IsConsistentAnt ant₂) : IsConsistentAnt ant₁ ∧
      ∀ st : RecCausalState sig, (interveneState ant₁ st).Equiv (interveneState ant₂ st) := by
  classical
  have toCO {a b} (h : FormulaCOD.SemEntailsGCT {(FormulaCO.eqSeq sig a).toCOD}
      (FormulaCO.eqSeq sig b).toCOD) := (ProvableCO.completenessGCT {FormulaCO.eqSeq sig a}
    (FormulaCO.eqSeq sig b)).mp fun T hT ↦ (modelsGCT_toCOD T _).mp
    (h T fun _ hm ↦ hm ▸ (modelsGCT_toCOD T _).mpr (hT _ rfl))
  let st₀ : RecCausalState sig := ⟨fun _ ↦ Classical.arbitrary _, ⟨∅, fun _ ↦ ∅, fun _ h ↦ h,
    fun _ _ ↦ rfl, fun _ _ ↦ Classical.arbitrary _, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun _ hv ↦ (Relation.TransGen.head'_iff.mp hv).elim fun _ ⟨h, _⟩ ↦ h, fun _ h ↦ h.elim⟩
  refine ⟨by_contra fun hinc ↦ Set.singleton_ne_empty _ ((modelsGCT_bot _).mp
    (interveneGCT_sing ant₂ st₀ ▸ ProvableCO.soundGCT (.cfRplA (.exFalsoCf (Γ := ∅) (.bot sig)
      hinc) (toCO h12) (toCO h21)) {st₀} (fun _ hm ↦ hm.elim) hc₂)), fun st ↦ ?_⟩
  let s₁ := interveneState ant₁ st
  have h2 := interveneGCT_sing ant₂ st ▸ ProvableCO.soundGCT (.cfRplA (.ax (Set.mem_singleton
    (FormulaCO.cf ant₁ (.and (FormulaCO.eqAssign s₁.assign) (phiEqns s₁.eqns))))) (toCO h12)
    (toCO h21)) {st} (fun _ hm ↦ hm ▸ fun _ ↦ by rw [interveneGCT_sing]; exact
      ⟨(FormulaCO.modelsGCT_eqAssign _ _).mpr fun _ h ↦ congrArg RecCausalState.assign h,
       (modelsGCT_phiEqns _ _).mpr fun _ h ↦ h ▸ .refl _⟩) hc₂
  exact ⟨((FormulaCO.modelsGCT_eqAssign _ _).mp h2.1 _ rfl).symm,
    ((modelsGCT_phiEqns _ _).mp h2.2 _ rfl).symm⟩
private lemma modelsGCT_insert_mono_cod {Γ : Set (FormulaCOD sig)} {S T : GenCausalTeam sig}
    {χ : FormulaCOD sig} (hS : S ⊆ T) (hχ : χ.ModelsGCT S) (hΓ : ∀ γ ∈ Γ, γ.ModelsGCT T) :
    ∀ γ ∈ insert χ Γ, FormulaCOD.ModelsGCT S γ :=
  fun _ h ↦ h.elim (· ▸ hχ) fun hm ↦ FormulaCOD.modelsGCT_mono hS (hΓ _ hm)
private lemma bot_contra_cod {Γ : Set (FormulaCOD sig)} {T : GenCausalTeam sig}
    {st : RecCausalState sig} (hst : st ∈ T) (hΓ : ∀ γ ∈ Γ, γ.ModelsGCT T) {ψ : FormulaCOD sig}
    (hψ : ψ.ModelsGCT {st}) (ih : FormulaCOD.SemEntailsGCT (insert ψ Γ) (FormulaCO.bot sig).toCOD) :
    False := Set.singleton_ne_empty st ((modelsGCT_bot _).mp ((modelsGCT_toCOD {st} _).mp
  (ih {st} (modelsGCT_insert_mono_cod (Set.singleton_subset_iff.mpr hst) hψ hΓ))))

/-- Soundness of `ProvableCODG` over generalized causal teams and causal teams. -/
theorem ProvableCODG.soundGCT {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODG Γ φ) : FormulaCOD.SemEntailsGCT Γ φ := by induction h with
  | ax hm => exact fun _ g ↦ g _ hm
  | valDef _ w => intro T _; simpa [← modelsGCT_toCOD, toCOD_bigOr, Function.comp_def] using
      (ProvableCO.valDef (∅ : Set _) w).soundGCT T (by simp)
  | valUnq hne _ ih => exact fun T hΓ st hst h ↦ hne ((ih T hΓ st hst).symm.trans (h st rfl))
  | andI _ _ i1 i2 => exact fun _ g ↦ ⟨i1 _ g, i2 _ g⟩
  | andEL _ ih => exact fun T hΓ ↦ (ih T hΓ).1 | andER _ ih => exact fun T hΓ ↦ (ih T hΓ).2
  | orIL _ ih => exact fun T hΓ ↦ ⟨T, ∅, Set.union_empty T, ih T hΓ, FormulaCOD.modelsGCT_empty _⟩
  | orIR _ ih => exact fun T hΓ ↦ ⟨∅, T, Set.empty_union T, FormulaCOD.modelsGCT_empty _, ih T hΓ⟩
  | orE _ _ _ i0 i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hU, p1, p2⟩ := i0 T hΓ
    exact (modelsGCT_toCOD T _).mpr (hU ▸ FormulaCO.modelsGCT_union
      ((modelsGCT_toCOD T₁ _).mp (i1 T₁ (modelsGCT_insert_mono_cod (hU ▸ Set.subset_union_left)
        p1 hΓ))) ((modelsGCT_toCOD T₂ _).mp (i2 T₂ (modelsGCT_insert_mono_cod
        (hU ▸ Set.subset_union_right) p2 hΓ))))
  | negI _ ih => exact fun T hΓ st hst hα ↦ bot_contra_cod hst hΓ ((modelsGCT_toCOD _ _).mpr hα) ih
  | negE _ _ i1 i2 => exact fun T hΓ ↦ (Set.eq_empty_iff_forall_notMem.mpr fun st hst ↦ i2 T hΓ
      st hst ((modelsGCT_toCOD _ _).mp (FormulaCOD.modelsGCT_mono (fun _ h ↦ h ▸ hst)
        (i1 T hΓ)))) ▸ FormulaCOD.modelsGCT_empty _
  | raa _ ih => exact fun T hΓ ↦ (modelsGCT_toCOD T _).mpr ((FormulaCO.modelsGCT_iff_singleton _
      T).mpr fun st hst ↦ Classical.byContradiction fun hn ↦ bot_contra_cod hst hΓ
        (FormulaCO.toCOD_neg _ ▸ (modelsGCT_toCOD _ _).mpr
          ((FormulaCO.modelsGCT_neg_singleton _ _).mpr hn)) ih)
  | cfEff hmem =>
    intro T _ hcons _ hst; obtain ⟨st₀, _, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    simp [interveneAssign_eq st₀.eqns st₀.isRec, (antToMap_eq_some_iff hcons _ _).mpr hmem]
  | @cfI _ ant _ hcf _ _ i1 i2 =>
    intro T hΓ hcons; refine modelsGCT_mp_of_teamComp_eq_cod hcf (Set.ext fun s ↦ ?_) (i2 T hΓ)
    have hid st (h : st ∈ T) := interveneAssign_eq_self_of_compatible st.isRec hcons st.compat
      ((FormulaCO.modelsGCT_eqSeq T ant).mp ((modelsGCT_toCOD T _).mp (i1 T hΓ)) st h)
    simp only [GenCausalTeam.mem_teamComp_iff, mem_interveneGenCausalTeam_iff]
    exact ⟨fun ⟨st, h, hs⟩ ↦ ⟨_, ⟨st, h, rfl⟩, (hid st h).trans hs⟩,
      fun ⟨_, ⟨st, h, rfl⟩, ha⟩ ↦ ⟨st, h, (hid st h).symm.trans ha⟩⟩
  | exFalsoCf _ hinc => exact fun _ _ hcons ↦ (hinc hcons).elim
  | @cfBotE _ ant _ hcons _ ih => exact fun T hΓ ↦ (Set.eq_empty_iff_forall_notMem.mpr fun st h ↦
      Set.notMem_empty _ ((modelsGCT_bot _).mp ((modelsGCT_toCOD _ _).mp (ih T hΓ hcons)) ▸
        mem_interveneGenCausalTeam_iff.mpr ⟨st, h, rfl⟩)) ▸ FormulaCOD.modelsGCT_empty _
  | cfRplA _ _ _ ih ih12 ih21 =>
    intro T hΓ hc₂; obtain ⟨hc₁, heqv⟩ := interveneState_equiv_of_eqSeq_cod ih12 ih21 hc₂
    exact (FormulaCOD.modelsGCT_equiv ((GenCausalTeam.equiv_iff_forall_exists _ _).mpr
      ⟨by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩,
       by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩⟩)).mp (ih T hΓ hc₁)
  | cfRplC _ _ ih ihc => exact fun T hΓ a ↦ ihc _ (by rintro _ rfl; exact ih T hΓ a)
  | cfAndI _ _ i1 i2 => exact fun T hΓ hcons ↦ ⟨i1 T hΓ hcons, i2 T hΓ hcons⟩
  | negCfE _ ih =>
    intro T hΓ _ st hst hm; obtain ⟨st₀, _, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    exact ih T hΓ st₀ ‹_› fun _ ↦ interveneGCT_sing _ _ ▸ hm
  | cfExtr hcons _ ih =>
    intro T hΓ hc; have h₂ : IsConsistentAnt _ := fun p hp q hq ↦
      hc p (List.mem_append_right _ hp) q (List.mem_append_right _ hq)
    exact interveneGCT_comp
      (interveneState_interveneState_of_consistent hcons h₂) T ▸ ih T hΓ hcons h₂
  | cfExp hdisj _ ih =>
    intro T hΓ hc₁ hc₂; refine interveneGCT_comp
      (interveneState_interveneState_of_disjoint hdisj hc₁ hc₂) T ▸ ih T hΓ ?_
    rintro ⟨pw, px⟩ hp ⟨qw, qx⟩ hq hpq; dsimp at hpq; subst hpq
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    exacts [hc₁ _ hp _ hq rfl, (hdisj.notMem_of_mem_left ⟨px, hp⟩ ⟨qx, hq⟩).elim,
      (hdisj.notMem_of_mem_left ⟨qx, hq⟩ ⟨px, hp⟩).elim, hc₂ _ hp _ hq rfl]
  | recur xs hnd hlen _ ih =>
    exact fun T hΓ ↦ (modelsGCT_toCOD T _).mpr ((ProvableCO.recur (Γ := {a | a.ModelsGCT T}) xs
      hnd hlen fun i hi ↦ .ax ((modelsGCT_toCOD T _).mp (ih i hi T hΓ))).soundGCT T fun _ h ↦ h)
  | orCom _ ih => exact fun T hΓ ↦ let ⟨A, B, hU, p1, p2⟩ := ih T hΓ
      ⟨B, A, Set.union_comm A B ▸ hU, p2, p1⟩
  | orAss _ ih => exact fun T hΓ ↦ let ⟨_, C, hU, ⟨A, B, h12, p1, p2⟩, p3⟩ := ih T hΓ
      ⟨A, B ∪ C, by rw [← Set.union_assoc, h12, hU], p1, ⟨B, C, rfl, p2, p3⟩⟩
  | orRpl _ _ i1 i2 => exact fun T hΓ ↦ let ⟨A, B, hU, p1, p2⟩ := i1 T hΓ
      ⟨A, B, hU, i2 A (modelsGCT_insert_mono_cod (hU ▸ Set.subset_union_left) p1 hΓ), p2⟩
  | @cfOrDst _ ant _ _ _ ih =>
    intro T hΓ; by_cases hc : IsConsistentAnt ant
    · obtain ⟨S₁, S₂, hU, h1, h2⟩ := ih T hΓ hc
      exact ⟨{st ∈ T | interveneState ant st ∈ S₁}, {st ∈ T | interveneState ant st ∈ S₂},
        Set.ext fun st ↦ ⟨fun h ↦ h.elim And.left And.left, fun hst ↦ (hU ▸
          mem_interveneGenCausalTeam_iff.mpr ⟨st, hst, rfl⟩).imp (⟨hst, ·⟩) (⟨hst, ·⟩)⟩,
        fun _ ↦ FormulaCOD.modelsGCT_mono (fun _ h ↦
          let ⟨_, h₀, he⟩ := mem_interveneGenCausalTeam_iff.mp h; he ▸ h₀.2) h1,
        fun _ ↦ FormulaCOD.modelsGCT_mono (fun _ h ↦
          let ⟨_, h₀, he⟩ := mem_interveneGenCausalTeam_iff.mp h; he ▸ h₀.2) h2⟩
    · exact ⟨T, ∅, Set.union_empty T, fun h ↦ (hc h).elim, FormulaCOD.modelsGCT_empty _⟩
  | cfOrDstInv _ ih => exact fun T hΓ hc ↦ let ⟨A, B, hU, p1, p2⟩ := ih T hΓ
      ⟨_, _, by rw [← interveneGenCausalTeam_union, hU], p1 hc, p2 hc⟩
  | conI _ ih => exact fun T hΓ ↦ (modelsGCT_conAtom T _).mpr fun s₁ h1 s₂ h2 ↦
      (ih T hΓ s₁ h1).trans (ih T hΓ s₂ h2).symm
  | depE _ _ i1 i2 =>
    exact fun T hΓ ↦ (modelsGCT_conAtom T _).mpr fun s₁ h1' s₂ h2' ↦
      i1 T hΓ s₁ h1' s₂ h2' fun w hw ↦ (modelsGCT_conAtom T w).mp (i2 w hw T hΓ) s₁ h1' s₂ h2'
  | conE C w _ _ i1 i2 =>
    intro T hΓ; obtain ⟨f, hf⟩ := (instantiation_form (C.toTemplate w) T).mp
      (CODTemplate.erase_toTemplate C w ▸ i1 T hΓ)
    exact i2 (f 0) T
      (modelsGCT_insert_mono_cod .rfl (CODTemplate.instantiate_toTemplate C w f ▸ hf) hΓ)
  | depI _ ih =>
    intro T hΓ s₁ h1 s₂ h2 hag; refine (modelsGCT_conAtom _ _).mp (ih {s₁, s₂} (fun γ hm ↦ hm.elim
      (fun hγ ↦ FormulaCOD.modelsGCT_mono (fun _ h ↦ h.elim (· ▸ h1) (· ▸ h2)) (hΓ _ hγ))
      fun ⟨w, hw, he⟩ ↦ he ▸ (modelsGCT_conAtom _ _).mpr fun a ha b hb ↦ by
        rcases ha, hb with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [hag w hw]))
      s₁ (Or.inl rfl) s₂ (Or.inr rfl)
theorem ProvableCODG.soundCT {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODG Γ φ) : FormulaCOD.SemEntailsCT Γ φ := fun T hΓ ↦
  (FormulaCOD.modelsCT_iff_modelsGCT_toGen T φ).mpr
    (h.soundGCT T.toGen fun γ hγ ↦ (FormulaCOD.modelsCT_iff_modelsGCT_toGen T γ).mp (hΓ γ hγ))

/-! ### Monotonicity, Instantiation `LEMTRACE1COD`, Normal Forms, and Completeness -/
open ProvableCODG
/-- Positive-context monotonicity (`monotonicity_derivations`) and equivalence preservation. -/
private lemma ProvableCODG.cut₁ {Γ : Set (FormulaCOD sig)} {φ ψ : FormulaCOD sig}
    (h1 : ProvableCODG {φ} ψ) (h2 : ProvableCODG Γ φ) : ProvableCODG Γ ψ := cut h2 (mono_sub h1)
private lemma equiv_and {a₁ a₂ b₁ b₂ : FormulaCOD sig} (h1 : ProvableCODG {a₁} b₁)
    (h2 : ProvableCODG {a₂} b₂) : ProvableCODG {.and a₁ a₂} (.and b₁ b₂) :=
  andI (h1.cut₁ (andEL (ax rfl))) (h2.cut₁ (andER (ax rfl)))
private lemma equiv_or {a₁ a₂ b₁ b₂ : FormulaCOD sig} (h1 : ProvableCODG {a₁} b₁)
    (h2 : ProvableCODG {a₂} b₂) : ProvableCODG {.or a₁ a₂} (.or b₁ b₂) :=
  orCom (orRpl (orCom (orRpl (ax rfl) (mono_sub h1))) (mono_sub h2))
theorem ProvableCODG.plug_mono (C : CODCtx sig) {θ θ' : FormulaCOD sig} (h : ProvableCODG {θ} θ') :
    ProvableCODG {C.plug θ} (C.plug θ') := by induction C with
  | hole => exact h | cfConseq _ _ ih => exact cfRplC (ax rfl) ih
  | andLeft _ _ ih => exact equiv_and ih (ax rfl) | andRight _ _ ih => exact equiv_and (ax rfl) ih
  | orLeft _ _ ih => exact equiv_or ih (ax rfl) | orRight _ _ ih => exact equiv_or (ax rfl) ih
theorem ProvableCODG.plug_iff (C : CODCtx sig) {θ θ' : FormulaCOD sig} (h1 : ProvableCODG {θ} θ')
    (h2 : ProvableCODG {θ'} θ) : ProvableCODG {C.plug θ} (C.plug θ') ∧
      ProvableCODG {C.plug θ'} (C.plug θ) := ⟨plug_mono C h1, plug_mono C h2⟩
/-- Lemma  (`instantiation_2_form`) (i)–(ii). -/
private lemma instantiation_2_form_ctx {xs : List sig.Dom} (T : CODTemplate sig xs)
    (C : CODCtx sig) {Γ : Set (FormulaCOD sig)} {ψ : FormulaCOD sig}
    (h : ∀ f : ∀ i : Fin xs.length, sig.Ran xs[i],
      ProvableCODG (insert (C.plug (T.instantiate f)) Γ) ψ) :
    ProvableCODG (insert (C.plug T.erase) Γ) ψ := by induction T generalizing C Γ with
  | hole w =>
    exact conE C w (ax (Or.inl rfl)) fun x ↦ (h fun i ↦ (Fin.fin_one_eq_zero i).symm ▸ x).mono
      (Set.insert_subset_insert (Set.subset_insert _ _))
  | eq | dep | neg => exact h fun i ↦ i.elim0
  | cf ant _ ih => simpa using ih (C.comp (.cfConseq ant .hole)) fun f ↦ by simpa using h f
  | and T₁ T₂ ih1 ih2 =>
    simpa using ih1 (C.comp (.andLeft .hole T₂.erase)) fun f₁ ↦ by
      simpa using ih2 (C.comp (.andRight (T₁.instantiate f₁) .hole)) fun f₂ ↦ by
        simpa using h (CODTemplate.joinMap f₁ f₂)
  | or T₁ T₂ ih1 ih2 =>
    simpa using ih1 (C.comp (.orLeft .hole T₂.erase)) fun f₁ ↦ by
      simpa using ih2 (C.comp (.orRight (T₁.instantiate f₁) .hole)) fun f₂ ↦ by
        simpa using h (CODTemplate.joinMap f₁ f₂)
theorem instantiation_2_form {xs : List sig.Dom} (T : CODTemplate sig xs) :
    (∀ f : ∀ i : Fin xs.length, sig.Ran xs[i], ProvableCODG {T.instantiate f} T.erase) ∧
    (∀ {Γ : Set (FormulaCOD sig)} {ψ : FormulaCOD sig},
      (∀ f : ∀ i : Fin xs.length, sig.Ran xs[i], ProvableCODG (insert (T.instantiate f) Γ) ψ) →
      ProvableCODG (insert T.erase Γ) ψ) := by
  refine ⟨fun f ↦ ?_, fun h ↦ instantiation_2_form_ctx T .hole h⟩
  induction T with
  | hole => exact conI (ax rfl) | eq | dep | neg => exact ax rfl
  | and _ _ ih1 ih2 => exact equiv_and (ih1 _) (ih2 _)
  | or _ _ ih1 ih2 => exact equiv_or (ih1 _) (ih2 _)
  | cf _ _ ih => exact cfRplC (ax rfl) (ih f)
/-- Constancy-only predicates, template extraction `toCO`/`fullTemplate`, and `constancyStar`. -/
def FormulaCOD.HasOnlyCon : FormulaCOD sig → Prop
  | .eq _ _ | .neg _ => True | .dep xs _ => xs = []
  | .and φ ψ | .or φ ψ => φ.HasOnlyCon ∧ ψ.HasOnlyCon | .cf _ φ => φ.HasOnlyCon
private lemma hasOnlyCon_toCOD (α : FormulaCO sig) : α.toCOD.HasOnlyCon := by
  induction α <;> simp [FormulaCOD.HasOnlyCon, *]
private lemma hasOnlyCon_bigOr {l : List (FormulaCOD sig)} (hl : ∀ φ ∈ l, φ.HasOnlyCon) :
    (FormulaCOD.bigOr sig l).HasOnlyCon := match l with
  | [] => hasOnlyCon_toCOD _ | [φ] => hl φ List.mem_cons_self
  | φ :: _ :: _ => ⟨hl φ List.mem_cons_self, hasOnlyCon_bigOr fun χ hχ ↦ hl χ (.tail _ hχ)⟩
/-- Predicate expressing that a `CODTemplate` contains no unmarked dependence atoms. -/
def CODTemplate.HasNoDep : {xs : List sig.Dom} → CODTemplate sig xs → Prop
  | _, .hole _ | _, .eq _ _ | _, .neg _ => True | _, .dep _ _ => False
  | _, .and T₁ T₂ | _, .or T₁ T₂ => T₁.HasNoDep ∧ T₂.HasNoDep | _, .cf _ T => T.HasNoDep
/-- Instantiate a dependence-free `CODTemplate` directly as a `FormulaCO` formula. -/
def CODTemplate.toCO : {xs : List sig.Dom} → (T : CODTemplate sig xs) → T.HasNoDep →
    (∀ i : Fin xs.length, sig.Ran xs[i]) → FormulaCO sig
  | _, .hole w, _, f => .eq w (f ⟨0, by simp⟩) | _, .eq w x, _, _ => .eq w x
  | _, .dep _ _, h, _ => h.elim | _, .neg α, _, _ => .neg α
  | _, .and T₁ T₂, h, f => .and (T₁.toCO h.1 (splitLeft f)) (T₂.toCO h.2 (splitRight f))
  | _, .or T₁ T₂, h, f => .or (T₁.toCO h.1 (splitLeft f)) (T₂.toCO h.2 (splitRight f))
  | _, .cf ant T, h, f => .cf ant (T.toCO h f)
theorem CODTemplate.toCOD_toCO {xs : List sig.Dom} (T : CODTemplate sig xs) (h : T.HasNoDep)
    (f : ∀ i : Fin xs.length, sig.Ran xs[i]) : (T.toCO h f).toCOD = T.instantiate f := by
  induction T with
  | hole | eq | neg => rfl | dep => exact h.elim
  | and _ _ i1 i2 | or _ _ i1 i2 => simp [CODTemplate.toCO, i1 h.1, i2 h.2]
  | cf _ _ ih => simp [CODTemplate.toCO, ih h]
/-- Left-to-right list of dependent variables across all `dep` atoms in a `FormulaCOD` formula. -/
def FormulaCOD.fullHoleList : FormulaCOD sig → List sig.Dom
  | .eq _ _ | .neg _ => [] | .dep _ y => [y]
  | .and φ ψ | .or φ ψ => φ.fullHoleList ++ ψ.fullHoleList | .cf _ φ => φ.fullHoleList
/-- Convert a constancy-only `FormulaCOD` formula into a `CODTemplate` marking all `=(Y)` atoms. -/
def FormulaCOD.fullTemplate : (φ : FormulaCOD sig) → φ.HasOnlyCon → CODTemplate sig φ.fullHoleList
  | .eq w x, _ => .eq w x | .dep _ y, _ => .hole y | .neg α, _ => .neg α
  | .and φ ψ, h => .and (φ.fullTemplate h.1) (ψ.fullTemplate h.2)
  | .or φ ψ, h => .or (φ.fullTemplate h.1) (ψ.fullTemplate h.2)
  | .cf ant φ, h => .cf ant (φ.fullTemplate h)
theorem FormulaCOD.fullTemplate_erase (φ : FormulaCOD sig) (h : φ.HasOnlyCon) :
    (φ.fullTemplate h).erase = φ := by
  induction φ with
  | eq | neg => rfl | dep => cases h; rfl
  | cf _ _ ih => exact congrArg (FormulaCOD.cf _) (ih h)
  | and _ _ i1 i2 | or _ _ i1 i2 => exact congrArg₂ _ (i1 h.1) (i2 h.2)
theorem FormulaCOD.fullTemplate_hasNoDep (φ : FormulaCOD sig) (h : φ.HasOnlyCon) :
    (φ.fullTemplate h).HasNoDep := by
  induction φ with
  | eq | dep | neg => trivial
  | cf _ _ ih => exact ih h | and _ _ i1 i2 | or _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
/-- Constancy normal form `φ*`, replacing each `=(X; Y)` with `⋁_{x ∈ Ran(X)} (X = x ∧ =(Y))`. -/
noncomputable def FormulaCOD.constancyStar : FormulaCOD sig → FormulaCOD sig
  | .eq w x => .eq w x | .neg α => .neg α | .cf ant φ => .cf ant φ.constancyStar
  | .dep xs y => FormulaCOD.bigOr sig
      ((allAntsForVars xs).map fun vals ↦ .and (FormulaCO.eqSeq sig vals).toCOD (conAtom y))
  | .and φ ψ => .and φ.constancyStar ψ.constancyStar
  | .or φ ψ => .or φ.constancyStar ψ.constancyStar
theorem hasOnlyCon_constancyStar (φ : FormulaCOD sig) : φ.constancyStar.HasOnlyCon := by
  induction φ with
  | eq | neg => trivial | cf _ _ ih => exact ih
  | and _ _ i1 i2 | or _ _ i1 i2 => exact ⟨i1, i2⟩
  | dep => exact hasOnlyCon_bigOr fun _ hm ↦
      let ⟨_, _, he⟩ := List.mem_map.mp hm; he ▸ ⟨hasOnlyCon_toCOD _, rfl⟩
private lemma mem_allAntsForVars_covers (xs : List sig.Dom)
    {vals : List (Σ w : sig.Dom, sig.Ran w)} (hv : vals ∈ allAntsForVars xs) :
    ∀ w ∈ xs, ∃ x : sig.Ran w, ⟨w, x⟩ ∈ vals := by induction xs generalizing vals with
  | nil => intro _ h; cases h
  | cons u us ih =>
    simp only [allAntsForVars_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at hv
    obtain ⟨val, _, hr, rfl⟩ := hv; exact fun w hw ↦ by
      rcases List.mem_cons.mp hw with rfl | hw'
      exacts [⟨val, List.mem_cons_self⟩, let ⟨x, hx⟩ := ih hr w hw'; ⟨x, .tail _ hx⟩]
private lemma splitting_prop_bigVvee {ι : Type*} (Δ : Set (FormulaCO sig)) (l : List ι)
    (hl : l ≠ []) (g : ι → FormulaCOV sig)
    (h : FormulaCOV.SemEntailsGCT (FormulaCO.toCOV '' Δ) (FormulaCOV.bigVvee sig (l.map g))) :
    ∃ a ∈ l, FormulaCOV.SemEntailsGCT (FormulaCO.toCOV '' Δ) (g a) := match l with
  | [] => (hl rfl).elim | [a] => ⟨a, List.mem_cons_self, h⟩
  | a :: b :: r => (FormulaCOV.splitting_prop Δ _ _ h).elim (⟨a, List.mem_cons_self, ·⟩) fun h2 ↦
    let ⟨x, hx, hs⟩ := splitting_prop_bigVvee Δ (b :: r) (by simp) g h2; ⟨x, .tail _ hx, hs⟩
private lemma bigOr_map_mono {ι : Type*} {Γ : Set (FormulaCOD sig)} (f g : ι → FormulaCOD sig)
    (l : List ι) (h : ProvableCODG Γ (FormulaCOD.bigOr sig (l.map f)))
    (hg : ∀ a ∈ l, ProvableCODG (insert (f a) Γ) (g a)) :
    ProvableCODG Γ (FormulaCOD.bigOr sig (l.map g)) := match l with
  | [] => h | [a] => cut h (hg a List.mem_cons_self)
  | a :: b :: r => orCom (orRpl (orCom (orRpl h (hg a List.mem_cons_self))) (bigOr_map_mono f g
      (b :: r) (ax (Or.inl rfl)) fun x hx ↦ mono_ins (Set.subset_insert _ _) (hg x (.tail _ hx))))
private lemma and_bigOr_distrib {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    {l : List (FormulaCOD sig)} (h : ProvableCODG Γ (.and φ (FormulaCOD.bigOr sig l))) :
    ProvableCODG Γ (FormulaCOD.bigOr sig (l.map fun ψ ↦ .and φ ψ)) := match l with
  | [] => botE (andER h) | [_] => h
  | _ :: _ :: _ => have hc {χ} := andI ((andEL h).mono (Set.subset_insert χ Γ)) (ax (Or.inl rfl))
    orCom (orRpl (orCom (orCom (orRpl (orCom (orRpl (andER h) hc)) hc)))
      (and_bigOr_distrib (ax (Set.mem_insert _ _))))
private lemma eqSeq_mem {Γ : Set (FormulaCOD sig)} {ant : List (Σ w : sig.Dom, sig.Ran w)}
    {p : Σ w : sig.Dom, sig.Ran w} (hp : p ∈ ant)
    (h : ProvableCODG Γ (FormulaCO.eqSeq sig ant).toCOD) :
    ProvableCODG Γ (.eq p.1 p.2) := match ant with
  | [] => (List.not_mem_nil hp).elim | [_] => (List.mem_singleton.mp hp) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hp).elim (· ▸ andEL h) fun hp' ↦ eqSeq_mem hp' (andER h)
private lemma dep_step {y : sig.Dom} : ∀ (ws : List sig.Dom) (Γ : Set (FormulaCOD sig)),
    (∀ w ∈ ws, ProvableCODG Γ (conAtom w)) → (∀ vals ∈ allAntsForVars ws,
      ProvableCODG (insert (FormulaCO.eqSeq sig vals).toCOD Γ) (conAtom y)) →
    ProvableCODG Γ (conAtom y)
  | [], Γ, _, hbr => cut (top Γ) (hbr [] (by simp))
  | u :: us, Γ, hws, hbr => conE .hole u (hws u List.mem_cons_self) fun val ↦ dep_step us _
      (fun w hw ↦ (hws w (.tail _ hw)).mono (Set.subset_insert _ _)) fun r hr ↦
      (hbr (⟨u, val⟩ :: r) (allAntsForVars_cons u us ▸ List.mem_flatMap.mpr ⟨val,
        Finset.mem_toList.mpr (Finset.mem_univ _), List.mem_map.mpr ⟨r, hr, rfl⟩⟩)).subst
        fun _ hδ ↦ (Set.mem_insert_iff.mp hδ).elim (fun h ↦ by
          subst h; cases r
          · exact ax (Or.inr (Or.inl rfl))
          · rw [FormulaCO.eqSeq_cons_cons, FormulaCO.toCOD_and]
            exact andI (ax (Or.inr (Or.inl rfl))) (ax (Or.inl rfl)))
        fun hΓ ↦ ax (Or.inr (Or.inr hΓ))
private lemma derivable_dep_right (xs : List sig.Dom) (y : sig.Dom) :
    ProvableCODG {(FormulaCOD.dep xs y).constancyStar} (FormulaCOD.dep xs y) := by
  let φ := (FormulaCOD.dep xs y).constancyStar; have hc := hasOnlyCon_constancyStar (.dep xs y)
  let T := φ.fullTemplate hc
  refine depI (dep_step xs _ (fun w hw ↦ ax (Or.inr ⟨w, hw, rfl⟩)) fun vals hv ↦
    ((instantiation_2_form T).2 (Γ := {(FormulaCO.eqSeq sig vals).toCOD}) fun f ↦ ?_).mono
      fun _ hm ↦ (Set.mem_insert_iff.mp hm).elim (fun heq ↦ Or.inr (Or.inl (heq ▸
        (FormulaCOD.fullTemplate_erase φ hc).symm ▸ rfl))) Or.inl)
  obtain ⟨z, _, hz⟩ := splitting_prop_bigVvee
    {T.toCO (FormulaCOD.fullTemplate_hasNoDep φ hc) f, FormulaCO.eqSeq sig vals}
    (Finset.univ : Finset (sig.Ran y)).toList (by simp [Finset.univ_nonempty.ne_empty])
    (FormulaCOV.eq y) fun S hS ↦ by
      have hφ : φ.ModelsGCT S := FormulaCOD.fullTemplate_erase φ hc ▸ (instantiation_form T S).mpr
        ⟨f, CODTemplate.toCOD_toCO T _ f ▸ (modelsGCT_toCOD S _).mpr
          ((modelsGCT_toCOV S _).mp (hS _ ⟨_, Or.inl rfl, rfl⟩))⟩
      exact (modelsGCT_conAtom_iff_vvee S y).mp ((modelsGCT_conAtom S y).mpr fun s₁ h1 s₂ h2 ↦
        (FormulaCOD.modelsGCT_dep_iff S xs y).mpr hφ s₁ h1 s₂ h2 fun w hw ↦
          let ⟨_, hx⟩ := mem_allAntsForVars_covers xs hv w hw
          let hv' := (FormulaCO.modelsGCT_eqSeq _ _).mp
            ((modelsGCT_toCOV S _).mp (hS _ ⟨_, Or.inr rfl, rfl⟩))
          (hv' s₁ h1 _ hx).trans (hv' s₂ h2 _ hx).symm)
  exact conI (of_provableCO_subset (fun _ ⟨_, hd, he⟩ ↦ he ▸ hd.elim
    (· ▸ Or.inl (CODTemplate.toCOD_toCO _ _ _)) (· ▸ Or.inr rfl)) ((ProvableCO.completenessGCT _
      _).mp fun S hS ↦ (modelsGCT_toCOV S (.eq y z)).mp
        (hz S fun _ ⟨δ, hδ, heq⟩ ↦ heq ▸ (modelsGCT_toCOV S δ).mpr (hS δ hδ))))
/-- Derivable rules  (i)–(ii) and constancy normal form `φ*`. -/
theorem derivable_rules_cod (xs : List sig.Dom) (y : sig.Dom) :
    (∀ vals, (∀ w ∈ xs, ∃ x : sig.Ran w, ⟨w, x⟩ ∈ vals) →
      ProvableCODG {FormulaCOD.dep xs y, (FormulaCO.eqSeq sig vals).toCOD} (conAtom y)) ∧
    (ProvableCODG {FormulaCOD.dep xs y} (FormulaCOD.bigOr sig ((allAntsForVars xs).map fun vals ↦
        .and (FormulaCO.eqSeq sig vals).toCOD (conAtom y))) ∧
      ProvableCODG {FormulaCOD.bigOr sig ((allAntsForVars xs).map fun vals ↦
        .and (FormulaCO.eqSeq sig vals).toCOD (conAtom y))} (FormulaCOD.dep xs y)) := by
  have h1 {vals} (hcov : ∀ w ∈ xs, ∃ x : sig.Ran w, ⟨w, x⟩ ∈ vals) :
      ProvableCODG {FormulaCOD.dep xs y, (FormulaCO.eqSeq sig vals).toCOD} (conAtom y) :=
    depE (ax (Or.inl rfl)) fun w hw ↦
      let ⟨_, hx⟩ := hcov w hw; conI (eqSeq_mem hx (ax (Or.inr rfl)))
  refine ⟨fun _ ↦ h1, ?_, derivable_dep_right xs y⟩
  have hm := and_bigOr_distrib (andI (ax (rfl : FormulaCOD.dep xs y ∈ {FormulaCOD.dep xs y})) (by
    simpa [toCOD_bigOr, List.map_map, Function.comp_def] using of_provableCO_subset
      (Γ := {FormulaCOD.dep xs y}) (Set.image_empty FormulaCO.toCOD ▸ Set.empty_subset _)
      ((ProvableCO.completenessGCT ∅ _).mp fun T _ ↦ (FormulaCO.modelsGCT_bigOr_map _ _ _).mpr
        ⟨fun i ↦ {st ∈ T | ∀ p ∈ (allAntsForVars xs)[i], st.assign p.1 = p.2}, Set.ext fun st ↦
          ⟨fun h ↦ (Set.mem_iUnion.mp h).elim fun _ hm ↦ hm.1, fun h ↦
            let ⟨_, hv, hag⟩ := exists_mem_allAntsForVars_agree xs st.assign
            let ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hv; Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h,
              he ▸ hag⟩⟩, fun i ↦ (FormulaCO.modelsGCT_eqSeq _ _).mpr fun _ h ↦ h.2⟩)))
  rw [List.map_map] at hm
  refine bigOr_map_mono _ _ _ hm fun vals hv ↦ andI (andER (ax (Or.inl rfl)))
    ((h1 (mem_allAntsForVars_covers xs hv)).subst fun _ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
      (· ▸ andEL (ax (Or.inl rfl))) fun hm ↦ hm ▸ andER (ax (Or.inl rfl)))
theorem cod_constancy_nf (φ : FormulaCOD sig) :
    ProvableCODG {φ} φ.constancyStar ∧ ProvableCODG {φ.constancyStar} φ := by induction φ with
  | eq | neg => exact ⟨ax rfl, ax rfl⟩ | dep xs y => exact (derivable_rules_cod xs y).2
  | and _ _ ih1 ih2 => exact ⟨equiv_and ih1.1 ih2.1, equiv_and ih1.2 ih2.2⟩
  | or _ _ ih1 ih2 => exact ⟨equiv_or ih1.1 ih2.1, equiv_or ih1.2 ih2.2⟩
  | cf _ _ ih => exact ⟨cfRplC (ax rfl) ih.1, cfRplC (ax rfl) ih.2⟩

/-! ### Instantiation Property and Completeness (`TEOCOMPCODG`) -/
/-- Corollaries `instantiation_nf_sem`, `instantiation_prop`, and `completenessGCT`. -/
theorem instantiation_nf_sem (φ : FormulaCOD sig) (S : GenCausalTeam sig) :
    φ.ModelsGCT S ↔
      ∃ f : ∀ i : Fin φ.constancyStar.fullHoleList.length, sig.Ran φ.constancyStar.fullHoleList[i],
        ((φ.constancyStar.fullTemplate (hasOnlyCon_constancyStar φ)).toCO
          (FormulaCOD.fullTemplate_hasNoDep _ _) f).ModelsGCT S := by
  rw [show φ.ModelsGCT S ↔ φ.constancyStar.ModelsGCT S from ⟨fun h ↦ (cod_constancy_nf φ).1.soundGCT
    S (by simpa), fun h ↦ (cod_constancy_nf φ).2.soundGCT S (by simpa)⟩]
  conv_lhs => rw [← FormulaCOD.fullTemplate_erase _ (hasOnlyCon_constancyStar φ)]
  exact (instantiation_form _ S).trans (exists_congr fun _ ↦ by
    rw [← CODTemplate.toCOD_toCO, modelsGCT_toCOD])
theorem instantiation_prop (Δ : Set (FormulaCO sig)) (φ : FormulaCOD sig) :
    (∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → φ.ModelsGCT T) ↔
      ∃ f : ∀ i : Fin φ.constancyStar.fullHoleList.length,
        sig.Ran φ.constancyStar.fullHoleList[i], FormulaCO.SemEntailsGCT Δ
          ((φ.constancyStar.fullTemplate (hasOnlyCon_constancyStar φ)).toCO
            (FormulaCOD.fullTemplate_hasNoDep _ _) f) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ T hΔ ↦ (instantiation_nf_sem φ T).mpr ⟨f, hf T hΔ⟩⟩
  let g f := ((φ.constancyStar.fullTemplate (hasOnlyCon_constancyStar φ)).toCO
    (FormulaCOD.fullTemplate_hasNoDep _ _) f).toCOV
  obtain ⟨f, -, hf⟩ := splitting_prop_bigVvee Δ (Finset.univ : Finset _).toList
    (by simp [Finset.univ_nonempty.ne_empty]) g fun T hΔ ↦
    (FormulaCOV.modelsGCT_bigVvee_of_ne_nil T (by simp [Finset.univ_nonempty.ne_empty])).mpr <|
      let ⟨f, hf⟩ := (instantiation_nf_sem φ T).mp (h T fun δ hδ ↦
        (modelsGCT_toCOV T δ).mp (hΔ δ.toCOV ⟨δ, hδ, rfl⟩))
      ⟨g f, by simp [g], (modelsGCT_toCOV T _).mpr hf⟩
  exact ⟨f, fun T hΔ ↦ (modelsGCT_toCOV T _).mp
    (hf T fun _ ⟨δ, hδ, heq⟩ ↦ heq ▸ (modelsGCT_toCOV T δ).mpr (hΔ δ hδ))⟩
theorem ProvableCODG.completenessGCT (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    FormulaCOD.SemEntailsGCT Γ ψ ↔ ProvableCODG Γ ψ := by
  refine ⟨fun hsem ↦ ?_, soundGCT⟩
  classical
  let unsat := (Finset.univ : Finset (GenCausalTeam sig)).filter fun T ↦ ∃ γ ∈ Γ, ¬ γ.ModelsGCT T
  choose witness hwin hwnot using fun T : {T // T ∈ unsat} ↦ (Finset.mem_filter.mp T.2).2
  let φ := FormulaCOD.bigAnd sig (Finset.univ.image witness).toList
  have hφsem T (hT : φ.ModelsGCT T) : ψ.ModelsGCT T := hsem T (by_contra fun hn ↦ hwnot ⟨T,
    Finset.mem_filter.mpr ⟨Finset.mem_univ T, not_forall.mp hn |>.imp fun _ ↦ not_imp.mp⟩⟩
    ((modelsGCT_bigAnd T _).mp hT _ (by simp)))
  let Tφ := φ.constancyStar.fullTemplate (hasOnlyCon_constancyStar φ)
  have hφstar : ProvableCODG {φ.constancyStar} ψ := by
    simpa [Tφ, FormulaCOD.fullTemplate_erase] using (instantiation_2_form Tφ).2 (Γ := ∅) fun f ↦ by
      obtain ⟨g, hg⟩ := (instantiation_prop {Tφ.toCO (FormulaCOD.fullTemplate_hasNoDep _ _) f} ψ).mp
        fun T hT ↦ hφsem T ((instantiation_nf_sem φ T).mpr ⟨f, hT _ rfl⟩)
      have hc := of_provableCO ((ProvableCO.completenessGCT _ _).mp hg)
      rw [Set.image_singleton, CODTemplate.toCOD_toCO, CODTemplate.toCOD_toCO] at hc
      exact mono_sub ((cod_constancy_nf ψ).2.cut₁ (FormulaCOD.fullTemplate_erase ψ.constancyStar
        (hasOnlyCon_constancyStar ψ) ▸ ((instantiation_2_form _).1 g).cut₁ hc))
  exact (hφstar.cut₁ (cod_constancy_nf φ).1).cut₁ (bigAnd_iff.mpr fun γ hγ ↦ ax
    (let ⟨T, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (Finset.mem_toList.mp hγ))
     heq ▸ hwin T))
end Papers.arxiv_2201_08750
