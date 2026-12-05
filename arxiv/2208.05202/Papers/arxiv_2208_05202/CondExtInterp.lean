module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_05202.Completeness

/-!
# Interpolation for Extended Conditional Logics (`CKID`, `CKCEM`, `CKCEMID`)

Modal uniform Lyndon interpolation (`HasMULIP`) for $\mathbf{GCKID}$ (Section 4.1.7) and modal
uniform interpolation (`HasMUIP`) for $\mathbf{GCKCEM}$ and $\mathbf{GCKCEMID}$ (Section 4.2) of
Akbar Tabatabai, Iemhoff, and Jalali (arXiv:2208.05202), together with sequent and logic
interpolation consequences (`HasSeqULIP`, `HasULIP`, `HasSeqUIP`, `HasUIP`, `HasLIP`, `HasCIP`),
proved under standard Lean axioms.

## Main declarations

- Section 4.1.7 ($\mathsf{CKID}$): `hasMULIP_GCKID`, `hasSeqULIP_GCKID`, `hasULIP_cond_CKID`,
  `hasUIP_cond_CKID`, `hasLIP_cond_CKID`, `hasCIP_cond_CKID`.
- Section 4.2 ($\mathsf{CKCEM}$ and $\mathsf{CKCEMID}$): `hasMUIP_GCKCEM`, `hasMUIP_GCKCEMID`,
  `hasSeqUIP_GCKCEM`, `hasSeqUIP_GCKCEMID`, `hasUIP_cond_CKCEM`, `hasUIP_cond_CKCEMID`,
  `hasCIP_cond_CKCEM`, `hasCIP_cond_CKCEMID`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 4.1.7 (lines 1328–1350): $\mathbf{GCKID}$ has MULIP, hence $\mathsf{CKID}$ has ULIP,
  UIP, LIP, and CIP.
- Section 4.2 (lines 1351–1385): $\mathbf{GCKCEM}$ and $\mathbf{GCKCEMID}$ have MUIP, hence
  $\mathsf{CKCEM}$ and $\mathsf{CKCEMID}$ have UIP and CIP.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Private Sequent and Conditional Decomposition Helpers -/

section Helpers

private lemma comp_singleton_left {α : Type u} {k : LogicKind} (S : Sequent α k) (F : Form α k) :
    S.comp ⟨{F}, 0⟩ = ⟨F ::ₘ S.antecedent, S.succedent⟩ :=
  Sequent.ext (by simp only [Sequent.comp_antecedent]; rw [add_comm, Multiset.singleton_add])
    (by simp)

private lemma comp_singleton_right {α : Type u} {k : LogicKind} (T : Sequent α k)
    (F : Form α k) : T.comp ⟨0, {F}⟩ = ⟨T.antecedent, F ::ₘ T.succedent⟩ :=
  Sequent.ext (by simp)
    (by simp only [Sequent.comp_succedent]; rw [add_comm, Multiset.singleton_add])

private def condFst {α : Type u} : Form α .conditional → Form α .conditional
  | .cond φ _ => φ
  | _ => .bot

private def condSnd {α : Type u} : Form α .conditional → Form α .conditional
  | .cond _ ψ => ψ
  | _ => .bot

private def uncond {α : Type u} (ξ : Form α .conditional) :
    Form α .conditional × Form α .conditional :=
  (condFst ξ, condSnd ξ)

private def mkCond {α : Type u} (p : Form α .conditional × Form α .conditional) :
    Form α .conditional :=
  p.1.cond p.2

@[simp] private lemma condFst_cond {α : Type u} (φ ψ : Form α .conditional) :
    condFst (φ.cond ψ) = φ := rfl

@[simp] private lemma condSnd_cond {α : Type u} (φ ψ : Form α .conditional) :
    condSnd (φ.cond ψ) = ψ := rfl

@[simp] private lemma uncond_cond {α : Type u} (φ ψ : Form α .conditional) :
    uncond (φ.cond ψ) = (φ, ψ) := rfl

@[simp] private lemma mkCond_eq {α : Type u} (p : Form α .conditional × Form α .conditional) :
    mkCond p = p.1.cond p.2 := rfl

private lemma weight_condFst_lt {α : Type u} {ξ φ ψ : Form α .conditional} (h : ξ = φ.cond ψ) :
    (condFst ξ).weight < ξ.weight := by
  subst h; simp only [condFst_cond, Form.weight_cond]; have := Form.one_le_weight ψ; omega

private lemma weight_condSnd_le {α : Type u} (ξ : Form α .conditional) :
    (condSnd ξ).weight ≤ ξ.weight := by
  cases ξ <;> simp [condSnd]; omega

private lemma weight_condSnd_lt {α : Type u} {ξ φ ψ : Form α .conditional} (h : ξ = φ.cond ψ) :
    (condSnd ξ).weight < ξ.weight := by
  subst h; simp only [condSnd_cond, Form.weight_cond]; have := Form.one_le_weight φ; omega

private lemma multiset_map_condSnd_weight_le {α : Type u}
    (s : Multiset (Form α .conditional)) :
    ((s.map condSnd).map Form.weight).sum ≤ (s.map Form.weight).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (weight_condSnd_le x) ih

private lemma multiset_map_condSnd_weight_lt {α : Type u}
    {s : Multiset (Form α .conditional)} {ξ₀ φ₀ ψ₀ : Form α .conditional}
    (hmem : ξ₀ ∈ s) (hcond : ξ₀ = φ₀.cond ψ₀) :
    ((s.map condSnd).map Form.weight).sum < (s.map Form.weight).sum := by
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hmem
  simp only [Multiset.map_cons, Multiset.sum_cons]
  exact Nat.add_lt_add_of_lt_of_le (weight_condSnd_lt hcond) (multiset_map_condSnd_weight_le s')

private lemma weight_singleton_ant_lt {α : Type u} {S : Sequent α .conditional}
    {φ₀ ψ₀ : Form α .conditional} (hmem : φ₀.cond ψ₀ ∈ S.succedent) :
    (⟨{φ₀}, 0⟩ : Sequent α .conditional).weight < S.weight := by
  obtain ⟨Δ', hΔ'⟩ := Multiset.exists_cons_of_mem hmem
  have hw := weight_condFst_lt (ξ := φ₀.cond ψ₀) rfl
  simp only [condFst_cond, Sequent.weight_def, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_zero, Multiset.sum_zero, add_zero, hΔ', Multiset.map_cons,
    Multiset.sum_cons, Form.weight_cond] at hw ⊢; omega

private lemma weight_singleton_suc_lt {α : Type u} {S : Sequent α .conditional}
    {r₀ φ ψ : Form α .conditional} (hmem : r₀ ∈ S.antecedent + S.succedent)
    (heq : r₀ = φ.cond ψ) :
    (⟨0, {condFst r₀}⟩ : Sequent α .conditional).weight < S.weight := by
  have hw := weight_condFst_lt heq
  rcases Multiset.mem_add.mp hmem with hr | hr <;>
    obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hr <;>
    simp only [Sequent.weight_def, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
      Multiset.sum_singleton, zero_add, hs', Multiset.map_cons, Multiset.sum_cons] <;> omega

private lemma weight_cons_condSnd_lt {α : Type u} {S : Sequent α .conditional}
    {φ₀ ψ₀ : Form α .conditional} (hSsuc : S.succedent = {φ₀.cond ψ₀}) :
    (⟨φ₀ ::ₘ S.antecedent.map condSnd, {ψ₀}⟩ : Sequent α .conditional).weight < S.weight := by
  have hle := multiset_map_condSnd_weight_le S.antecedent
  simp only [Sequent.weight_def, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, hSsuc, Form.weight_cond]; omega

private lemma weight_map_condSnd_lt {α : Type u} {S : Sequent α .conditional}
    {ξ₀ φ₀ ψ₀ : Form α .conditional} (hmem : ξ₀ ∈ S.antecedent + S.succedent)
    (heq : ξ₀ = φ₀.cond ψ₀) :
    (⟨S.antecedent.map condSnd, S.succedent.map condSnd⟩ : Sequent α .conditional).weight <
      S.weight := by
  simp only [Sequent.weight_def]
  exact (Multiset.mem_add.mp hmem).elim
    (fun hA ↦ Nat.add_lt_add_of_lt_of_le (multiset_map_condSnd_weight_lt hA heq)
      (multiset_map_condSnd_weight_le _))
    (fun hS ↦ Nat.add_lt_add_of_le_of_lt (multiset_map_condSnd_weight_le _)
      (multiset_map_condSnd_weight_lt hS heq))

private lemma polVars_condFst_subset {α : Type u} {ξ φ ψ : Form α .conditional}
    (h : ξ = φ.cond ψ) (d : Polarity) : (condFst ξ).polVars d ⊆ ξ.polVars d.dual := by
  subst h; intro a ha; simp only [Form.polVars_cond, Polarity.dual_dual, Set.mem_union]
  exact Or.inl ha

private lemma polVars_condSnd_subset {α : Type u} {ξ φ ψ : Form α .conditional}
    (h : ξ = φ.cond ψ) (d : Polarity) : (condSnd ξ).polVars d ⊆ ξ.polVars d := by
  subst h; intro a ha; simp only [Form.polVars_cond, Set.mem_union]; exact Or.inr ha

private lemma polFree_condFst_of_cond {α : Type u} {ξ φ ψ : Form α .conditional}
    {pol : Polarity} {p : α} (h : ξ = φ.cond ψ) (hf : ξ.PolFree pol p) :
    (condFst ξ).PolFree pol.dual p := by subst h; exact ((Form.polFree_cond_iff).mp hf).1

private lemma polFree_condSnd_of_cond {α : Type u} {ξ φ ψ : Form α .conditional}
    {pol : Polarity} {p : α} (h : ξ = φ.cond ψ) (hf : ξ.PolFree pol p) :
    (condSnd ξ).PolFree pol p := by subst h; exact ((Form.polFree_cond_iff).mp hf).2

private lemma varFree_condFst_of_cond {α : Type u} {ξ φ ψ : Form α .conditional} {p : α}
    (h : ξ = φ.cond ψ) (hf : ξ.VarFree p) : (condFst ξ).VarFree p := by
  subst h; exact ((Form.varFree_cond_iff).mp hf).1

private lemma varFree_condSnd_of_cond {α : Type u} {ξ φ ψ : Form α .conditional} {p : α}
    (h : ξ = φ.cond ψ) (hf : ξ.VarFree p) : (condSnd ξ).VarFree p := by
  subst h; exact ((Form.varFree_cond_iff).mp hf).2

private lemma multiset_ofList_cons {β : Type u} (x : β) (l : List β) :
    Multiset.ofList (x :: l) = x ::ₘ Multiset.ofList l := rfl

private lemma multiset_ofList_map_uncond_mkCond {α : Type u}
    {s : Multiset (Form α .conditional)}
    (hs : ∀ ξ ∈ s, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) :
    Multiset.ofList ((s.toList.map uncond).map mkCond) = s := by
  have hmap : (s.toList.map uncond).map mkCond = s.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id s.toList]
    refine List.map_congr_left fun ξ hξ ↦ ?_
    obtain ⟨φ, ψ, rfl⟩ := hs ξ (Multiset.mem_toList.mp hξ); rfl
  rw [hmap, Multiset.coe_toList]

private lemma multiset_ofList_map_uncond_cond {α : Type u}
    {s : Multiset (Form α .conditional)}
    (hs : ∀ ξ ∈ s, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) :
    Multiset.ofList ((s.toList.map uncond).map (fun p ↦ p.1.cond p.2)) = s :=
  multiset_ofList_map_uncond_mkCond hs

private lemma multiset_ofList_map_uncond_snd {α : Type u} (s : Multiset (Form α .conditional)) :
    Multiset.ofList ((s.toList.map uncond).map Prod.snd) = s.map condSnd := by
  rw [List.map_map]; change Multiset.ofList (s.toList.map condSnd) = s.map condSnd
  rw [← Multiset.map_coe, Multiset.coe_toList]

private lemma multiset_add_eq_zero {β : Type u} {s t : Multiset β} (h : s + t = 0) :
    s = 0 ∧ t = 0 := by
  have hc := congrArg Multiset.card h; rw [Multiset.card_add, Multiset.card_zero] at hc
  exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩

private lemma multiset_ofList_map_mkCond_snd {α : Type u}
    (l : List (Form α .conditional × Form α .conditional)) :
    Multiset.ofList (l.map Prod.snd) = (Multiset.ofList (l.map mkCond)).map condSnd := by
  rw [Multiset.map_coe, List.map_map]; rfl

private lemma comp_condSnd_add {α : Type u} {s t : Multiset (Form α .conditional)}
    {l : List (Form α .conditional × Form α .conditional)}
    (hEq : s + t = Multiset.ofList (l.map mkCond)) :
    s.map condSnd + t.map condSnd = Multiset.ofList (l.map Prod.snd) := by
  rw [← Multiset.map_add, hEq, ← multiset_ofList_map_mkCond_snd]

private lemma mem_cond_of_le_map_mkCond {α : Type u}
    {s : Multiset (Form α .conditional)} {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond)) {ξ : Form α .conditional} (hξ : ξ ∈ s) :
    ∃ p ∈ l, p.1.cond p.2 = ξ := by
  have hm := Multiset.mem_coe.mp (Multiset.mem_of_le hle hξ); rwa [List.mem_map] at hm

private lemma mem_uncond_of_le_map_mkCond {α : Type u}
    {s : Multiset (Form α .conditional)} {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond))
    {q : Form α .conditional × Form α .conditional} (hq : q ∈ s.toList.map uncond) : q ∈ l := by
  rw [List.mem_map] at hq; obtain ⟨ξ, hξ, rfl⟩ := hq
  obtain ⟨p, hp, rfl⟩ := mem_cond_of_le_map_mkCond hle (Multiset.mem_toList.mp hξ); simpa using hp

private lemma cond_of_le_map_mkCond {α : Type u}
    {s : Multiset (Form α .conditional)} {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond)) :
    ∀ ξ ∈ s, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ := fun _ hξ ↦
  let ⟨p, _, hp⟩ := mem_cond_of_le_map_mkCond hle hξ; ⟨p.1, p.2, hp.symm⟩

private lemma multiset_add_eq_singleton_iff {β : Type u} {s t : Multiset β} {x : β} :
    s + t = {x} ↔ (s = {x} ∧ t = 0) ∨ (s = 0 ∧ t = {x}) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  have hc : s.card + t.card = 1 := by simpa using congrArg Multiset.card h
  rcases (by omega : t.card = 0 ∨ s.card = 0) with ht | hs
  · have ht0 := Multiset.card_eq_zero.mp ht; exact Or.inl ⟨by simpa [ht0] using h, ht0⟩
  · have hs0 := Multiset.card_eq_zero.mp hs; exact Or.inr ⟨hs0, by simpa [hs0] using h⟩

private lemma multiset_add_eq_cons_not_mem {β : Type u} {s t Δ : Multiset β} {x : β}
    (h : s + t = x ::ₘ Δ) (hnt : x ∉ t) : ∃ s', s = x ::ₘ s' ∧ s' + t = Δ := by
  have hx : x ∈ s := (Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x Δ)).resolve_right hnt
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.cons_add] at h; exact ⟨s', rfl, (Multiset.cons_inj_right x).mp h⟩

private lemma polVars_map_condSnd_subset {α : Type u} {s t : Multiset (Form α .conditional)}
    (hs : ∀ ξ ∈ s, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ)
    (ht : ∀ ξ ∈ t, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) (d : Polarity) :
    (⟨s.map condSnd, t.map condSnd⟩ : Sequent α .conditional).polVars d ⊆
      (⟨s, t⟩ : Sequent α .conditional).polVars d := fun _ ha ↦ by
  rw [Sequent.mem_polVars_iff] at ha ⊢
  rcases ha with ⟨ψ, hψ, haψ⟩ | ⟨ψ, hψ, haψ⟩ <;> rw [Multiset.mem_map] at hψ <;>
    obtain ⟨ξ, hξ, rfl⟩ := hψ
  · obtain ⟨_, _, hξeq⟩ := hs ξ hξ; exact Or.inl ⟨ξ, hξ, polVars_condSnd_subset hξeq d.dual haψ⟩
  · obtain ⟨_, _, hξeq⟩ := ht ξ hξ; exact Or.inr ⟨ξ, hξ, polVars_condSnd_subset hξeq d haψ⟩

private lemma vars_map_condSnd_subset {α : Type u} {s t : Multiset (Form α .conditional)}
    (hs : ∀ ξ ∈ s, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ)
    (ht : ∀ ξ ∈ t, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) :
    (⟨s.map condSnd, t.map condSnd⟩ : Sequent α .conditional).vars ⊆
      (⟨s, t⟩ : Sequent α .conditional).vars := fun _ ha ↦ by
  simp only [Sequent.vars_def, Sequent.posVars_def, Sequent.negVars_def, Set.mem_union] at ha ⊢
  exact ha.imp (fun h ↦ polVars_map_condSnd_subset hs ht .pos h)
    (fun h ↦ polVars_map_condSnd_subset hs ht .neg h)

private lemma vars_ant_condFst_subset {α : Type u} {S : Sequent α .conditional}
    {φ₀ ψ₀ : Form α .conditional} (hmem : φ₀.cond ψ₀ ∈ S.succedent) :
    (⟨{φ₀}, 0⟩ : Sequent α .conditional).vars ⊆ S.vars := fun _ ha ↦ by
  simp only [Sequent.vars_def, Sequent.posVars_def, Sequent.negVars_def,
    Sequent.mem_polVars_iff, Set.mem_union, Multiset.notMem_zero, false_and, exists_false,
    or_false, Multiset.mem_singleton, exists_eq_left] at ha ⊢
  rcases ha with h | h
  · exact Or.inl (Or.inr ⟨_, hmem, polVars_condFst_subset (ξ := φ₀.cond ψ₀) rfl .neg h⟩)
  · exact Or.inr (Or.inr ⟨_, hmem, polVars_condFst_subset (ξ := φ₀.cond ψ₀) rfl .pos h⟩)

private lemma vars_suc_condFst_subset {α : Type u} {S : Sequent α .conditional}
    {r₀ φ_r ψ_r : Form α .conditional}
    (hmem : r₀ ∈ S.antecedent + S.succedent) (heq : r₀ = φ_r.cond ψ_r) :
    (⟨0, {condFst r₀}⟩ : Sequent α .conditional).vars ⊆ S.vars := fun _ ha ↦ by
  simp only [Sequent.vars_def, Sequent.posVars_def, Sequent.negVars_def,
    Sequent.mem_polVars_iff, Set.mem_union, Multiset.notMem_zero, false_and, exists_false,
    false_or, Multiset.mem_singleton, exists_eq_left] at ha ⊢
  rcases ha with h | h <;> rcases Multiset.mem_add.mp hmem with hrA | hrS
  · exact Or.inl (Or.inl ⟨r₀, hrA, polVars_condFst_subset heq .pos h⟩)
  · exact Or.inr (Or.inr ⟨r₀, hrS, polVars_condFst_subset heq .pos h⟩)
  · exact Or.inr (Or.inl ⟨r₀, hrA, polVars_condFst_subset heq .neg h⟩)
  · exact Or.inl (Or.inr ⟨r₀, hrS, polVars_condFst_subset heq .neg h⟩)

private lemma polFree_map_condSnd {α : Type u} {pol : Polarity} {p : α}
    {s : Multiset (Form α .conditional)} {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond)) (hs : ∀ ξ ∈ s, ξ.PolFree pol p) :
    ∀ ψ ∈ s.map condSnd, ψ.PolFree pol p := fun _ hψ ↦ by
  rw [Multiset.mem_map] at hψ; obtain ⟨ξ, hξ, rfl⟩ := hψ
  obtain ⟨_, _, hq⟩ := mem_cond_of_le_map_mkCond hle hξ
  exact polFree_condSnd_of_cond hq.symm (hs ξ hξ)

private lemma varFree_map_condSnd {α : Type u} {p : α}
    {s : Multiset (Form α .conditional)} {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond)) (hs : ∀ ξ ∈ s, ξ.VarFree p) :
    ∀ ψ ∈ s.map condSnd, ψ.VarFree p := fun _ hψ ↦ by
  rw [Multiset.mem_map] at hψ; obtain ⟨ξ, hξ, rfl⟩ := hψ
  obtain ⟨_, _, hq⟩ := mem_cond_of_le_map_mkCond hle hξ
  exact varFree_condSnd_of_cond hq.symm (hs ξ hξ)

private lemma equiv_trans {α : Type u} {G : SequentSystem .conditional}
    {a b c : Form α .conditional}
    (hab : SequentProves G ⟨{a}, {b}⟩ ∧ SequentProves G ⟨{b}, {a}⟩)
    (hbc : SequentProves G ⟨{b}, {c}⟩ ∧ SequentProves G ⟨{c}, {b}⟩) :
    SequentProves G ⟨{a}, {c}⟩ ∧ SequentProves G ⟨{c}, {a}⟩ :=
  ⟨SequentProves.cut_singleton hab.1 hbc.1, SequentProves.cut_singleton hbc.2 hab.2⟩

private lemma forall_uncond_self {α : Type u} {G : SequentSystem .conditional}
    {s : Multiset (Form α .conditional)}
    {l : List (Form α .conditional × Form α .conditional)} {φ₀ : Form α .conditional}
    (hle : s ≤ Multiset.ofList (l.map mkCond))
    (hEq : ∀ p ∈ l, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩) :
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{φ₀}, {q.1}⟩) ∧
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{q.1}, {φ₀}⟩) :=
  ⟨fun q hq ↦ (hEq q (mem_uncond_of_le_map_mkCond hle hq)).1,
   fun q hq ↦ (hEq q (mem_uncond_of_le_map_mkCond hle hq)).2⟩

private lemma forall_uncond_trans {α : Type u} {G : SequentSystem .conditional}
    {s : Multiset (Form α .conditional)}
    {l : List (Form α .conditional × Form α .conditional)} {φ₀ χ : Form α .conditional}
    (hχ : SequentProves G ⟨{χ}, {φ₀}⟩ ∧ SequentProves G ⟨{φ₀}, {χ}⟩)
    (hle : s ≤ Multiset.ofList (l.map mkCond))
    (hEq : ∀ p ∈ l, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩) :
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{χ}, {q.1}⟩) ∧
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{q.1}, {χ}⟩) :=
  ⟨fun q hq ↦ (equiv_trans hχ (hEq q (mem_uncond_of_le_map_mkCond hle hq))).1,
   fun q hq ↦ (equiv_trans hχ (hEq q (mem_uncond_of_le_map_mkCond hle hq))).2⟩

private lemma forall_uncond_of_equiv {α : Type u} {G : SequentSystem .conditional}
    {s : Multiset (Form α .conditional)} {φ₀ : Form α .conditional}
    (h : ∀ ξ ∈ s, SequentProves G ⟨{φ₀}, {condFst ξ}⟩ ∧ SequentProves G ⟨{condFst ξ}, {φ₀}⟩) :
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{φ₀}, {q.1}⟩) ∧
    (∀ q ∈ s.toList.map uncond, SequentProves G ⟨{q.1}, {φ₀}⟩) :=
  ⟨fun _ hq ↦ let ⟨ξ, hξ, heq⟩ := List.mem_map.mp hq; heq ▸ (h ξ (Multiset.mem_toList.mp hξ)).1,
   fun _ hq ↦ let ⟨ξ, hξ, heq⟩ := List.mem_map.mp hq; heq ▸ (h ξ (Multiset.mem_toList.mp hξ)).2⟩

end Helpers

/-! ### Section 4.1.7: Conditional Logic $\mathsf{CKID}$ -/

section CondCKID

private lemma invert_ruleCKID {α : Type u} {Sq : Sequent α .conditional}
    (d : SequentDeriv .GCKID Sq) (hd : d.isModalOrCondLast = true) :
    ∃ (l : List (Form α .conditional × Form α .conditional)) (φ₀ ψ₀ : Form α .conditional),
      Sq.antecedent = Multiset.ofList (l.map mkCond) ∧
      Sq.succedent = {φ₀.cond ψ₀} ∧
      (∀ p ∈ l, SequentProves .GCKID ⟨{φ₀}, {p.1}⟩ ∧ SequentProves .GCKID ⟨{p.1}, {φ₀}⟩) ∧
      SequentProves .GCKID ⟨φ₀ ::ₘ Multiset.ofList (l.map Prod.snd), {ψ₀}⟩ := by
  rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
    SequentDeriv.isG3WRuleLast_def] at hd
  cases d with
  | ruleCKID _ l φ₀ ψ₀ ds₁ ds₂ d₃ =>
    exact ⟨l, φ₀, ψ₀, rfl, rfl, fun p hp ↦ ⟨⟨ds₁ p hp⟩, ⟨ds₂ p hp⟩⟩, ⟨d₃⟩⟩
  | ruleCE h _ _ _ _ _ _ _ _ | ruleCM h _ _ _ _ _ _ _ | ruleCMC h _ _ _ _ _ _ _
  | ruleCN h _ _ _ | ruleCKCEM h _ _ _ _ _ _ _ _ _ | ruleCKCEMID h _ _ _ _ _ _ _ _ _ => cases h
  | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd

/-- $\mathbf{GCKID}$ has the modal uniform Lyndon interpolation property (Section 4.1.7). -/
theorem hasMULIP_GCKID {α : Type u} : HasMULIP (α := α) .GCKID := by
  classical
  rw [hasMULIP_iff]; intro S p pol
  by_cases hLow : LowerSeqULIP .GCKID S p pol
  swap; · exact ⟨.bot, fun h ↦ absurd h hLow⟩
  rw [lowerSeqULIP_iff] at hLow
  by_cases hProv : SequentProves .GCKID S
  · refine ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_iff.mpr ⟨Form.polFree_top pol p,
      fun _ _ ha ↦ False.elim (by simp at ha), SequentProves.weaken hProv ⟨{Form.top}, 0⟩,
      fun T _ _ ↦ comp_singleton_right T Form.top ▸ SequentProves.top_right _ _⟩⟩
  by_cases hC1 : S.succedent = 0 ∧ S.antecedent ≠ 0 ∧
      (∀ ξ ∈ S.antecedent, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) ∧
      ∃ (χ apS' : Form α .conditional),
        IsSeqULIPFor .GCKID ⟨S.antecedent.map condSnd, 0⟩ p pol apS' ∧
        χ.PolFree pol p ∧ (∀ d, χ.polVars d ⊆ S.polVars d) ∧
        ∀ ξ ∈ S.antecedent,
          SequentProves .GCKID ⟨{condFst ξ}, {χ}⟩ ∧
          SequentProves .GCKID ⟨{χ}, {condFst ξ}⟩
  · obtain ⟨hSsuc, hSant_ne, hSant_cond, χ, apS', hapS', hχFree, hχVars, hχEquiv⟩ := hC1
    obtain ⟨hapFree, hapVars, hapI, hapII⟩ := isSeqULIPFor_iff.mp hapS'
    let S' : Sequent α .conditional := ⟨S.antecedent.map condSnd, 0⟩
    refine ⟨(χ.cond apS'.neg).neg, fun _ ↦ isSeqULIPRuleFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [Form.polFree_neg_iff, Form.polFree_cond_iff, Polarity.dual_dual]
      exact ⟨hχFree, hapFree⟩
    · intro d a ha
      simp only [Form.polVars_neg_form, Form.polVars_cond, Polarity.dual_dual,
        Set.mem_union] at ha
      rcases ha with ha | ha
      · exact hχVars d ha
      · have hm := polVars_map_condSnd_subset hSant_cond
          (fun _ h ↦ False.elim (Multiset.notMem_zero _ h)) d (hapVars d ha)
        exact (Sequent.ext rfl hSsuc.symm : ⟨S.antecedent, 0⟩ = S) ▸ hm
    · rw [comp_singleton_left]
      refine SequentProves.neg_left ?_
      have hapNeg : SequentProves .GCKID ⟨S'.antecedent, {apS'.neg}⟩ :=
        SequentProves.neg_right (by rwa [← comp_singleton_left])
      have hSide := forall_uncond_of_equiv fun ξ hξ ↦ (hχEquiv ξ hξ).symm
      have hconcl := SequentProves.ruleCKID (G := .GCKID) rfl
        (S.antecedent.toList.map uncond) (φ₀ := χ) (ψ₀ := apS'.neg) hSide.1 hSide.2
        (by simpa only [multiset_ofList_map_uncond_snd] using
          SequentProves.weaken_cons_left χ hapNeg)
      simpa only [hSsuc, Multiset.cons_zero,
        multiset_ofList_map_uncond_cond hSant_cond] using hconcl
    · intro T hT ⟨d, hdMod⟩
      rw [Sequent.polFree_iff, Polarity.dual_dual] at hT
      obtain ⟨l, φ₀, ψ₀, hAntEq, hSucEq, hEqs, hd₃⟩ := invert_ruleCKID d hdMod
      rw [Sequent.comp_antecedent] at hAntEq
      rw [Sequent.comp_succedent, hSsuc, zero_add] at hSucEq
      have hTle := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
      have hSle := hAntEq ▸ Multiset.le_add_right S.antecedent T.antecedent
      have hcond := (Form.polFree_cond_iff).mp (hT.2 (φ₀.cond ψ₀) (by simp [hSucEq]))
      have hφ₀Free : φ₀.PolFree pol p := by simpa [Polarity.dual_dual] using hcond.1
      obtain ⟨ξ₀, hξ₀⟩ := Multiset.exists_mem_of_ne_zero hSant_ne
      obtain ⟨p₀, hp₀, hp₀eq⟩ := mem_cond_of_le_map_mkCond hSle hξ₀
      have hφ₀χEq := equiv_trans (by simpa [← hp₀eq] using hEqs p₀ hp₀) (hχEquiv ξ₀ hξ₀)
      let U : Sequent α .conditional := ⟨φ₀ ::ₘ T.antecedent.map condSnd, {ψ₀}⟩
      have hUFree : U.PolFree pol.dual p := by
        rw [Sequent.polFree_iff, Polarity.dual_dual]
        exact ⟨fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim (· ▸ hφ₀Free)
            (polFree_map_condSnd hTle hT.1 ψ),
          fun ψ hψ ↦ (Multiset.mem_singleton.mp hψ) ▸ hcond.2⟩
      have hSeq : S'.comp U = ⟨φ₀ ::ₘ Multiset.ofList (l.map Prod.snd), {ψ₀}⟩ := Sequent.ext
        (by dsimp only [S', U]; rw [Sequent.comp_antecedent, Multiset.add_cons,
          comp_condSnd_add hAntEq]) rfl
      have hUap := hapII U hUFree (hSeq ▸ hd₃)
      rw [comp_singleton_right] at hUap
      have hUapNeg : SequentProves .GCKID ⟨φ₀ ::ₘ apS'.neg ::ₘ T.antecedent.map condSnd, {ψ₀}⟩ :=
        Multiset.cons_swap apS'.neg φ₀ _ ▸ SequentProves.neg_left
          (by simpa [Multiset.cons_swap] using hUap)
      rw [comp_singleton_right, hSucEq]
      refine SequentProves.neg_right ?_
      have hTail := forall_uncond_self hTle hEqs
      have hconcl := SequentProves.ruleCKID (G := .GCKID) rfl
        ((χ, apS'.neg) :: T.antecedent.toList.map uncond) (φ₀ := φ₀) (ψ₀ := ψ₀)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.1, hTail.1⟩)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.2, hTail.2⟩)
        (by simpa only [List.map_cons, multiset_ofList_cons,
          multiset_ofList_map_uncond_snd] using hUapNeg)
      simpa only [List.map_cons, multiset_ofList_cons,
        multiset_ofList_map_uncond_cond (cond_of_le_map_mkCond hTle)] using hconcl
  by_cases hC2 : ∃ φ₀ ψ₀ : Form α .conditional,
      S.succedent = {φ₀.cond ψ₀} ∧
      (∀ ξ ∈ S.antecedent, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) ∧
      ∃ apT'' apS'' : Form α .conditional,
        IsSeqULIPFor .GCKID ⟨{φ₀}, 0⟩ p pol apT'' ∧
        IsSeqULIPFor .GCKID ⟨φ₀ ::ₘ S.antecedent.map condSnd, {ψ₀}⟩ p pol apS'' ∧
        SequentProves .GCKID ⟨{φ₀}, {apT''.neg}⟩ ∧
        SequentProves .GCKID ⟨{apT''.neg}, {φ₀}⟩ ∧
        ∀ ξ ∈ S.antecedent,
          SequentProves .GCKID ⟨{φ₀}, {condFst ξ}⟩ ∧
          SequentProves .GCKID ⟨{condFst ξ}, {φ₀}⟩
  · obtain ⟨φ₀, ψ₀, hSsuc, hSant_cond, apT'', apS'', hapT, hapS, hφ₀apT, hapTφ₀, hS_eqs⟩ := hC2
    obtain ⟨hapTFree, hapTVars, _, _⟩ := isSeqULIPFor_iff.mp hapT
    obtain ⟨hapSFree, hapSVars, hapSI, hapSII⟩ := isSeqULIPFor_iff.mp hapS
    let S'' : Sequent α .conditional := ⟨φ₀ ::ₘ S.antecedent.map condSnd, {ψ₀}⟩
    refine ⟨apT''.neg.cond apS'', fun _ ↦ isSeqULIPRuleFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [Form.polFree_cond_iff, Form.polFree_neg_iff, Polarity.dual_dual]
      exact ⟨hapTFree, hapSFree⟩
    · intro d a ha
      simp only [Form.polVars_cond, Form.polVars_neg_form, Polarity.dual_dual,
        Set.mem_union] at ha
      rcases ha with ha | ha
      · have ha' := hapTVars d ha
        rw [Sequent.mem_polVars_iff] at ha' ⊢
        rcases ha' with ⟨ξ, hξ, haξ⟩ | ⟨ξ, hξ, _⟩
        · rw [Multiset.mem_singleton.mp hξ] at haξ
          exact Or.inr ⟨φ₀.cond ψ₀, by simp [hSsuc], by simp [haξ]⟩
        · exact False.elim (Multiset.notMem_zero ξ hξ)
      · have ha' := hapSVars d ha
        rw [Sequent.mem_polVars_iff] at ha' ⊢
        rcases ha' with ⟨ξ, hξ, haξ⟩ | ⟨ξ, hξ, haξ⟩
        · rcases Multiset.mem_cons.mp hξ with hξeq | hξ'
          · rw [hξeq] at haξ
            exact Or.inr ⟨φ₀.cond ψ₀, by simp [hSsuc], by simp [haξ]⟩
          · rw [Multiset.mem_map] at hξ'; obtain ⟨ξ₁, hξ₁, rfl⟩ := hξ'
            obtain ⟨φ₁, ψ₁, hξ₁eq⟩ := hSant_cond ξ₁ hξ₁
            exact Or.inl ⟨ξ₁, hξ₁, polVars_condSnd_subset hξ₁eq d.dual haξ⟩
        · rw [Multiset.mem_singleton.mp hξ] at haξ
          exact Or.inr ⟨φ₀.cond ψ₀, by simp [hSsuc], by simp [haξ]⟩
    · rw [comp_singleton_left, hSsuc]
      have hprem : SequentProves .GCKID ⟨φ₀ ::ₘ apS'' ::ₘ S.antecedent.map condSnd, {ψ₀}⟩ := by
        rw [Multiset.cons_swap]; simpa only [comp_singleton_left] using hapSI
      have hTail := forall_uncond_of_equiv hS_eqs
      have hconcl := SequentProves.ruleCKID (G := .GCKID) rfl
        ((apT''.neg, apS'') :: S.antecedent.toList.map uncond) (φ₀ := φ₀) (ψ₀ := ψ₀)
        (List.forall_mem_cons.mpr ⟨hφ₀apT, hTail.1⟩)
        (List.forall_mem_cons.mpr ⟨hapTφ₀, hTail.2⟩)
        (by simpa only [List.map_cons, multiset_ofList_cons,
          multiset_ofList_map_uncond_snd] using hprem)
      simpa only [List.map_cons, multiset_ofList_cons,
        multiset_ofList_map_uncond_cond hSant_cond] using hconcl
    · intro T hT ⟨d, hdMod⟩
      rw [Sequent.polFree_iff, Polarity.dual_dual] at hT
      obtain ⟨l, φ'₀, ψ'₀, hAntEq, hSucEq, hEqs, hd₃⟩ := invert_ruleCKID d hdMod
      rw [Sequent.comp_antecedent] at hAntEq; rw [Sequent.comp_succedent, hSsuc] at hSucEq
      have hTsuc : T.succedent = 0 := Multiset.card_eq_zero.mp (by
        simpa using congrArg Multiset.card hSucEq)
      rw [hTsuc, add_zero] at hSucEq
      obtain ⟨rfl, rfl⟩ :=
        Form.cond.inj (Multiset.mem_singleton.mp (hSucEq ▸ Multiset.mem_singleton_self _))
      have hTle := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
      let U : Sequent α .conditional := ⟨T.antecedent.map condSnd, 0⟩
      have hUFree : U.PolFree pol.dual p := by
        rw [Sequent.polFree_iff, Polarity.dual_dual]
        exact ⟨polFree_map_condSnd hTle hT.1, fun _ hψ ↦ False.elim (Multiset.notMem_zero _ hψ)⟩
      have hSeq : S''.comp U = ⟨φ₀ ::ₘ Multiset.ofList (l.map Prod.snd), {ψ₀}⟩ := Sequent.ext
        (by dsimp only [S'', U]; rw [Sequent.comp_antecedent, Multiset.cons_add,
          comp_condSnd_add hAntEq]) (by simp [S'', U])
      have hUap := hapSII U hUFree (hSeq ▸ hd₃)
      rw [comp_singleton_right] at hUap
      have hSide := forall_uncond_trans ⟨hapTφ₀, hφ₀apT⟩ hTle hEqs
      rw [comp_singleton_right, hTsuc]
      have hconcl := SequentProves.ruleCKID (G := .GCKID) rfl
        (T.antecedent.toList.map uncond) (φ₀ := apT''.neg) (ψ₀ := apS'') hSide.1 hSide.2
        (by simpa only [U, multiset_ofList_map_uncond_snd, Multiset.cons_zero] using
          SequentProves.weaken_cons_left apT''.neg hUap)
      simpa only [Multiset.cons_zero,
        multiset_ofList_map_uncond_cond (cond_of_le_map_mkCond hTle)] using hconcl
  · refine ⟨.bot, fun _ ↦ isSeqULIPRuleFor_iff.mpr ⟨Form.polFree_bot pol p,
      fun _ _ ha ↦ False.elim (by simp at ha),
      comp_singleton_left S Form.bot ▸ SequentProves.botL S.antecedent S.succedent,
      fun T hT ⟨d, hdMod⟩ ↦ ?_⟩⟩
    rw [Sequent.polFree_iff, Polarity.dual_dual] at hT
    obtain ⟨l, φ₀, ψ₀, hAntEq, hSucEq, hEqs, _⟩ := invert_ruleCKID d hdMod
    rw [Sequent.comp_antecedent] at hAntEq; rw [Sequent.comp_succedent] at hSucEq
    have hSle := hAntEq ▸ Multiset.le_add_right S.antecedent T.antecedent
    have hTle := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
    have hSant_cond := cond_of_le_map_mkCond hSle
    rcases multiset_add_eq_singleton_iff.mp hSucEq with ⟨hSsuc, hTsuc⟩ | ⟨hSsuc, hTsuc⟩
    · exfalso
      have hTant_ne : T.antecedent ≠ 0 := fun hT0 ↦ hProv
        ((Sequent.ext (by simp [hT0]) (by simp [hTsuc]) : S = S.comp T) ▸
          (⟨d⟩ : SequentProves .GCKID (S.comp T)))
      obtain ⟨ξ_T, hξ_T⟩ := Multiset.exists_mem_of_ne_zero hTant_ne
      obtain ⟨q_T, hq_T, hq_Teq⟩ := mem_cond_of_le_map_mkCond hTle hξ_T
      let T'' : Sequent α .conditional := ⟨{φ₀}, 0⟩
      obtain ⟨apT'', hapT''⟩ := hLow T'' (weight_singleton_ant_lt
        (hSsuc ▸ Multiset.mem_singleton_self _))
      obtain ⟨apS'', hapS''⟩ := hLow ⟨φ₀ ::ₘ S.antecedent.map condSnd, {ψ₀}⟩
        (weight_cons_condSnd_lt hSsuc)
      obtain ⟨_, _, hapTI, hapTII⟩ := isSeqULIPFor_iff.mp hapT''
      have hφ₀apT : SequentProves .GCKID ⟨{φ₀}, {apT''.neg}⟩ := SequentProves.neg_right
        (by simpa [T'', comp_singleton_left, Multiset.cons_swap] using hapTI)
      have hapT_qT := hapTII ⟨0, {condFst ξ_T}⟩ (Sequent.polFree_singleton_right.mpr
        (polFree_condFst_of_cond hq_Teq.symm (hT.1 ξ_T hξ_T)))
        (by simpa [T'', comp_singleton_right, ← hq_Teq] using (hEqs q_T hq_T).1)
      rw [comp_singleton_right] at hapT_qT
      have hapTφ₀ := SequentProves.cut_singleton (SequentProves.neg_left hapT_qT)
        (by simpa [← hq_Teq] using (hEqs q_T hq_T).2)
      refine hC2 ⟨φ₀, ψ₀, hSsuc, hSant_cond, apT'', apS'', hapT'', hapS'', hφ₀apT, hapTφ₀,
        fun ξ hξ ↦ ?_⟩
      obtain ⟨p₁, hp₁, hp₁eq⟩ := mem_cond_of_le_map_mkCond hSle hξ
      simpa [← hp₁eq] using hEqs p₁ hp₁
    · by_cases hSant0 : S.antecedent = 0
      · have hST : S.comp T = T := Sequent.ext (by simp [hSant0]) (by simp [hSsuc])
        exact SequentProves.weaken (hST ▸ (⟨d⟩ : SequentProves .GCKID (S.comp T))) ⟨0, {.bot}⟩
      · exfalso
        obtain ⟨ξ₀, hξ₀⟩ := Multiset.exists_mem_of_ne_zero hSant0
        obtain ⟨p₀, hp₀, hp₀eq⟩ := mem_cond_of_le_map_mkCond hSle hξ₀
        let T₀ : Sequent α .conditional := ⟨0, {condFst ξ₀}⟩
        obtain ⟨χ, hχ⟩ := hLow T₀ (weight_singleton_suc_lt (Multiset.mem_add.mpr (Or.inl hξ₀))
          hp₀eq.symm)
        obtain ⟨hχFree, hχVars, hχI, hχII⟩ := isSeqULIPFor_iff.mp hχ
        have hφ₀Free : φ₀.PolFree pol p := by
          simpa [Polarity.dual_dual] using
            ((Form.polFree_cond_iff).mp (hT.2 (φ₀.cond ψ₀) (by simp [hTsuc]))).1
        have hφ₀χ := hχII ⟨{φ₀}, 0⟩
          (by rw [Sequent.polFree_singleton_left, Polarity.dual_dual]; exact hφ₀Free)
          (by simpa [T₀, comp_singleton_left, ← hp₀eq] using (hEqs p₀ hp₀).1)
        rw [comp_singleton_right] at hφ₀χ
        have hχξ₀ : SequentProves .GCKID ⟨{χ}, {condFst ξ₀}⟩ := by
          simpa [T₀, comp_singleton_left] using hχI
        obtain ⟨apS', hapS'⟩ := hLow ⟨S.antecedent.map condSnd, 0⟩ (by
          simpa [hSsuc] using
            weight_map_condSnd_lt (Multiset.mem_add.mpr (Or.inl hξ₀)) hp₀eq.symm)
        refine hC1 ⟨hSsuc, hSant0, hSant_cond, χ, apS', hapS', hχFree, fun d' a' ha' ↦ ?_,
          fun ξ' hξ' ↦ ?_⟩
        · have ha'' := hχVars d' ha'
          rw [Sequent.mem_polVars_iff] at ha'' ⊢
          rcases ha'' with ⟨ψ, hψ, _⟩ | ⟨ψ, hψ, haψ⟩
          · exact False.elim (Multiset.notMem_zero ψ hψ)
          · rw [Multiset.mem_singleton.mp hψ] at haψ
            exact Or.inl ⟨ξ₀, hξ₀, polVars_condFst_subset hp₀eq.symm d' haψ⟩
        · obtain ⟨p₁, hp₁, hp₁eq⟩ := mem_cond_of_le_map_mkCond hSle hξ'
          have hφ₀ξ' : SequentProves .GCKID ⟨{φ₀}, {condFst ξ'}⟩ ∧
              SequentProves .GCKID ⟨{condFst ξ'}, {φ₀}⟩ := by
            simpa [← hp₁eq] using hEqs p₁ hp₁
          exact ⟨SequentProves.cut_singleton hφ₀ξ'.2 hφ₀χ,
            SequentProves.cut_singleton hχξ₀
              (SequentProves.cut_singleton (by simpa [← hp₀eq] using (hEqs p₀ hp₀).2) hφ₀ξ'.1)⟩

/-- $\mathbf{GCKID}$ has sequent uniform Lyndon interpolation (Section 4.1.7). -/
theorem hasSeqULIP_GCKID {α : Type u} : HasSeqULIP (α := α) .GCKID :=
  hasSeqULIP_of_hasMULIP rfl hasMULIP_GCKID

/-- $\mathsf{CKID}$ has uniform Lyndon interpolation (Section 4.1.7). -/
theorem hasULIP_cond_CKID {α : Type u} :
    HasULIP (CondHilbertSet .CKID : Set (Form α .conditional)) :=
  (hasSeqULIP_iff_hasULIP_cond .GCKID).mp hasSeqULIP_GCKID

/-- $\mathsf{CKID}$ has uniform interpolation (Section 4.1.7). -/
theorem hasUIP_cond_CKID {α : Type u} :
    HasUIP (CondHilbertSet .CKID : Set (Form α .conditional)) :=
  (hasULIP_cond_CKID).hasUIP (isLogic_condHilbertSet .CKID)

/-- $\mathsf{CKID}$ has Lyndon interpolation (Section 4.1.7). -/
theorem hasLIP_cond_CKID {α : Type u} :
    HasLIP (CondHilbertSet .CKID : Set (Form α .conditional)) :=
  (hasULIP_cond_CKID).hasLIP (isLogic_condHilbertSet .CKID)

/-- $\mathsf{CKID}$ has Craig interpolation (Section 4.1.7). -/
theorem hasCIP_cond_CKID {α : Type u} :
    HasCIP (CondHilbertSet .CKID : Set (Form α .conditional)) :=
  (hasLIP_cond_CKID).hasCIP

end CondCKID

/-! ### Section 4.2: Conditional Logics $\mathsf{CKCEM}$ and $\mathsf{CKCEMID}$ -/

section CondCKCEM

private lemma invert_ruleCKCEM_or_ID {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCKCEM ∨ G = .GCKCEMID) {Sq : Sequent α .conditional}
    (d : SequentDeriv G Sq) (hd : d.isModalOrCondLast = true) :
    ∃ (lI lJ : List (Form α .conditional × Form α .conditional))
      (φ₀ ψ₀ : Form α .conditional),
      Sq.antecedent = Multiset.ofList (lI.map mkCond) ∧
      Sq.succedent = φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map mkCond) ∧
      (∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩) ∧
      (∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩) ∧
      SequentProves G
        ⟨(if G = .GCKCEMID then {φ₀} else 0) + Multiset.ofList (lI.map Prod.snd),
          ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ := by
  rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
    SequentDeriv.isG3WRuleLast_def] at hd
  rcases hG with rfl | rfl
  · cases d with
    | ruleCKCEM _ lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
      exact ⟨lI, lJ, φ₀, ψ₀, rfl, rfl, fun p hp ↦ ⟨⟨ds₁ p hp⟩, ⟨ds₂ p hp⟩⟩,
        fun p hp ↦ ⟨⟨ds₃ p hp⟩, ⟨ds₄ p hp⟩⟩, by simpa using ⟨d₅⟩⟩
    | ruleCE h _ _ _ _ _ _ _ _ | ruleCM h _ _ _ _ _ _ _ | ruleCMC h _ _ _ _ _ _ _
    | ruleCN h _ _ _ | ruleCKID h _ _ _ _ _ _ | ruleCKCEMID h _ _ _ _ _ _ _ _ _ => cases h
    | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd
  · cases d with
    | ruleCKCEMID _ lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
      exact ⟨lI, lJ, φ₀, ψ₀, rfl, rfl, fun p hp ↦ ⟨⟨ds₁ p hp⟩, ⟨ds₂ p hp⟩⟩,
        fun p hp ↦ ⟨⟨ds₃ p hp⟩, ⟨ds₄ p hp⟩⟩, by simpa [Multiset.singleton_add] using ⟨d₅⟩⟩
    | ruleCE h _ _ _ _ _ _ _ _ | ruleCM h _ _ _ _ _ _ _ | ruleCMC h _ _ _ _ _ _ _
    | ruleCN h _ _ _ | ruleCKID h _ _ _ _ _ _ | ruleCKCEM h _ _ _ _ _ _ _ _ _ => cases h
    | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd

private lemma sequentProves_ruleCKCEM_or_ID {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCKCEM ∨ G = .GCKCEMID)
    (lI lJ : List (Form α .conditional × Form α .conditional))
    {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₂ : ∀ p ∈ lI, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₃ : ∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₄ : ∀ p ∈ lJ, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₅ : SequentProves G
      ⟨(if G = .GCKCEMID then {φ₀} else 0) + Multiset.ofList (lI.map Prod.snd),
        ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩) :
    SequentProves G ⟨Multiset.ofList (lI.map mkCond),
      φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map mkCond)⟩ := by
  rcases hG with rfl | rfl
  · simp only [show (SequentSystem.GCKCEM = SequentSystem.GCKCEMID) ↔ False by decide, ↓reduceIte,
      zero_add] at h₅
    exact SequentProves.ruleCKCEM rfl lI lJ h₁ h₂ h₃ h₄ h₅
  · simp only [↓reduceIte, Multiset.singleton_add] at h₅
    exact SequentProves.ruleCKCEMID rfl lI lJ h₁ h₂ h₃ h₄ h₅

private lemma cond_equiv_of_side_mem {α : Type u} {G : SequentSystem .conditional}
    {lI lJ : List (Form α .conditional × Form α .conditional)}
    {φ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₂ : ∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩ ∧ SequentProves G ⟨{p.1}, {φ₀}⟩)
    {s t : Multiset (Form α .conditional)}
    (hs : s ≤ Multiset.ofList (lI.map mkCond)) (ht : t ≤ Multiset.ofList (lJ.map mkCond))
    {ξ : Form α .conditional} (hξ : ξ ∈ s + t) :
    SequentProves G ⟨{φ₀}, {condFst ξ}⟩ ∧ SequentProves G ⟨{condFst ξ}, {φ₀}⟩ := by
  rcases Multiset.mem_add.mp hξ with hξs | hξt
  · obtain ⟨p, hp, hpeq⟩ := mem_cond_of_le_map_mkCond hs hξs
    simpa only [← hpeq, condFst_cond] using h₁ p hp
  · obtain ⟨p, hp, hpeq⟩ := mem_cond_of_le_map_mkCond ht hξt
    simpa only [← hpeq, condFst_cond] using h₂ p hp

private lemma varFree_condPrem_ant {α : Type u} {G : SequentSystem .conditional}
    {p : α} {φ₀ : Form α .conditional} (hφ₀ : φ₀.VarFree p)
    {s : Multiset (Form α .conditional)}
    {l : List (Form α .conditional × Form α .conditional)}
    (hle : s ≤ Multiset.ofList (l.map mkCond)) (hs : ∀ ξ ∈ s, ξ.VarFree p) :
    ∀ ψ ∈ (if G = .GCKCEMID then {φ₀} else 0) + s.map condSnd, ψ.VarFree p := fun ψ hψ ↦ by
  rcases Multiset.mem_add.mp hψ with h₁ | h₂
  · split_ifs at h₁
    · exact (Multiset.mem_singleton.mp h₁) ▸ hφ₀
    · exact False.elim (Multiset.notMem_zero ψ h₁)
  · exact varFree_map_condSnd hle hs ψ h₂

private lemma hasMUIP_GCKCEM_or_ID {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCKCEM ∨ G = .GCKCEMID) : HasMUIP (α := α) G := by
  classical
  rw [hasMUIP_iff]; intro S p
  by_cases hLow : LowerSeqUIP G S p
  swap; · exact ⟨.bot, fun h ↦ absurd h hLow⟩
  rw [lowerSeqUIP_iff] at hLow
  by_cases hProv : SequentProves G S
  · refine ⟨Form.top, fun _ ↦ isSeqUIPRuleFor_iff.mpr ⟨Form.varFree_top p,
      fun _ ha ↦ False.elim (by simp at ha), SequentProves.weaken hProv ⟨{Form.top}, 0⟩,
      fun T _ _ ↦ comp_singleton_right T Form.top ▸ SequentProves.top_right _ _⟩⟩
  by_cases hC1 : S.succedent = 0 ∧ S.antecedent ≠ 0 ∧
      (∀ ξ ∈ S.antecedent, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) ∧
      ∃ (χ apS' : Form α .conditional),
        IsSeqUIPFor G ⟨S.antecedent.map condSnd, 0⟩ p apS' ∧
        χ.VarFree p ∧ χ.vars ⊆ S.vars ∧
        ∀ ξ ∈ S.antecedent,
          SequentProves G ⟨{condFst ξ}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {condFst ξ}⟩
  · obtain ⟨hSsuc, hSant_ne, hSant_cond, χ, apS', hapS', hχFree, hχVars, hχEquiv⟩ := hC1
    obtain ⟨hapFree, hapVars, hapI, hapII⟩ := isSeqUIPFor_iff.mp hapS'
    let S' : Sequent α .conditional := ⟨S.antecedent.map condSnd, 0⟩
    refine ⟨(χ.cond apS'.neg).neg, fun _ ↦ isSeqUIPRuleFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [Form.varFree_neg_iff, Form.varFree_cond_iff]; exact ⟨hχFree, hapFree⟩
    · intro a ha
      simp only [Form.vars_neg, Form.vars_cond, Set.mem_union] at ha
      rcases ha with ha | ha
      · exact hχVars ha
      · have hm := vars_map_condSnd_subset hSant_cond
          (fun _ h ↦ False.elim (Multiset.notMem_zero _ h)) (hapVars ha)
        exact (Sequent.ext rfl hSsuc.symm : ⟨S.antecedent, 0⟩ = S) ▸ hm
    · rw [comp_singleton_left]
      refine SequentProves.neg_left ?_
      have hapNeg : SequentProves G ⟨S'.antecedent, {apS'.neg}⟩ :=
        SequentProves.neg_right (by rwa [← comp_singleton_left])
      have hprem : SequentProves G
          ⟨(if G = .GCKCEMID then {χ} else 0) + S'.antecedent, {apS'.neg}⟩ := by
        rcases hG with rfl | rfl
        · simpa using hapNeg
        · simpa [Multiset.singleton_add] using SequentProves.weaken_cons_left χ hapNeg
      have hSide := forall_uncond_of_equiv fun ξ hξ ↦ (hχEquiv ξ hξ).symm
      have hconcl := sequentProves_ruleCKCEM_or_ID hG
        (S.antecedent.toList.map uncond) [] (φ₀ := χ) (ψ₀ := apS'.neg) hSide.1 hSide.2
        (by simp) (by simp)
        (by simpa only [S', List.map_nil, Multiset.coe_nil, Multiset.cons_zero,
          multiset_ofList_map_uncond_snd] using hprem)
      simpa only [hSsuc, List.map_nil, Multiset.coe_nil, mkCond_eq,
        multiset_ofList_map_uncond_mkCond hSant_cond] using hconcl
    · intro T hT ⟨d, hdMod⟩
      rw [Sequent.varFree_iff] at hT
      obtain ⟨lI, lJ, φ₀, ψ₀, hAntEq, hSucEq, hEqI, hEqJ, hd₅⟩ :=
        invert_ruleCKCEM_or_ID hG d hdMod
      rw [Sequent.comp_antecedent] at hAntEq
      rw [Sequent.comp_succedent, hSsuc, zero_add] at hSucEq
      have hSle := hAntEq ▸ Multiset.le_add_right S.antecedent T.antecedent
      have hTleI := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
      have hφ₀ψ₀_mem : φ₀.cond ψ₀ ∈ T.succedent := hSucEq ▸ Multiset.mem_cons_self _ _
      obtain ⟨N_suc, hTsuc_eq⟩ := Multiset.exists_cons_of_mem hφ₀ψ₀_mem
      have hNJ_eq : N_suc = Multiset.ofList (lJ.map mkCond) :=
        (Multiset.cons_inj_right (φ₀.cond ψ₀)).mp (hTsuc_eq.symm.trans hSucEq)
      have hNleJ : N_suc ≤ Multiset.ofList (lJ.map mkCond) := hNJ_eq.le
      have hcond := (Form.varFree_cond_iff).mp (hT.2 _ hφ₀ψ₀_mem)
      obtain ⟨ξ₀, hξ₀⟩ := Multiset.exists_mem_of_ne_zero hSant_ne
      obtain ⟨p₀, hp₀, hp₀eq⟩ := mem_cond_of_le_map_mkCond hSle hξ₀
      have hφ₀χEq := equiv_trans (by simpa [← hp₀eq] using hEqI p₀ hp₀) (hχEquiv ξ₀ hξ₀)
      let U : Sequent α .conditional :=
        ⟨(if G = .GCKCEMID then {φ₀} else 0) + T.antecedent.map condSnd,
          ψ₀ ::ₘ N_suc.map condSnd⟩
      have hUFree : U.VarFree p := by
        rw [Sequent.varFree_iff]
        exact ⟨varFree_condPrem_ant hcond.1 hTleI hT.1, fun ψ hψ ↦
          (Multiset.mem_cons.mp hψ).elim (· ▸ hcond.2)
            (varFree_map_condSnd hNleJ (fun ξ hξ ↦ hT.2 ξ (by simp [hTsuc_eq, hξ])) ψ)⟩
      have hSeq : S'.comp U =
          ⟨(if G = .GCKCEMID then {φ₀} else 0) + Multiset.ofList (lI.map Prod.snd),
            ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ := Sequent.ext
        (by dsimp only [S', U]; rw [Sequent.comp_antecedent, add_left_comm,
          comp_condSnd_add hAntEq])
        (by dsimp only [S', U]; rw [Sequent.comp_succedent, zero_add, hNJ_eq,
          ← multiset_ofList_map_mkCond_snd])
      have hUap := hapII U hUFree (hSeq ▸ hd₅)
      rw [comp_singleton_right] at hUap
      have hprem : SequentProves G
          ⟨(if G = .GCKCEMID then {φ₀} else 0) + (apS'.neg ::ₘ T.antecedent.map condSnd),
            ψ₀ ::ₘ N_suc.map condSnd⟩ := by
        have hNeg := SequentProves.neg_left hUap
        rcases hG with rfl | rfl
        · simpa only [U, show (SequentSystem.GCKCEM = SequentSystem.GCKCEMID) ↔ False by decide,
            ↓reduceIte, zero_add] using hNeg
        · simpa only [U, ↓reduceIte, Multiset.singleton_add, Multiset.cons_swap] using hNeg
      rw [comp_singleton_right, hTsuc_eq]
      refine SequentProves.neg_right ?_
      have hTailI := forall_uncond_self hTleI hEqI
      have hTailJ := forall_uncond_self hNleJ hEqJ
      have hconcl := sequentProves_ruleCKCEM_or_ID hG
        ((χ, apS'.neg) :: T.antecedent.toList.map uncond) (N_suc.toList.map uncond)
        (φ₀ := φ₀) (ψ₀ := ψ₀)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.1, hTailI.1⟩)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.2, hTailI.2⟩) hTailJ.1 hTailJ.2
        (by simpa only [List.map_cons, multiset_ofList_cons,
          multiset_ofList_map_uncond_snd] using hprem)
      simpa only [List.map_cons, multiset_ofList_cons, mkCond_eq,
        multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hTleI),
        multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hNleJ)] using hconcl
  by_cases hC2 : S.succedent ≠ 0 ∧
      (∀ ξ ∈ S.antecedent + S.succedent, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ) ∧
      ∃ (χ apS' : Form α .conditional),
        IsSeqUIPFor G ⟨S.antecedent.map condSnd, S.succedent.map condSnd⟩ p apS' ∧
        χ.VarFree p ∧ χ.vars ⊆ S.vars ∧
        ∀ ξ ∈ S.antecedent + S.succedent,
          SequentProves G ⟨{condFst ξ}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {condFst ξ}⟩
  · obtain ⟨hSsuc_ne, hS_cond, χ, apS', hapS', hχFree, hχVars, hχEquiv⟩ := hC2
    obtain ⟨hapFree, hapVars, hapI, hapII⟩ := isSeqUIPFor_iff.mp hapS'
    let S' : Sequent α .conditional := ⟨S.antecedent.map condSnd, S.succedent.map condSnd⟩
    refine ⟨χ.cond apS', fun _ ↦ isSeqUIPRuleFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [Form.varFree_cond_iff]; exact ⟨hχFree, hapFree⟩
    · intro a ha
      simp only [Form.vars_cond, Set.mem_union] at ha
      exact ha.elim (fun h ↦ hχVars h) (fun h ↦ vars_map_condSnd_subset
        (fun ξ hξ ↦ hS_cond ξ (Multiset.mem_add.mpr (Or.inl hξ)))
        (fun ξ hξ ↦ hS_cond ξ (Multiset.mem_add.mpr (Or.inr hξ))) (hapVars h))
    · obtain ⟨ξ₀, hξ₀⟩ := Multiset.exists_mem_of_ne_zero hSsuc_ne
      obtain ⟨Δ₀, hSsuc_eq⟩ := Multiset.exists_cons_of_mem hξ₀
      obtain ⟨φ₀, ψ₀, hξ₀eq⟩ := hS_cond ξ₀ (Multiset.mem_add.mpr (Or.inr hξ₀))
      rw [hξ₀eq] at hSsuc_eq
      have hSant_cond : ∀ ξ ∈ S.antecedent, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ :=
        fun ξ hξ ↦ hS_cond ξ (Multiset.mem_add.mpr (Or.inl hξ))
      have hΔ₀_cond : ∀ ξ ∈ Δ₀, ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ := fun ξ hξ ↦
        hS_cond ξ (Multiset.mem_add.mpr (Or.inr (hSsuc_eq ▸ Multiset.mem_cons_of_mem hξ)))
      rw [comp_singleton_left, hSsuc_eq]
      have hapI' : SequentProves G
          ⟨apS' ::ₘ S.antecedent.map condSnd, ψ₀ ::ₘ Δ₀.map condSnd⟩ := by
        simpa only [S', comp_singleton_left, hSsuc_eq, Multiset.map_cons, condSnd_cond] using hapI
      have hprem : SequentProves G
          ⟨(if G = .GCKCEMID then {φ₀} else 0) + (apS' ::ₘ S.antecedent.map condSnd),
            ψ₀ ::ₘ Δ₀.map condSnd⟩ := by
        rcases hG with rfl | rfl
        · simpa using hapI'
        · simpa only [↓reduceIte, Multiset.singleton_add, Multiset.cons_swap] using
            SequentProves.weaken_cons_left φ₀ hapI'
      have hφ₀χEq : SequentProves G ⟨{φ₀}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {φ₀}⟩ := by
        simpa only [hξ₀eq, condFst_cond] using hχEquiv ξ₀ (by simp [hξ₀])
      have hTailI := forall_uncond_of_equiv fun ξ hξ ↦
        equiv_trans hφ₀χEq (hχEquiv ξ (Multiset.mem_add.mpr (Or.inl hξ))).symm
      have hSideJ := forall_uncond_of_equiv fun ξ hξ ↦ equiv_trans hφ₀χEq (hχEquiv ξ
        (Multiset.mem_add.mpr (Or.inr (hSsuc_eq ▸ Multiset.mem_cons_of_mem hξ)))).symm
      have hconcl := sequentProves_ruleCKCEM_or_ID hG
        ((χ, apS') :: S.antecedent.toList.map uncond) (Δ₀.toList.map uncond)
        (φ₀ := φ₀) (ψ₀ := ψ₀)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.1, hTailI.1⟩)
        (List.forall_mem_cons.mpr ⟨hφ₀χEq.2, hTailI.2⟩) hSideJ.1 hSideJ.2
        (by simpa only [List.map_cons, multiset_ofList_cons,
          multiset_ofList_map_uncond_snd] using hprem)
      simpa only [List.map_cons, multiset_ofList_cons, mkCond_eq,
        multiset_ofList_map_uncond_mkCond hSant_cond,
        multiset_ofList_map_uncond_mkCond hΔ₀_cond] using hconcl
    · intro T hT ⟨d, hdMod⟩
      rw [Sequent.varFree_iff] at hT
      obtain ⟨lI, lJ, φ₀, ψ₀, hAntEq, hSucEq, hEqI, hEqJ, hd₅⟩ :=
        invert_ruleCKCEM_or_ID hG d hdMod
      rw [Sequent.comp_antecedent] at hAntEq; rw [Sequent.comp_succedent] at hSucEq
      have hSleI := hAntEq ▸ Multiset.le_add_right S.antecedent T.antecedent
      have hTleI := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
      by_cases hφ₀T : φ₀.cond ψ₀ ∈ T.succedent
      · obtain ⟨N_suc, hTsuc_eq⟩ := Multiset.exists_cons_of_mem hφ₀T
        rw [hTsuc_eq, Multiset.add_cons] at hSucEq
        have hSN_eq : S.succedent + N_suc = Multiset.ofList (lJ.map mkCond) :=
          (Multiset.cons_inj_right (φ₀.cond ψ₀)).mp hSucEq
        have hSleJ := hSN_eq ▸ Multiset.le_add_right S.succedent N_suc
        have hNleJ : N_suc ≤ Multiset.ofList (lJ.map mkCond) := hSN_eq ▸ Multiset.le_add_left _ _
        have hcond := (Form.varFree_cond_iff).mp (hT.2 _ hφ₀T)
        obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hSsuc_ne
        have hφ₀χEq := equiv_trans
          (cond_equiv_of_side_mem hEqI hEqJ hSleI hSleJ (Multiset.mem_add.mpr (Or.inr hr₀)))
          (hχEquiv r₀ (Multiset.mem_add.mpr (Or.inr hr₀)))
        let U : Sequent α .conditional :=
          ⟨(if G = .GCKCEMID then {φ₀} else 0) + T.antecedent.map condSnd,
            ψ₀ ::ₘ N_suc.map condSnd⟩
        have hUFree : U.VarFree p := by
          rw [Sequent.varFree_iff]
          exact ⟨varFree_condPrem_ant hcond.1 hTleI hT.1, fun ψ hψ ↦
            (Multiset.mem_cons.mp hψ).elim (· ▸ hcond.2)
              (varFree_map_condSnd hNleJ (fun ξ hξ ↦ hT.2 ξ (by simp [hTsuc_eq, hξ])) ψ)⟩
        have hSeq : S'.comp U =
            ⟨(if G = .GCKCEMID then {φ₀} else 0) + Multiset.ofList (lI.map Prod.snd),
              ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ := Sequent.ext
          (by dsimp only [S', U]; rw [Sequent.comp_antecedent, add_left_comm,
            comp_condSnd_add hAntEq])
          (by dsimp only [S', U]; rw [Sequent.comp_succedent, Multiset.add_cons,
            comp_condSnd_add hSN_eq])
        have hUap := hapII U hUFree (hSeq ▸ hd₅)
        rw [comp_singleton_right] at hUap; rw [comp_singleton_right, hTsuc_eq, Multiset.cons_swap]
        have hSideI := forall_uncond_self hTleI hEqI
        have hTailJ := forall_uncond_self hNleJ hEqJ
        have hconcl := sequentProves_ruleCKCEM_or_ID hG
          (T.antecedent.toList.map uncond) ((χ, apS') :: N_suc.toList.map uncond)
          (φ₀ := φ₀) (ψ₀ := ψ₀) hSideI.1 hSideI.2
          (List.forall_mem_cons.mpr ⟨hφ₀χEq.1, hTailJ.1⟩)
          (List.forall_mem_cons.mpr ⟨hφ₀χEq.2, hTailJ.2⟩)
          (by simpa only [U, List.map_cons, multiset_ofList_cons,
            multiset_ofList_map_uncond_snd, Multiset.cons_swap] using hUap)
        simpa only [List.map_cons, multiset_ofList_cons, mkCond_eq,
          multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hTleI),
          multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hNleJ)] using hconcl
      · obtain ⟨Δ_rem, hSsuc_eq, hΔT_eq⟩ := multiset_add_eq_cons_not_mem hSucEq hφ₀T
        have hTleJ := hΔT_eq ▸ Multiset.le_add_left T.succedent Δ_rem
        have hχφ₀Eq : SequentProves G ⟨{χ}, {φ₀}⟩ ∧ SequentProves G ⟨{φ₀}, {χ}⟩ := by
          simpa only [condFst_cond] using (hχEquiv (φ₀.cond ψ₀)
            (Multiset.mem_add.mpr (Or.inr (hSsuc_eq ▸ Multiset.mem_cons_self _ _)))).symm
        let U : Sequent α .conditional :=
          ⟨(if G = .GCKCEMID then {χ} else 0) + T.antecedent.map condSnd, T.succedent.map condSnd⟩
        have hUFree : U.VarFree p := by
          rw [Sequent.varFree_iff]
          exact ⟨varFree_condPrem_ant hχFree hTleI hT.1, varFree_map_condSnd hTleJ hT.2⟩
        have hd₅' : SequentProves G
            ⟨(if G = .GCKCEMID then {χ} else 0) + Multiset.ofList (lI.map Prod.snd),
              ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ := by
          rcases hG with rfl | rfl
          · exact hd₅
          · simp only [↓reduceIte, Multiset.singleton_add] at hd₅ ⊢
            simpa only [Multiset.singleton_add, zero_add] using SequentProves.cut hχφ₀Eq.1 hd₅
        have hSeq : S'.comp U =
            ⟨(if G = .GCKCEMID then {χ} else 0) + Multiset.ofList (lI.map Prod.snd),
              ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ := Sequent.ext
          (by dsimp only [S', U]; rw [Sequent.comp_antecedent, add_left_comm,
            comp_condSnd_add hAntEq])
          (by dsimp only [S', U]; rw [Sequent.comp_succedent, hSsuc_eq, Multiset.map_cons,
            condSnd_cond, Multiset.cons_add, comp_condSnd_add hΔT_eq])
        have hUap := hapII U hUFree (hSeq ▸ hd₅')
        rw [comp_singleton_right] at hUap; rw [comp_singleton_right]
        have hSideI := forall_uncond_trans hχφ₀Eq hTleI hEqI
        have hSideJ := forall_uncond_trans hχφ₀Eq hTleJ hEqJ
        have hconcl := sequentProves_ruleCKCEM_or_ID hG
          (T.antecedent.toList.map uncond) (T.succedent.toList.map uncond)
          (φ₀ := χ) (ψ₀ := apS') hSideI.1 hSideI.2 hSideJ.1 hSideJ.2
          (by simpa only [U, multiset_ofList_map_uncond_snd] using hUap)
        simpa only [mkCond_eq,
          multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hTleI),
          multiset_ofList_map_uncond_mkCond (cond_of_le_map_mkCond hTleJ)] using hconcl
  · refine ⟨.bot, fun _ ↦ isSeqUIPRuleFor_iff.mpr ⟨Form.varFree_bot p,
      fun _ ha ↦ False.elim (by simp at ha),
      comp_singleton_left S Form.bot ▸ SequentProves.botL S.antecedent S.succedent,
      fun T hT ⟨d, hdMod⟩ ↦ ?_⟩⟩
    rw [Sequent.varFree_iff] at hT
    obtain ⟨lI, lJ, φ₀, ψ₀, hAntEq, hSucEq, hEqI, hEqJ, _⟩ := invert_ruleCKCEM_or_ID hG d hdMod
    rw [Sequent.comp_antecedent] at hAntEq; rw [Sequent.comp_succedent] at hSucEq
    have hSleI := hAntEq ▸ Multiset.le_add_right S.antecedent T.antecedent
    have hTleI := hAntEq ▸ Multiset.le_add_left T.antecedent S.antecedent
    by_cases hφ₀T : φ₀.cond ψ₀ ∈ T.succedent
    · obtain ⟨N_suc, hTsuc_eq⟩ := Multiset.exists_cons_of_mem hφ₀T
      rw [hTsuc_eq, Multiset.add_cons] at hSucEq
      have hSN_eq : S.succedent + N_suc = Multiset.ofList (lJ.map mkCond) :=
        (Multiset.cons_inj_right (φ₀.cond ψ₀)).mp hSucEq
      have hSleJ := hSN_eq ▸ Multiset.le_add_right S.succedent N_suc
      have hφ₀Free : φ₀.VarFree p := ((Form.varFree_cond_iff).mp (hT.2 _ hφ₀T)).1
      by_cases hS0 : S.antecedent = 0 ∧ S.succedent = 0
      · have hST : S.comp T = T := Sequent.ext (by simp [hS0.1]) (by simp [hS0.2])
        exact SequentProves.weaken (hST ▸ (⟨d⟩ : SequentProves G (S.comp T))) ⟨0, {.bot}⟩
      · exfalso
        obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero fun h ↦ hS0 (multiset_add_eq_zero h)
        obtain ⟨_, _, hr₀eq⟩ : ∃ φ ψ : Form α .conditional, r₀ = φ.cond ψ :=
          (Multiset.mem_add.mp hr₀).elim (cond_of_le_map_mkCond hSleI r₀)
            (cond_of_le_map_mkCond hSleJ r₀)
        let T₀ : Sequent α .conditional := ⟨0, {condFst r₀}⟩
        obtain ⟨χ, hχ⟩ := hLow T₀ (weight_singleton_suc_lt hr₀ hr₀eq)
        obtain ⟨hχFree, hχV, hχI, hχII⟩ := isSeqUIPFor_iff.mp hχ
        have hr₀_eqs := cond_equiv_of_side_mem hEqI hEqJ hSleI hSleJ hr₀
        have hφ₀χ := hχII ⟨{φ₀}, 0⟩ (by rw [Sequent.varFree_iff]; simp [hφ₀Free])
          (by simpa [T₀, comp_singleton_left] using hr₀_eqs.1)
        rw [comp_singleton_right] at hφ₀χ
        have hχφ₀Eq := And.intro (SequentProves.cut_singleton
          (by simpa [T₀, comp_singleton_left] using hχI) hr₀_eqs.2) hφ₀χ
        have hχVars : χ.vars ⊆ S.vars := fun _ ha ↦ vars_suc_condFst_subset hr₀ hr₀eq (hχV ha)
        have hχEquiv : ∀ ξ ∈ S.antecedent + S.succedent,
            SequentProves G ⟨{condFst ξ}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {condFst ξ}⟩ :=
          fun ξ hξ ↦ (equiv_trans hχφ₀Eq (cond_equiv_of_side_mem hEqI hEqJ hSleI hSleJ hξ)).symm
        by_cases hSsuc0 : S.succedent = 0
        · have hSant_ne : S.antecedent ≠ 0 := fun hA0 ↦ hS0 ⟨hA0, hSsuc0⟩
          obtain ⟨ξ₁, hξ₁⟩ := Multiset.exists_mem_of_ne_zero hSant_ne
          obtain ⟨_, _, hξ₁eq⟩ := cond_of_le_map_mkCond hSleI ξ₁ hξ₁
          obtain ⟨apS', hapS'⟩ := hLow ⟨S.antecedent.map condSnd, 0⟩ (by
            simpa [hSsuc0] using weight_map_condSnd_lt (Multiset.mem_add.mpr (Or.inl hξ₁)) hξ₁eq)
          exact hC1 ⟨hSsuc0, hSant_ne, cond_of_le_map_mkCond hSleI, χ, apS', hapS', hχFree,
            hχVars, fun ξ hξ ↦ hχEquiv ξ (Multiset.mem_add.mpr (Or.inl hξ))⟩
        · obtain ⟨ξ₁, hξ₁⟩ := Multiset.exists_mem_of_ne_zero hSsuc0
          obtain ⟨_, _, hξ₁eq⟩ := cond_of_le_map_mkCond hSleJ ξ₁ hξ₁
          obtain ⟨apS', hapS'⟩ := hLow ⟨S.antecedent.map condSnd, S.succedent.map condSnd⟩
            (weight_map_condSnd_lt (Multiset.mem_add.mpr (Or.inr hξ₁)) hξ₁eq)
          exact hC2 ⟨hSsuc0, fun ξ hξ ↦ (Multiset.mem_add.mp hξ).elim
              (cond_of_le_map_mkCond hSleI ξ) (cond_of_le_map_mkCond hSleJ ξ),
            χ, apS', hapS', hχFree, hχVars, hχEquiv⟩
    · exfalso
      obtain ⟨Δ_rem, hSsuc_eq, hΔT_eq⟩ := multiset_add_eq_cons_not_mem hSucEq hφ₀T
      have hSsuc_ne : S.succedent ≠ 0 := by rw [hSsuc_eq]; exact Multiset.cons_ne_zero
      have hΔleJ := hΔT_eq ▸ Multiset.le_add_right Δ_rem T.succedent
      have hTleJ := hΔT_eq ▸ Multiset.le_add_left T.succedent Δ_rem
      have hTne : T.antecedent + T.succedent ≠ 0 := fun hT0 ↦ hProv (by
        have hT0' := multiset_add_eq_zero hT0
        have hST : S = S.comp T := Sequent.ext (by simp [hT0'.1]) (by simp [hT0'.2])
        exact hST ▸ (⟨d⟩ : SequentProves G (S.comp T)))
      obtain ⟨r_T, hr_T⟩ := Multiset.exists_mem_of_ne_zero hTne
      obtain ⟨_, _, hr_Teq⟩ : ∃ φ ψ : Form α .conditional, r_T = φ.cond ψ :=
        (Multiset.mem_add.mp hr_T).elim (cond_of_le_map_mkCond hTleI r_T)
          (cond_of_le_map_mkCond hTleJ r_T)
      have hcondFst_free : (condFst r_T).VarFree p := varFree_condFst_of_cond hr_Teq
        ((Multiset.mem_add.mp hr_T).elim (hT.1 r_T) (hT.2 r_T))
      have hr_T_eqs := cond_equiv_of_side_mem hEqI hEqJ hTleI hTleJ hr_T
      let T'' : Sequent α .conditional := ⟨{φ₀}, 0⟩
      obtain ⟨apT'', hapT''⟩ := hLow T'' (weight_singleton_ant_lt
        (hSsuc_eq ▸ Multiset.mem_cons_self _ _))
      obtain ⟨hapTFree, hapTV, hapTI, hapTII⟩ := isSeqUIPFor_iff.mp hapT''
      let χ : Form α .conditional := apT''.neg
      have hχVars : χ.vars ⊆ S.vars := fun _ ha ↦
        vars_ant_condFst_subset (hSsuc_eq ▸ Multiset.mem_cons_self _ _)
          (hapTV (by simpa [χ, Form.vars_neg] using ha))
      have hapT''_r_T := hapTII ⟨0, {condFst r_T}⟩
        (by rw [Sequent.varFree_iff]; simp [hcondFst_free])
        (by simpa [T'', comp_singleton_right] using hr_T_eqs.1)
      rw [comp_singleton_right] at hapT''_r_T
      have hχφ₀Eq := And.intro (SequentProves.cut_singleton
        (SequentProves.neg_left hapT''_r_T) hr_T_eqs.2) (SequentProves.neg_right
        (by simpa [T'', comp_singleton_left, Multiset.cons_swap] using hapTI))
      have hS_cond : ∀ ξ ∈ S.antecedent + S.succedent,
          ∃ φ ψ : Form α .conditional, ξ = φ.cond ψ := fun ξ hξ ↦
        (Multiset.mem_add.mp hξ).elim (cond_of_le_map_mkCond hSleI ξ) fun hS ↦
          (Multiset.mem_cons.mp (hSsuc_eq ▸ hS)).elim (fun heq ↦ ⟨φ₀, ψ₀, heq⟩)
            (cond_of_le_map_mkCond hΔleJ ξ)
      have hχEquiv : ∀ ξ ∈ S.antecedent + S.succedent,
          SequentProves G ⟨{condFst ξ}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {condFst ξ}⟩ := fun ξ hξ ↦
        (Multiset.mem_add.mp hξ).elim
          (fun hA ↦ let ⟨p₁, hp₁, hp₁eq⟩ := mem_cond_of_le_map_mkCond hSleI hA
            (equiv_trans hχφ₀Eq (by simpa [← hp₁eq] using hEqI p₁ hp₁)).symm)
          (fun hS ↦ (Multiset.mem_cons.mp (hSsuc_eq ▸ hS)).elim
            (fun heq ↦ by simpa [heq] using hχφ₀Eq.symm)
            (fun hΔ ↦ (equiv_trans hχφ₀Eq (cond_equiv_of_side_mem hEqI hEqJ hSleI hΔleJ
              (Multiset.mem_add.mpr (Or.inr hΔ)))).symm))
      obtain ⟨apS', hapS'⟩ := hLow ⟨S.antecedent.map condSnd, S.succedent.map condSnd⟩
        (weight_map_condSnd_lt (Multiset.mem_add.mpr (Or.inr (hSsuc_eq ▸
          Multiset.mem_cons_self _ _))) rfl)
      exact hC2 ⟨hSsuc_ne, hS_cond, χ, apS', hapS', (Form.varFree_neg_iff).mpr hapTFree,
        hχVars, hχEquiv⟩

/-- $\mathbf{GCKCEM}$ has the modal uniform interpolation property (Section 4.2). -/
theorem hasMUIP_GCKCEM {α : Type u} : HasMUIP (α := α) .GCKCEM :=
  hasMUIP_GCKCEM_or_ID (Or.inl rfl)

/-- $\mathbf{GCKCEMID}$ has the modal uniform interpolation property (Section 4.2). -/
theorem hasMUIP_GCKCEMID {α : Type u} : HasMUIP (α := α) .GCKCEMID :=
  hasMUIP_GCKCEM_or_ID (Or.inr rfl)

/-- $\mathbf{GCKCEM}$ has sequent uniform interpolation (Section 4.2). -/
theorem hasSeqUIP_GCKCEM {α : Type u} : HasSeqUIP (α := α) .GCKCEM :=
  hasSeqUIP_of_hasMUIP rfl hasMUIP_GCKCEM

/-- $\mathbf{GCKCEMID}$ has sequent uniform interpolation (Section 4.2). -/
theorem hasSeqUIP_GCKCEMID {α : Type u} : HasSeqUIP (α := α) .GCKCEMID :=
  hasSeqUIP_of_hasMUIP rfl hasMUIP_GCKCEMID

/-- $\mathsf{CKCEM}$ has uniform interpolation (Section 4.2). -/
theorem hasUIP_cond_CKCEM {α : Type u} :
    HasUIP (CondHilbertSet .CKCEM : Set (Form α .conditional)) :=
  (hasSeqUIP_iff_hasUIP_cond .GCKCEM).mp hasSeqUIP_GCKCEM

/-- $\mathsf{CKCEMID}$ has uniform interpolation (Section 4.2). -/
theorem hasUIP_cond_CKCEMID {α : Type u} :
    HasUIP (CondHilbertSet .CKCEMID : Set (Form α .conditional)) :=
  (hasSeqUIP_iff_hasUIP_cond .GCKCEMID).mp hasSeqUIP_GCKCEMID

/-- $\mathsf{CKCEM}$ has Craig interpolation (Section 4.2). -/
theorem hasCIP_cond_CKCEM {α : Type u} :
    HasCIP (CondHilbertSet .CKCEM : Set (Form α .conditional)) :=
  (hasUIP_cond_CKCEM).hasCIP (isLogic_condHilbertSet .CKCEM)

/-- $\mathsf{CKCEMID}$ has Craig interpolation (Section 4.2). -/
theorem hasCIP_cond_CKCEMID {α : Type u} :
    HasCIP (CondHilbertSet .CKCEMID : Set (Form α .conditional)) :=
  (hasUIP_cond_CKCEMID).hasCIP (isLogic_condHilbertSet .CKCEMID)

end CondCKCEM

end Papers.arxiv_2208_05202
