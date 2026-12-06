module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bert Lindenhovius, Thomas Vetterlein, "A
   characterisation of orthomodular spaces by Sasaki maps", arXiv:2207.09148,
   https://arxiv.org/abs/2207.09148, DOI: https://doi.org/10.1007/s10773-022-05261-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09148.DaceyLattice

/-!
# Extensions to `OrthoClosed X` and Finch's Full Sasaki Sets (Section 4)

Formalizes Section 4 of Bert Lindenhovius and Thomas Vetterlein, *A characterisation of orthomodular
spaces by Sasaki maps* (`arXiv:2207.09148`, *Int J Theor Phys* 62, 59 (2023),
DOI `10.1007/s10773-022-05261-0`):

- Finch's axioms for a Sasaki set (`IsSasakiSet`) and full Sasaki set (`IsFullSasakiSet`) on an
  orthocomplemented poset `OrthoPoset P`, Galois connection (`IsSasakiSet.gc`), absorption and
  uniqueness (`comp_eq_left_of_top_le`, `eq_of_top_eq`, `idem`), Finch's orthomodular lattice
  reconstruction (`IsFullSasakiSet.toLattice`, `IsFullSasakiSet.toComplOrthomodularLattice`,
  `IsFullSasakiSet.orthomodular`, `IsFullSasakiSet.eq_sasakiProj`), and the converse
  (`complOrthomodularLattice_isFullSasakiSet_sasakiProj`), with witnesses on `Bool`,
  `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`, and `BenzeneO6`.
- The closure extension `sasakiClosureMap A φ` (`\barφ_A`) of a Sasaki map `φ : NonPerp A → A`
  to `OrthoClosed X`, its basic and singleton evaluations, injectivity
  (`sasakiClosureMap_injective`), self-adjointness (`\label{lem:selfadjointness-of-barphi}`), join
  preservation (`\label{lem:barphi-is-joinpreserving}`), inclusion order determination
  (`\label{lem:barphi-determines-order}`), and realization of Finch's full Sasaki set axioms
  (`sasakiClosureMap_isFullSasakiSet`, `isSasakiSpace_sasakiClosureMap_fullSasakiSet`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09148

open MulOpposite Order Order.Orthoset OrthomodularSpace TauCeti
open scoped Order.Orthoset

/-! ### Finch's Full Sasaki Sets on Orthocomplemented Posets -/

section FinchSasakiSets

section FinchDefs
variable {P : Type*} [OrthoPoset P]

/-- A set `S` of endomaps on an orthocomplemented poset `P` is a *Sasaki set of projections* if
every `π ∈ S` is monotone, `π₁ ⊤ ≤ π₂ ⊤` implies `π₁ ∘ π₂ = π₁`, and `π (π x)ᶜ ≤ xᶜ`. -/
def IsSasakiSet (S : Set (P → P)) : Prop :=
  (∀ π ∈ S, Monotone π) ∧ (∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁ ⊤ ≤ π₂ ⊤ → π₁ ∘ π₂ = π₁) ∧
    (∀ π ∈ S, ∀ x : P, π (π x)ᶜ ≤ xᶜ)

lemma isSasakiSet_def (S : Set (P → P)) : IsSasakiSet S =
    ((∀ π ∈ S, Monotone π) ∧ (∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁ ⊤ ≤ π₂ ⊤ → π₁ ∘ π₂ = π₁) ∧
      (∀ π ∈ S, ∀ x : P, π (π x)ᶜ ≤ xᶜ)) := rfl

@[simp, grind =] theorem isSasakiSet_iff {S : Set (P → P)} : IsSasakiSet S ↔
    (∀ π ∈ S, Monotone π) ∧ (∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁ ⊤ ≤ π₂ ⊤ → π₁ ∘ π₂ = π₁) ∧
      (∀ π ∈ S, ∀ x : P, π (π x)ᶜ ≤ xᶜ) := Iff.rfl

/-- A Sasaki set `S` on `P` is *full* if every `x : P` equals `π ⊤` for some `π ∈ S`. -/
def IsFullSasakiSet (S : Set (P → P)) : Prop := IsSasakiSet S ∧ ∀ x : P, ∃ π ∈ S, π ⊤ = x

lemma isFullSasakiSet_def (S : Set (P → P)) :
    IsFullSasakiSet S = (IsSasakiSet S ∧ ∀ x : P, ∃ π ∈ S, π ⊤ = x) := rfl

@[simp, grind =] theorem isFullSasakiSet_iff {S : Set (P → P)} :
    IsFullSasakiSet S ↔ IsSasakiSet S ∧ ∀ x : P, ∃ π ∈ S, π ⊤ = x := Iff.rfl

end FinchDefs

namespace IsSasakiSet
variable {P : Type*} [OrthoPoset P]

theorem monotone {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S) :
    Monotone π := hS.1 π hπ
theorem comp_eq_of_top_le {S : Set (P → P)} (hS : IsSasakiSet S) {π₁ π₂ : P → P}
    (h₁ : π₁ ∈ S) (h₂ : π₂ ∈ S) (hle : π₁ ⊤ ≤ π₂ ⊤) : π₁ ∘ π₂ = π₁ := hS.2.1 π₁ h₁ π₂ h₂ hle
theorem apply_apply_eq_of_top_le {S : Set (P → P)} (hS : IsSasakiSet S) {π₁ π₂ : P → P}
    (h₁ : π₁ ∈ S) (h₂ : π₂ ∈ S) (hle : π₁ ⊤ ≤ π₂ ⊤) (x : P) : π₁ (π₂ x) = π₁ x :=
  congrFun (hS.comp_eq_of_top_le h₁ h₂ hle) x
theorem self_adjoint_le {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S)
    (x : P) : π (π x)ᶜ ≤ xᶜ := hS.2.2 π hπ x

/-- Every `π ∈ S` in a Sasaki set forms a Galois connection `π ⊣ fun b ↦ (π bᶜ)ᶜ`. -/
theorem gc {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S) :
    GaloisConnection π fun b ↦ (π bᶜ)ᶜ := fun a b ↦
  ⟨fun hab ↦ OrthoPoset.compl_le_compl_iff.mp <| by
      simpa only [OrthoPoset.compl_compl_eq] using
        (hS.monotone hπ (OrthoPoset.compl_le_iff_compl_le.mp <| by
          simpa only [OrthoPoset.compl_compl_eq] using hab)).trans (hS.self_adjoint_le hπ a),
   fun hab ↦ by
      simpa only [OrthoPoset.compl_compl_eq] using
        (hS.monotone hπ (OrthoPoset.le_compl_iff_le_compl.mpr
          (OrthoPoset.le_compl_iff_le_compl.mp hab))).trans (hS.self_adjoint_le hπ bᶜ)⟩

theorem le_compl_iff {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S)
    (a b : P) : π a ≤ bᶜ ↔ a ≤ (π b)ᶜ := by
  simpa only [OrthoPoset.compl_compl_eq] using hS.gc hπ a bᶜ

/-- Dual absorption in a Sasaki set: `π₁ ⊤ ≤ π₂ ⊤` also implies `π₂ ∘ π₁ = π₁`. -/
theorem comp_eq_left_of_top_le {S : Set (P → P)} (hS : IsSasakiSet S) {π₁ π₂ : P → P}
    (h₁ : π₁ ∈ S) (h₂ : π₂ ∈ S) (hle : π₁ ⊤ ≤ π₂ ⊤) : π₂ ∘ π₁ = π₁ := by
  funext u
  have hiff : ∀ b : P, π₂ (π₁ u) ≤ b ↔ π₁ u ≤ b := fun b ↦ by
    calc π₂ (π₁ u) ≤ b ↔ π₁ u ≤ (π₂ bᶜ)ᶜ := hS.gc h₂ (π₁ u) b
      _ ↔ u ≤ (π₁ (π₂ bᶜ)ᶜᶜ)ᶜ := hS.gc h₁ u (π₂ bᶜ)ᶜ
      _ ↔ u ≤ (π₁ (π₂ bᶜ))ᶜ := by rw [OrthoPoset.compl_compl_eq]
      _ ↔ u ≤ (π₁ bᶜ)ᶜ := by rw [hS.apply_apply_eq_of_top_le h₁ h₂ hle bᶜ]
      _ ↔ π₁ u ≤ b := (hS.gc h₁ u b).symm
  exact le_antisymm ((hiff (π₁ u)).mpr (le_refl _)) ((hiff (π₂ (π₁ u))).mp (le_refl _))

/-- Any two projections in a Sasaki set with equal top value are equal. -/
theorem eq_of_top_eq {S : Set (P → P)} (hS : IsSasakiSet S) {π₁ π₂ : P → P}
    (h₁ : π₁ ∈ S) (h₂ : π₂ ∈ S) (htop : π₁ ⊤ = π₂ ⊤) : π₁ = π₂ :=
  (hS.comp_eq_left_of_top_le h₁ h₂ htop.le).symm.trans (hS.comp_eq_of_top_le h₂ h₁ htop.symm.le)

/-- Every projection in a Sasaki set is idempotent. -/
theorem idem {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S) (x : P) :
    π (π x) = π x := congrFun (hS.comp_eq_of_top_le hπ hπ (le_refl _)) x

theorem apply_le_top {S : Set (P → P)} (hS : IsSasakiSet S) {π : P → P} (hπ : π ∈ S) (x : P) :
    π x ≤ π ⊤ := hS.monotone hπ le_top

end IsSasakiSet

namespace IsFullSasakiSet
variable {P : Type*} [OrthoPoset P]

/-- Selected projection in a full Sasaki set realizing `⊤ ↦ a`. -/
noncomputable def proj {S : Set (P → P)} (hS : IsFullSasakiSet S) (a : P) : P → P :=
  Classical.choose (hS.2 a)

theorem proj_mem {S : Set (P → P)} (hS : IsFullSasakiSet S) (a : P) : hS.proj a ∈ S :=
  (Classical.choose_spec (hS.2 a)).1
theorem proj_top {S : Set (P → P)} (hS : IsFullSasakiSet S) (a : P) : hS.proj a ⊤ = a :=
  (Classical.choose_spec (hS.2 a)).2
theorem eq_proj_of_mem {S : Set (P → P)} (hS : IsFullSasakiSet S) {π : P → P} (hπ : π ∈ S) :
    π = hS.proj (π ⊤) :=
  hS.1.eq_of_top_eq hπ (hS.proj_mem (π ⊤)) (hS.proj_top (π ⊤)).symm

theorem apply_eq_self_iff {S : Set (P → P)} (hS : IsFullSasakiSet S) {π : P → P} (hπ : π ∈ S)
    {x : P} : π x = x ↔ x ≤ π ⊤ :=
  ⟨fun hx ↦ hx ▸ hS.1.apply_le_top hπ x, fun hx ↦ by
    have hcomp := congrFun (hS.1.comp_eq_left_of_top_le (hS.proj_mem x) hπ
      (by simpa only [hS.proj_top] using hx)) ⊤
    simpa only [Function.comp_apply, hS.proj_top] using hcomp⟩

/-- Greatest lower bound of `{a, b}` in `P` constructed from `hS : IsFullSasakiSet S`. -/
theorem isGLB_meet {S : Set (P → P)} (hS : IsFullSasakiSet S) (a b : P) :
    IsGLB {a, b} (hS.proj a (hS.proj a bᶜ)ᶜ) := by
  let π := hS.proj a; have hπ := hS.proj_mem a; have htop := hS.proj_top a
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro z (rfl | rfl)
    · simpa only [htop] using hS.1.apply_le_top hπ (π _)ᶜ
    · simpa only [OrthoPoset.compl_compl_eq] using hS.1.self_adjoint_le hπ zᶜ
  · have hπz : π z = z := (hS.apply_eq_self_iff hπ).mpr <| by
      change z ≤ π ⊤; rw [show π ⊤ = a from htop]; exact hz (Set.mem_insert a _)
    have hle_c : z ≤ (π bᶜ)ᶜ := ((hS.1.gc hπ z z).mp hπz.le).trans
      (OrthoPoset.compl_anti (hS.1.monotone hπ (OrthoPoset.compl_anti
        (hz (Set.mem_insert_of_mem a rfl)))))
    calc z = π z := hπz.symm
      _ ≤ π (π bᶜ)ᶜ := hS.1.monotone hπ hle_c

/-- Least upper bound of `{a, b}` in `P` via De Morgan duality from `isGLB_meet`. -/
theorem isLUB_join {S : Set (P → P)} (hS : IsFullSasakiSet S) (a b : P) :
    IsLUB {a, b} (hS.proj aᶜ (hS.proj aᶜ b)ᶜ)ᶜ := by
  have hglb := hS.isGLB_meet aᶜ bᶜ; simp only [OrthoPoset.compl_compl_eq] at hglb
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro z (rfl | rfl)
    · exact OrthoPoset.le_compl_iff_le_compl.mpr (hglb.1 (Set.mem_insert _ _))
    · exact OrthoPoset.le_compl_iff_le_compl.mpr (hglb.1 (Set.mem_insert_of_mem _ rfl))
  · have hle : zᶜ ≤ hS.proj aᶜ (hS.proj aᶜ b)ᶜ := hglb.2 <| by
      rintro w (rfl | rfl) <;> exact OrthoPoset.compl_anti (hz (by simp))
    exact OrthoPoset.compl_le_iff_compl_le.mp (by simpa only [OrthoPoset.compl_compl_eq] using hle)

/-- Every orthocomplemented poset with a full Sasaki set of projections is a lattice. -/
@[instance_reducible] noncomputable def toLattice {S : Set (P → P)} (hS : IsFullSasakiSet S) :
    Lattice P where
  le := (· ≤ ·); lt := (· < ·); le_refl := le_refl; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge; le_antisymm _ _ := le_antisymm
  sup a b := (hS.proj aᶜ (hS.proj aᶜ b)ᶜ)ᶜ; inf a b := hS.proj a (hS.proj a bᶜ)ᶜ
  le_sup_left a b := (hS.isLUB_join a b).1 (Set.mem_insert a _)
  le_sup_right a b := (hS.isLUB_join a b).1 (Set.mem_insert_of_mem a rfl)
  sup_le a b _ hac hbc := (hS.isLUB_join a b).2 (by rintro z (rfl | rfl) <;> assumption)
  inf_le_left a b := (hS.isGLB_meet a b).1 (Set.mem_insert a _)
  inf_le_right a b := (hS.isGLB_meet a b).1 (Set.mem_insert_of_mem a rfl)
  le_inf _ b c hab hac := (hS.isGLB_meet b c).2 (by rintro z (rfl | rfl) <;> assumption)

theorem orthomodular_proj {S : Set (P → P)} (hS : IsFullSasakiSet S) {x y : P} (hxy : x ≤ y) :
    y = (hS.proj xᶜ (hS.proj xᶜ (hS.proj y (hS.proj y xᶜᶜ)ᶜ))ᶜ)ᶜ := by
  let π := hS.proj y; have hπ := hS.proj_mem y; have htop := hS.proj_top y
  have hπx : π x = x := (hS.apply_eq_self_iff hπ).mpr <| by
    change x ≤ π ⊤; rw [show π ⊤ = y from htop]; exact hxy
  have hmeet : hS.proj y (hS.proj y xᶜᶜ)ᶜ = π xᶜ := by
    change π (π xᶜᶜ)ᶜ = π xᶜ; rw [OrthoPoset.compl_compl_eq, hπx]
  let z := (hS.proj xᶜ (hS.proj xᶜ (π xᶜ))ᶜ)ᶜ
  have hle_y : z ≤ y := (hS.isLUB_join x (π xᶜ)).2 <| by
    rintro w (rfl | rfl)
    · exact hxy
    · exact htop ▸ hS.1.apply_le_top hπ xᶜ
  have hπz_le_x : π zᶜ ≤ x := by
    have h1 : xᶜ ≤ (π zᶜ)ᶜ := (hS.1.gc hπ xᶜ z).mp
      ((hS.isLUB_join x (π xᶜ)).1 (Set.mem_insert_of_mem x rfl))
    simpa only [OrthoPoset.compl_compl_eq] using OrthoPoset.compl_anti h1
  have hπz_le_xc : π zᶜ ≤ xᶜ := by
    have h1 : π zᶜ ≤ π xᶜ := hS.1.monotone hπ
      (OrthoPoset.compl_anti ((hS.isLUB_join x (π xᶜ)).1 (Set.mem_insert x _)))
    have hm := (hS.isGLB_meet y xᶜ).1 (Set.mem_insert_of_mem y rfl)
    rw [show hS.proj y (hS.proj y xᶜᶜ)ᶜ = π xᶜ from hmeet] at hm
    exact h1.trans hm
  have hy_le_z : y ≤ z := by
    have h2 : zᶜ ≤ (π ⊥ᶜ)ᶜ :=
      (hS.1.gc hπ zᶜ ⊥).mp (OrthoPoset.eq_bot_of_le_of_le_compl hπz_le_x hπz_le_xc).le
    rw [OrthoPoset.compl_bot_eq, show π ⊤ = y from htop] at h2
    exact OrthoPoset.compl_le_compl_iff.mp h2
  rw [hmeet]; exact le_antisymm hy_le_z hle_y

/-- **Finch's Theorem (poset version)**: `P` with a full Sasaki set becomes a
`ComplOrthomodularLattice`. -/
@[instance_reducible] noncomputable def toComplOrthomodularLattice {S : Set (P → P)}
    (hS : IsFullSasakiSet S) : ComplOrthomodularLattice P where
  toLattice := hS.toLattice; top := ⊤; bot := ⊥; le_top _ := le_top; bot_le _ := bot_le
  compl := Compl.compl; compl_compl := OrthoPoset.compl_compl
  compl_anti := OrthoPoset.compl_anti
  inf_compl_eq_bot x := OrthoPoset.eq_bot_of_le_of_le_compl
    ((hS.isGLB_meet x xᶜ).1 (Set.mem_insert x _))
    ((hS.isGLB_meet x xᶜ).1 (Set.mem_insert_of_mem x rfl))
  sup_compl_eq_top x := OrthoPoset.eq_top_of_le_of_compl_le
    ((hS.isLUB_join x xᶜ).1 (Set.mem_insert x _))
    ((hS.isLUB_join x xᶜ).1 (Set.mem_insert_of_mem x rfl))
  orthomodular hxy := hS.orthomodular_proj hxy

/-- **Finch's Theorem (ortholattice version)**: an `Ortholattice` admitting a full Sasaki set
satisfies Husimi's orthomodular law. -/
theorem orthomodular {L : Type*} [Ortholattice L] {S : Set (L → L)} (hS : IsFullSasakiSet S)
    {x y : L} (hxy : x ≤ y) : y = x ⊔ (y ⊓ xᶜ) := by
  have hmeet : y ⊓ xᶜ = hS.proj y (hS.proj y xᶜᶜ)ᶜ := isGLB_pair.unique (hS.isGLB_meet y xᶜ)
  have hjoin : x ⊔ (y ⊓ xᶜ) = (hS.proj xᶜ (hS.proj xᶜ (y ⊓ xᶜ))ᶜ)ᶜ :=
    isLUB_pair.unique (hS.isLUB_join x (y ⊓ xᶜ))
  rw [hjoin, hmeet]; exact hS.orthomodular_proj hxy

/-- In an ortholattice with a full Sasaki set `S`, every `π ∈ S` equals
`Ortholattice.sasakiProj (π ⊤)`. -/
theorem eq_sasakiProj {L : Type*} [Ortholattice L] {S : Set (L → L)} (hS : IsFullSasakiSet S)
    {π : L → L} (hπ : π ∈ S) : π = Ortholattice.sasakiProj (π ⊤) := by
  let _inst : ComplOrthomodularLattice L := ⟨fun h ↦ hS.orthomodular h⟩
  funext b
  have hadj : ∀ c : L, (π cᶜ)ᶜ = Ortholattice.sasakiHook (π ⊤) c := fun c ↦ by
    have hom := hS.orthomodular (Ortholattice.compl_anti (hS.1.apply_le_top hπ cᶜ))
    have hinf_left : (π cᶜ)ᶜ ⊓ π ⊤ = hS.proj (π ⊤) (hS.proj (π ⊤) (π cᶜ)ᶜᶜ)ᶜ :=
      (inf_comm (π cᶜ)ᶜ (π ⊤)).trans (isGLB_pair.unique (hS.isGLB_meet (π ⊤) (π cᶜ)ᶜ))
    have hmeet_c : π ⊤ ⊓ c = hS.proj (π ⊤) (hS.proj (π ⊤) cᶜ)ᶜ :=
      isGLB_pair.unique (hS.isGLB_meet (π ⊤) c)
    have hinf_eq : (π cᶜ)ᶜ ⊓ π ⊤ = π ⊤ ⊓ c := by
      rw [hinf_left, hmeet_c, ← hS.eq_proj_of_mem hπ, Ortholattice.compl_compl, hS.1.idem hπ cᶜ]
    rw [hom, Ortholattice.compl_compl, hinf_eq, Ortholattice.sasakiHook_def]
  have hiff : ∀ z : L, π b ≤ z ↔ Ortholattice.sasakiProj (π ⊤) b ≤ z := fun z ↦ by
    have hg := hS.1.gc hπ b z; dsimp only at hg; rw [hadj z] at hg
    exact hg.trans Ortholattice.sasakiProj_le_iff.symm
  exact le_antisymm ((hiff _).mpr (le_refl _)) ((hiff _).mp (le_refl _))

end IsFullSasakiSet

private lemma sasakiProj_comp_eq_left {L : Type*} [ComplOrthomodularLattice L] {x y : L}
    (h : x ≤ y) (z : L) : Ortholattice.sasakiProj x (Ortholattice.sasakiProj y z) =
      Ortholattice.sasakiProj x z := by
  have hhook : ∀ b : L,
      Ortholattice.sasakiHook y (Ortholattice.sasakiHook x b) = Ortholattice.sasakiHook x b :=
    fun b ↦ by
      rw [Ortholattice.sasakiHook_def, Ortholattice.sasakiHook_def,
        Ortholattice.inf_sup_eq_of_commutes (Ortholattice.Commutes.of_le h).symm.compl_right
          (Ortholattice.Commutes.of_le (inf_le_left.trans h)).symm,
        inf_eq_right.mpr (inf_le_left.trans h), ← sup_assoc, sup_comm yᶜ (y ⊓ xᶜ)]
      have hom : xᶜ = (y ⊓ xᶜ) ⊔ yᶜ := by
        simpa only [Ortholattice.compl_compl, inf_comm, sup_comm] using
          ComplOrthomodularLattice.orthomodular (Ortholattice.compl_anti h)
      rw [← hom, ← Ortholattice.sasakiHook_def]
  refine le_antisymm ?_ ?_
  · rw [Ortholattice.sasakiProj_le_iff, Ortholattice.sasakiProj_le_iff, hhook,
      ← Ortholattice.sasakiProj_le_iff]
  · have hle : z ≤ Ortholattice.sasakiHook y (Ortholattice.sasakiHook x
        (Ortholattice.sasakiProj x (Ortholattice.sasakiProj y z))) := by
      rw [← Ortholattice.sasakiProj_le_iff, ← Ortholattice.sasakiProj_le_iff]
    rwa [hhook, ← Ortholattice.sasakiProj_le_iff] at hle

/-- Converse of Finch's Theorem: Sasaki projections of any orthomodular lattice form a full Sasaki
set. -/
theorem complOrthomodularLattice_isFullSasakiSet_sasakiProj {L : Type*}
    [ComplOrthomodularLattice L] :
    IsFullSasakiSet (Set.range (Ortholattice.sasakiProj (L := L))) := by
  refine ⟨⟨?_, ?_, ?_⟩,
    fun x ↦ ⟨Ortholattice.sasakiProj x, ⟨x, rfl⟩, Ortholattice.sasakiProj_top x⟩⟩
  · rintro _ ⟨a, rfl⟩; exact Ortholattice.sasakiProj_mono a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hle
    rw [Ortholattice.sasakiProj_top, Ortholattice.sasakiProj_top] at hle
    funext x; exact sasakiProj_comp_eq_left hle x
  · rintro _ ⟨a, rfl⟩ x
    simpa only [Ortholattice.compl_compl] using sasakiProj_compl_sasakiProj_compl_le a xᶜ

/-- Positive witness: `Bool` admits a full Sasaki set via its lattice Sasaki projections. -/
theorem isFullSasakiSet_bool :
    IsFullSasakiSet (Set.range (Ortholattice.sasakiProj (L := Bool))) :=
  complOrthomodularLattice_isFullSasakiSet_sasakiProj

/-- Non-distributive orthomodular witness: `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` admits
a full Sasaki set of projections. -/
theorem isFullSasakiSet_closedSubmodule_fin2 :
    IsFullSasakiSet
      (Set.range (Ortholattice.sasakiProj (L := ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))))) :=
  complOrthomodularLattice_isFullSasakiSet_sasakiProj

/-- Sharpness witness: `BenzeneO6` fails Husimi's orthomodular law and admits no full Sasaki set. -/
theorem not_exists_isFullSasakiSet_benzeneO6 :
    ¬ ∃ S : Set (BenzeneO6 → BenzeneO6), IsFullSasakiSet S := by
  rintro ⟨S, hS⟩; exact Ortholattice.not_orthomodular_benzeneO6 fun _ _ hxy ↦ hS.orthomodular hxy

end FinchSasakiSets

/-! ### Closure Extensions `sasakiClosureMap` (`\barφ_A`) and Section 4 Theorems -/

section ClosureExtensions

variable {X : Type*} [Orthoset X]

/-- Extension of a map `φ : NonPerp A → A` to `OrthoClosed X`:
`B ↦ closure {φ(e) | e ∈ B ∩ NonPerp A}`. -/
def sasakiClosureMap (A : OrthoClosed X) (φ : NonPerp A → A) (B : OrthoClosed X) :
    OrthoClosed X :=
  closure {x : X | ∃ e : NonPerp A, (e : X) ∈ B ∧ (φ e : X) = x}

lemma sasakiClosureMap_def (A : OrthoClosed X) (φ : NonPerp A → A) (B : OrthoClosed X) :
    sasakiClosureMap A φ B = closure {x : X | ∃ e : NonPerp A, (e : X) ∈ B ∧ (φ e : X) = x} :=
  rfl

theorem sasakiClosureMap_le_self (A : OrthoClosed X) (φ : NonPerp A → A) (B : OrthoClosed X) :
    sasakiClosureMap A φ B ≤ A :=
  closure_le_iff.mpr fun _ ⟨e, _, heq⟩ ↦ heq ▸ (φ e).2

@[simp] theorem sasakiClosureMap_bot (A : OrthoClosed X) (φ : NonPerp A → A) :
    sasakiClosureMap A φ ⊥ = ⊥ := by
  have hem : {x : X | ∃ e : NonPerp A, (e : X) ∈ (⊥ : OrthoClosed X) ∧ (φ e : X) = x} = ∅ := by
    ext x; simp
  rw [sasakiClosureMap_def, hem, Orthoset.closure_empty]; rfl

theorem sasakiClosureMap_eq_self_of_le {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) {B : OrthoClosed X} (hBA : B ≤ A) :
    sasakiClosureMap A φ B = B := by
  have hset : {x : X | ∃ e : NonPerp A, (e : X) ∈ B ∧ (φ e : X) = x} = (B : Set X) := by
    ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun ⟨e, heB, heq⟩ ↦ by rwa [← heq, hφ.apply_of_mem (hBA heB)],
      fun hxB ↦ ⟨⟨x, mem_nonPerp_of_mem (hBA hxB)⟩, hxB, hφ.apply_mk_of_mem (hBA hxB)⟩⟩
  rw [sasakiClosureMap_def, hset, closure_coe]

@[simp] theorem sasakiClosureMap_top {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) : sasakiClosureMap A φ ⊤ = A :=
  le_antisymm (sasakiClosureMap_le_self A φ ⊤) fun a ha ↦
    subset_closure _ ⟨⟨a, mem_nonPerp_of_mem ha⟩, trivial, hφ.apply_mk_of_mem ha⟩

/-- Basic evaluation and range properties of `sasakiClosureMap A φ`. -/
theorem sasakiClosureMap_properties {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) :
    sasakiClosureMap A φ ⊥ = ⊥ ∧
    sasakiClosureMap A φ ⊤ = A ∧
    (∀ B : OrthoClosed X, sasakiClosureMap A φ B ≤ A) ∧
    (∀ B : OrthoClosed X, B ≤ A → sasakiClosureMap A φ B = B) :=
  ⟨sasakiClosureMap_bot A φ, sasakiClosureMap_top hφ,
    sasakiClosureMap_le_self A φ, fun _ hBA ↦ sasakiClosureMap_eq_self_of_le hφ hBA⟩

/-- In a point-closed orthoset, `sasakiClosureMap A φ` maps `{e}` to `{φ e}` when `e ∈ NonPerp A`
and to `⊥` when `e ∈ Aᶜ`. -/
theorem sasakiClosureMap_singleton_cases (hpc : IsPointClosed X) (A : OrthoClosed X)
    (φ : NonPerp A → A) (e : X) :
    (∀ he : e ∈ NonPerp A,
      sasakiClosureMap A φ (singletonClosed hpc e) = singletonClosed hpc (φ ⟨e, he⟩ : X)) ∧
    (e ∈ (Aᶜ : OrthoClosed X) → sasakiClosureMap A φ (singletonClosed hpc e) = ⊥) := by
  refine ⟨fun he ↦ ?_, fun hec ↦ ?_⟩
  · have hset : {x : X | ∃ u : NonPerp A, (u : X) ∈ singletonClosed hpc e ∧ (φ u : X) = x} =
        {(φ ⟨e, he⟩ : X)} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_singletonClosed_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ congrArg (fun z : NonPerp A ↦ (φ z : X)) (Subtype.ext hu),
        fun heq ↦ ⟨⟨e, he⟩, rfl, heq.symm⟩⟩
    rw [sasakiClosureMap_def, hset, singletonClosed_eq_closure]
  · have hset : {x : X | ∃ u : NonPerp A, (u : X) ∈ singletonClosed hpc e ∧ (φ u : X) = x} = ∅ :=
      by ext x; simp only [Set.mem_ofPred_eq, mem_singletonClosed_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun ⟨u, hu, _⟩ ↦ u.2 (hu ▸ hec)
    rw [sasakiClosureMap_def, hset, Orthoset.closure_empty]; rfl

/-- **Lemma 4.1**: self-adjointness of `sasakiClosureMap A φ` on `OrthoClosed X`. -/
theorem sasakiClosureMap_selfAdjoint {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) (B C : OrthoClosed X) :
    sasakiClosureMap A φ B ≤ Cᶜ ↔ B ≤ (sasakiClosureMap A φ C)ᶜ := by
  have haux : ∀ P Q : OrthoClosed X, sasakiClosureMap A φ P ≤ Qᶜ → P ≤ (sasakiClosureMap A φ Q)ᶜ :=
    fun P Q hPQ p hpP x hxQ ↦ by
      have hstep : ∀ y ∈ ({u : X | ∃ e : NonPerp A, (e : X) ∈ Q ∧ (φ e : X) = u} : Set X),
          p ⊥ₒ y := by
        rintro _ ⟨f, hfQ, rfl⟩
        by_cases hpnp : p ∈ NonPerp A
        · exact (hφ.perp_iff ⟨p, hpnp⟩ f).mp
            (hPQ (subset_closure _ ⟨⟨p, hpnp⟩, hpP, rfl⟩) f.1 hfQ)
        · rw [mem_nonPerp_iff, not_not] at hpnp; exact hpnp _ (φ f).2
      exact Orthoset.perp_symm ((hxQ : x ∈ perpSet (perpSet _)) p hstep)
  refine ⟨haux B C, fun hBC ↦ ?_⟩
  rw [Ortholattice.le_compl_iff_le_compl] at hBC ⊢; exact haux C B hBC

/-- **Lemma 4.2**: `sasakiClosureMap A φ` preserves arbitrary joins (`sSup` and `iSup`). -/
theorem sasakiClosureMap_preserves_joins {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) :
    (∀ (S : Set (OrthoClosed X)),
      sasakiClosureMap A φ (sSup S) = sSup (sasakiClosureMap A φ '' S)) ∧
    (∀ {ι : Sort*} (f : ι → OrthoClosed X),
      sasakiClosureMap A φ (⨆ i, f i) = ⨆ i, sasakiClosureMap A φ (f i)) := by
  have hsSup : ∀ S : Set (OrthoClosed X),
      sasakiClosureMap A φ (sSup S) = sSup (sasakiClosureMap A φ '' S) := fun S ↦ by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [← Ortholattice.compl_compl (sSup (sasakiClosureMap A φ '' S)),
        sasakiClosureMap_selfAdjoint hφ]
      refine sSup_le fun B hBS ↦ ?_
      rw [← sasakiClosureMap_selfAdjoint hφ, Ortholattice.compl_compl]; exact le_sSup ⟨B, hBS, rfl⟩
    · rintro _ ⟨B, hBS, rfl⟩
      exact closure_mono fun _ ⟨e, heB, heq⟩ ↦ ⟨e, (le_sSup hBS) heB, heq⟩
  refine ⟨hsSup, fun f ↦ ?_⟩
  change sasakiClosureMap A φ (sSup (Set.range f)) = sSup (Set.range (sasakiClosureMap A φ ∘ f))
  rw [hsSup (Set.range f), Set.range_comp]

/-- **Lemma 4.3**: `sasakiClosureMap` determines inclusion order on `OrthoClosed X`. -/
theorem sasakiClosureMap_determines_order {A B : OrthoClosed X} {φA : NonPerp A → A}
    {φB : NonPerp B → B} (hφA : IsSasakiMap A φA) (hφB : IsSasakiMap B φB) :
    (sasakiClosureMap A φA ∘ sasakiClosureMap B φB = sasakiClosureMap A φA ↔
      sasakiClosureMap B φB ∘ sasakiClosureMap A φA = sasakiClosureMap A φA) ∧
    (sasakiClosureMap B φB ∘ sasakiClosureMap A φA = sasakiClosureMap A φA ↔ A ≤ B) := by
  have h_eq : ∀ f g : OrthoClosed X → OrthoClosed X,
      (∀ P Q : OrthoClosed X, f P ≤ Qᶜ ↔ g P ≤ Qᶜ) → f = g := fun f g hfg ↦ funext fun P ↦
    le_antisymm (by simpa only [Ortholattice.compl_compl] using (hfg P (g P)ᶜ).mpr (by simp))
      (by simpa only [Ortholattice.compl_compl] using (hfg P (f P)ᶜ).mp (by simp))
  have hadj :
      sasakiClosureMap A φA ∘ sasakiClosureMap B φB = sasakiClosureMap A φA ↔
      sasakiClosureMap B φB ∘ sasakiClosureMap A φA = sasakiClosureMap A φA :=
    ⟨fun hEq ↦ h_eq _ _ fun P Q ↦ by
        calc sasakiClosureMap B φB (sasakiClosureMap A φA P) ≤ Qᶜ
          _ ↔ sasakiClosureMap A φA P ≤ (sasakiClosureMap B φB Q)ᶜ :=
              sasakiClosureMap_selfAdjoint hφB _ _
          _ ↔ P ≤ (sasakiClosureMap A φA (sasakiClosureMap B φB Q))ᶜ :=
              sasakiClosureMap_selfAdjoint hφA _ _
          _ ↔ P ≤ (sasakiClosureMap A φA Q)ᶜ := by rw [← Function.comp_apply
              (f := sasakiClosureMap A φA) (g := sasakiClosureMap B φB), hEq]
          _ ↔ sasakiClosureMap A φA P ≤ Qᶜ := (sasakiClosureMap_selfAdjoint hφA _ _).symm,
     fun hEq ↦ h_eq _ _ fun P Q ↦ by
        calc sasakiClosureMap A φA (sasakiClosureMap B φB P) ≤ Qᶜ
          _ ↔ sasakiClosureMap B φB P ≤ (sasakiClosureMap A φA Q)ᶜ :=
              sasakiClosureMap_selfAdjoint hφA _ _
          _ ↔ P ≤ (sasakiClosureMap B φB (sasakiClosureMap A φA Q))ᶜ :=
              sasakiClosureMap_selfAdjoint hφB _ _
          _ ↔ P ≤ (sasakiClosureMap A φA Q)ᶜ := by rw [← Function.comp_apply
              (f := sasakiClosureMap B φB) (g := sasakiClosureMap A φA), hEq]
          _ ↔ sasakiClosureMap A φA P ≤ Qᶜ := (sasakiClosureMap_selfAdjoint hφA _ _).symm⟩
  refine ⟨hadj, ⟨fun h ↦ ?_, fun hAB ↦ funext fun C ↦
    sasakiClosureMap_eq_self_of_le hφB ((sasakiClosureMap_le_self A φA C).trans hAB)⟩⟩
  have htop : sasakiClosureMap B φB (sasakiClosureMap A φA ⊤) = sasakiClosureMap A φA ⊤ :=
    congrFun h ⊤
  rw [sasakiClosureMap_top hφA] at htop; rw [← htop]; exact sasakiClosureMap_le_self B φB A

/-- **Proposition 4.4 & Finch's Theorem**: for any family of Sasaki maps `φ A`, the extensions
`sasakiClosureMap A (φ A)` form a full Sasaki set on `OrthoClosed X`, so `OrthoClosed X` is
orthomodular (`IsDaceySpace X`) and each `sasakiClosureMap A (φ A)` equals
`Ortholattice.sasakiProj A`. -/
theorem sasakiClosureMap_isFullSasakiSet (φ : ∀ A : OrthoClosed X, NonPerp A → A)
    (hφ : ∀ A : OrthoClosed X, IsSasakiMap A (φ A)) :
    (∀ A : OrthoClosed X, Monotone (sasakiClosureMap A (φ A))) ∧
    (∀ A B : OrthoClosed X,
      sasakiClosureMap A (φ A) ⊤ ≤ sasakiClosureMap B (φ B) ⊤ →
        sasakiClosureMap A (φ A) ∘ sasakiClosureMap B (φ B) = sasakiClosureMap A (φ A)) ∧
    (∀ A B : OrthoClosed X,
      sasakiClosureMap A (φ A) (sasakiClosureMap A (φ A) B)ᶜ ≤ Bᶜ) ∧
    IsFullSasakiSet (Set.range fun A : OrthoClosed X ↦ sasakiClosureMap A (φ A)) ∧
    IsDaceySpace X ∧
    ∀ A : OrthoClosed X, sasakiClosureMap A (φ A) = Ortholattice.sasakiProj A := by
  have hmono : ∀ A : OrthoClosed X, Monotone (sasakiClosureMap A (φ A)) :=
    fun A _ _ hBC ↦ closure_mono fun _ ⟨e, heB, heq⟩ ↦ ⟨e, hBC heB, heq⟩
  have hcomp : ∀ A B : OrthoClosed X,
      sasakiClosureMap A (φ A) ⊤ ≤ sasakiClosureMap B (φ B) ⊤ →
        sasakiClosureMap A (φ A) ∘ sasakiClosureMap B (φ B) = sasakiClosureMap A (φ A) :=
    fun A B hle ↦ by
      rw [sasakiClosureMap_top (hφ A), sasakiClosureMap_top (hφ B)] at hle
      exact (sasakiClosureMap_determines_order (hφ A) (hφ B)).1.mpr
        ((sasakiClosureMap_determines_order (hφ A) (hφ B)).2.mpr hle)
  have hsa : ∀ A B : OrthoClosed X,
      sasakiClosureMap A (φ A) (sasakiClosureMap A (φ A) B)ᶜ ≤ Bᶜ :=
    fun A B ↦ (sasakiClosureMap_selfAdjoint (hφ A) _ _).mpr le_rfl
  have hfull :
      IsFullSasakiSet (Set.range fun A : OrthoClosed X ↦ sasakiClosureMap A (φ A)) :=
    ⟨⟨by rintro _ ⟨A, rfl⟩; exact hmono A,
      by rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hle; exact hcomp A B hle,
      by rintro _ ⟨A, rfl⟩ C; exact hsa A C⟩,
     fun A ↦ ⟨sasakiClosureMap A (φ A), ⟨A, rfl⟩, sasakiClosureMap_top (hφ A)⟩⟩
  refine ⟨hmono, hcomp, hsa, hfull, fun _ _ hxy ↦ hfull.orthomodular hxy, fun A ↦ ?_⟩
  have heq := hfull.eq_sasakiProj ⟨A, rfl⟩
  simpa only [sasakiClosureMap_top (hφ A)] using heq

/-- One-to-one correspondence on `OrthoClosed X`: `A ↦ \barφ_A` is injective because
`\barφ_A(⊤) = A` (`main.tex:621`). -/
theorem sasakiClosureMap_injective (φ : ∀ A : OrthoClosed X, NonPerp A → A)
    (hφ : ∀ A : OrthoClosed X, IsSasakiMap A (φ A)) :
    Function.Injective (fun A : OrthoClosed X ↦ sasakiClosureMap A (φ A)) := fun A B hEq ↦ by
  have htop : sasakiClosureMap A (φ A) ⊤ = sasakiClosureMap B (φ B) ⊤ := congrFun hEq ⊤
  simpa only [sasakiClosureMap_top (hφ A), sasakiClosureMap_top (hφ B)] using htop

/-- Direct `(hX : IsSasakiSpace X)` corollary of Proposition 4.4: choosing one Sasaki map
`φ_A` per `A : OrthoClosed X` yields an injective correspondence `A ↦ \barφ_A` forming a full
Sasaki set of projections on `OrthoClosed X`, recovering `IsDaceySpace X` and
`\barφ_A = Ortholattice.sasakiProj A`. -/
theorem isSasakiSpace_sasakiClosureMap_fullSasakiSet (hX : IsSasakiSpace X) :
    ∃ φ : ∀ A : OrthoClosed X, NonPerp A → A,
      (∀ A : OrthoClosed X, IsSasakiMap A (φ A)) ∧
      Function.Injective (fun A : OrthoClosed X ↦ sasakiClosureMap A (φ A)) ∧
      IsFullSasakiSet (Set.range fun A : OrthoClosed X ↦ sasakiClosureMap A (φ A)) ∧
      IsDaceySpace X ∧
      ∀ A : OrthoClosed X, sasakiClosureMap A (φ A) = Ortholattice.sasakiProj A := by
  let φ : ∀ A : OrthoClosed X, NonPerp A → A := fun A ↦ Classical.choose (hX A)
  have hφ : ∀ A : OrthoClosed X, IsSasakiMap A (φ A) := fun A ↦ Classical.choose_spec (hX A)
  have hfull := sasakiClosureMap_isFullSasakiSet φ hφ
  exact ⟨φ, hφ, sasakiClosureMap_injective φ hφ, hfull.2.2.2.1, hfull.2.2.2.2.1, hfull.2.2.2.2.2⟩

end ClosureExtensions

end Papers.arxiv_2207_09148
