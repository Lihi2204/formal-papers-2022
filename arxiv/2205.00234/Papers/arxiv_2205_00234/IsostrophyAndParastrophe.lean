module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00234.Defs
import Mathlib.Tactic.FinCases

/-!
# $\sigma$-A-Nuclei Under Isostrophy and Parastrophy

Formalization of connections between $\sigma$-A-nuclei (and component sets) of a quasigroup and
those of its isostrophic and parastrophic images from `arXiv:2205.00234` (Sections 2–3):
-  (Table 2, lines 245–266): `sigmaANucleusComp_isostrophe_one`,
  `aNucleusCompSubgroupEquiv`, `table2_row_*`.
-  (Theorem 4, lines 666–762): `sigmaANucleus_isostrophe_eq_of_triple_eq`,
  `sigmaANucleus_isostrophe_eq_iff` (sharp repaired `iff`), `sigmaANucleusComp_isostrophe`,
  `thm4_left`, `thm4_right`, `thm4_mid`.
-  (Table 5, lines 768–797): `table5_row_*`.
- Corollary (lines 799–804): `sigmaANucleusEquiv`, `sigmaANucleusCompEquiv`,
  `corollary_sigmaANucleusComp_equiv`.
-  (Theorem 5, lines 818–899): `sigmaANucleus_parastrophe`,
  `sigmaANucleusComp_parastrophe`, `thm5_left`, `thm5_right`, `thm5_mid`.
-  (Table 6, lines 906–1042): `table6Entry`, `table6Entry_eq`, `table6_eq`.
-/

public section

namespace Papers.arxiv_2205_00234

open scoped Pointwise

section Helpers

private theorem mem_conj_set_iff {G : Type*} [Group G] (a b : G) (S : Set G) (x : G) :
    x ∈ ({a⁻¹} * S * {b} : Set G) ↔ a * x * b⁻¹ ∈ S := by
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl, y, hy, rfl⟩, _, rfl, rfl⟩
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hy
  · intro hx
    refine ⟨a⁻¹ * (a * x * b⁻¹), ⟨a⁻¹, rfl, a * x * b⁻¹, hx, rfl⟩, b, rfl, ?_⟩
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

private theorem conj_set_eq_empty_iff {G : Type*} [Group G] (a b : G) (S : Set G) :
    ({a⁻¹} * S * {b} : Set G) = ∅ ↔ S = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_conj_set_iff]
  refine ⟨fun h y hy ↦ h (a⁻¹ * y * b) ?_, fun h x hx ↦ h _ hx⟩
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hy

private theorem conj_set_empty {G : Type*} [Group G] (a b : G) :
    ({a⁻¹} * (∅ : Set G) * {b} : Set G) = ∅ :=
  (conj_set_eq_empty_iff a b ∅).mpr rfl

private theorem singleton_one_mul_singleton_one {G : Type*} [Group G] (S : Set G) :
    ({(1 : G)} * S * {(1 : G)} : Set G) = S := by
  ext x; rw [← inv_one, mem_conj_set_iff]; simp only [inv_one, one_mul, mul_one]

private theorem conj_perm_eq_iff {G : Type*} [Group G] (a b c : G) :
    a * b * a⁻¹ = a * c * a⁻¹ ↔ b = c :=
  ⟨fun h ↦ mul_left_cancel (mul_right_cancel h), fun h ↦ h ▸ rfl⟩

private theorem conj_eq_one_iff {G : Type*} [Group G] (a x : G) : a * x * a⁻¹ = 1 ↔ x = 1 := by
  simpa only [mul_one, mul_inv_cancel] using conj_perm_eq_iff a x 1

private inductive P3 | e | s12 | s13 | s23 | c123 | c132 deriving DecidableEq

private def P3.toPerm3 : P3 → Perm3
  | .e => 1 | .s12 => perm12 | .s13 => perm13
  | .s23 => perm23 | .c123 => perm123 | .c132 => perm132

private def P3.inv : P3 → P3 | .c123 => .c132 | .c132 => .c123 | a => a

private def P3.act : P3 → Fin 3 → Fin 3
  | .e, i => i
  | .s12, 0 => 1 | .s12, 1 => 0 | .s12, 2 => 2 | .s13, 0 => 2 | .s13, 1 => 1 | .s13, 2 => 0
  | .s23, 0 => 0 | .s23, 1 => 2 | .s23, 2 => 1 | .c123, 0 => 1 | .c123, 1 => 2 | .c123, 2 => 0
  | .c132, 0 => 2 | .c132, 1 => 0 | .c132, 2 => 1

private def P3.mul : P3 → P3 → P3
  | .e, b => b | a, .e => a
  | .s12, .s12 => .e | .s12, .s13 => .c123 | .s12, .s23 => .c132
  | .s12, .c123 => .s13 | .s12, .c132 => .s23
  | .s13, .s12 => .c132 | .s13, .s13 => .e | .s13, .s23 => .c123
  | .s13, .c123 => .s23 | .s13, .c132 => .s12
  | .s23, .s12 => .c123 | .s23, .s13 => .c132 | .s23, .s23 => .e
  | .s23, .c123 => .s12 | .s23, .c132 => .s13
  | .c123, .s12 => .s23 | .c123, .s13 => .s12 | .c123, .s23 => .s13
  | .c123, .c123 => .c132 | .c123, .c132 => .e
  | .c132, .s12 => .s13 | .c132, .s13 => .s23 | .c132, .s23 => .s12
  | .c132, .c123 => .e | .c132, .c132 => .c123

private theorem P3.toPerm3_inv (a : P3) : a.toPerm3⁻¹ = a.inv.toPerm3 := by
  cases a <;> simp [P3.toPerm3, P3.inv]

private theorem P3.toPerm3_act (a : P3) (i : Fin 3) : a.toPerm3.unop i = a.act i := by
  cases a <;> fin_cases i <;> simp [P3.toPerm3, P3.act]

private theorem P3.toPerm3_mul (a b : P3) : a.toPerm3 * b.toPerm3 = (a.mul b).toPerm3 := by
  apply perm3_ext <;>
    · rw [perm3_mul_unop_apply, P3.toPerm3_act, P3.toPerm3_act, P3.toPerm3_act]
      cases a <;> cases b <;> rfl

private theorem P3.toPerm3_conj (t s : P3) :
    t.toPerm3 * s.toPerm3 * t.toPerm3⁻¹ = (t.mul (s.mul t.inv)).toPerm3 := by
  rw [P3.toPerm3_inv, P3.toPerm3_mul, P3.toPerm3_mul]; congr 1; cases t <;> cases s <;> rfl

private def kindOfIdx : Fin 3 → NucleusKind | 0 => .right | 1 => .left | 2 => .mid
private def kindIdx : NucleusKind → Fin 3 | .right => 0 | .left => 1 | .mid => 2

private theorem ofFixedIdx_eq_kindOfIdx (i : Fin 3) : NucleusKind.ofFixedIdx i = kindOfIdx i := by
  fin_cases i <;> simp [kindOfIdx]

private theorem kind_fixedIdx_eq (u : NucleusKind) : u.fixedIdx = kindIdx u := by
  cases u <;> simp [kindIdx]

end Helpers

/-! ### Theorem 4: $\sigma$-A-Nuclei of Isostrophic Images -/

section Theorem4

variable {Q : Type*}

/-- Theorem 4, sufficient condition: if
$\alpha_{\sigma^{-1}(u.\mathrm{fixedIdx})} = \alpha_{u.\mathrm{fixedIdx}}$, then
$\prescript{\sigma}{}N_u^\circ = \theta^{-1} \prescript{\tau \sigma \tau^{-1}}{} N_v^\ast \theta$.
-/
theorem sigmaANucleus_isostrophe_eq_of_triple_eq (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ : Perm3) (u : NucleusKind)
    (hfix : θ.triple (σ⁻¹.unop u.fixedIdx) = θ.triple u.fixedIdx) :
    sigmaANucleus (isostrophe q θ) σ u =
      {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) * {θ} := by
  ext φ
  rw [mem_conj_set_iff, mem_sigmaANucleus_iff, mem_sigmaANucleus_iff,
    ← mem_autostrophySubgroup_isostrophe_iff, Isostrophism.conj_perm, conj_perm_eq_iff,
    NucleusKind.fixedIdx_ofFixedIdx, Isostrophism.conj_triple_apply_inv]
  constructor
  · rintro ⟨hmem, rfl, htr⟩; exact ⟨hmem, rfl, by rw [hfix, htr, mul_one, mul_inv_cancel]⟩
  · rintro ⟨hmem, hperm, htr⟩
    exact ⟨hmem, hperm, by rw [hperm, hfix, conj_eq_one_iff] at htr; exact htr⟩

/-- Specialization of `sigmaANucleus_isostrophe_eq_of_triple_eq` when $\sigma^{-1}$ fixes
$u.\mathrm{fixedIdx}$. -/
theorem sigmaANucleus_isostrophe_eq_of_fix (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ : Perm3) (u : NucleusKind) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx) :
    sigmaANucleus (isostrophe q θ) σ u =
      {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) * {θ} :=
  sigmaANucleus_isostrophe_eq_of_triple_eq q θ σ u (congrArg θ.triple hfix)

/-- Theorem 4: sharp repaired necessary-and-sufficient characterization.
-/
theorem sigmaANucleus_isostrophe_eq_iff (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3)
    (u : NucleusKind) :
    sigmaANucleus (isostrophe q θ) σ u =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
          (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) * {θ} ↔
      θ.triple (σ⁻¹.unop u.fixedIdx) = θ.triple u.fixedIdx ∨
        (sigmaANucleus (isostrophe q θ) σ u = ∅ ∧
          sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
            (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) = ∅) := by
  constructor
  · intro heq
    by_cases hE : sigmaANucleus (isostrophe q θ) σ u = ∅
    · exact Or.inr ⟨hE, (conj_set_eq_empty_iff θ θ _).mp (hE ▸ heq).symm⟩
    · obtain ⟨φ, hφ⟩ := Set.nonempty_iff_ne_empty.mpr hE
      have hφ' := heq ▸ hφ
      rw [mem_conj_set_iff, mem_sigmaANucleus_iff, NucleusKind.fixedIdx_ofFixedIdx,
        Isostrophism.conj_triple_apply_inv] at hφ'
      rw [mem_sigmaANucleus_iff] at hφ
      have h1 := hφ'.2.2; rw [hφ.2.1, hφ.2.2, mul_one, mul_inv_eq_one] at h1
      exact Or.inl h1
  · rintro (hfix | ⟨hS, hT⟩)
    · exact sigmaANucleus_isostrophe_eq_of_triple_eq q θ σ u hfix
    · rw [hS, hT, conj_set_empty]

/-- Component-set transformation for Theorem 4. -/
theorem sigmaANucleusComp_isostrophe (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3)
    (u : NucleusKind) (i : Fin 3)
    (hfix : θ.triple (σ⁻¹.unop u.fixedIdx) = θ.triple u.fixedIdx) :
    sigmaANucleusComp (isostrophe q θ) σ u i =
      {(θ.triple (σ⁻¹.unop i))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹)
          (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) (θ.perm⁻¹.unop i) *
        {θ.triple i} := by
  have hnuc := sigmaANucleus_isostrophe_eq_of_triple_eq q θ σ u hfix
  ext f
  rw [mem_conj_set_iff, mem_sigmaANucleusComp_iff, mem_sigmaANucleusComp_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hperm : φ.perm = σ := ((mem_sigmaANucleus_iff _ _ _ _).mp hφ).2.1
    have hφ' := hnuc ▸ hφ; rw [mem_conj_set_iff] at hφ'
    exact ⟨θ * φ * θ⁻¹, hφ', by rw [Isostrophism.conj_triple_apply_inv, hperm]⟩
  · rintro ⟨ψ, hψ, htriple⟩
    have hφ : θ⁻¹ * ψ * θ ∈ sigmaANucleus (isostrophe q θ) σ u := by
      rw [hnuc, mem_conj_set_iff]
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hψ
    have hperm : (θ⁻¹ * ψ * θ).perm = σ := ((mem_sigmaANucleus_iff _ _ _ _).mp hφ).2.1
    refine ⟨θ⁻¹ * ψ * θ, hφ, ?_⟩
    rw [Isostrophism.inv_conj_triple, hperm, htriple]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

private theorem thm4_aux (q : Quasigroup Q) (θ : Isostrophism Q) (σ τ₀ : Perm3)
    (u : NucleusKind) (k i₁ i₂ : Fin 3) (hk : u.fixedIdx = k)
    (hfix : σ = 1 ∨ σ = τ₀ → σ⁻¹.unop k = k) :
    let v := NucleusKind.ofFixedIdx (θ.perm⁻¹.unop k)
    ((θ.perm⁻¹.unop k = 0 → v = .right) ∧
      (θ.perm⁻¹.unop k = 1 → v = .left) ∧ (θ.perm⁻¹.unop k = 2 → v = .mid)) ∧
    (sigmaANucleus (isostrophe q θ) σ u =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ↔
      θ.triple (σ⁻¹.unop k) = θ.triple k ∨
        (sigmaANucleus (isostrophe q θ) σ u = ∅ ∧
          sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v = ∅)) ∧
    ((σ = 1 ∨ σ = τ₀) →
      sigmaANucleus (isostrophe q θ) σ u =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ∧
      sigmaANucleusComp (isostrophe q θ) σ u i₁ = {(θ.triple (σ⁻¹.unop i₁))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop i₁) * {θ.triple i₁} ∧
      sigmaANucleusComp (isostrophe q θ) σ u i₂ = {(θ.triple (σ⁻¹.unop i₂))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop i₂) * {θ.triple i₂}) := by
  subst hk
  refine ⟨⟨fun h ↦ by rw [h, NucleusKind.ofFixedIdx_0],
    fun h ↦ by rw [h, NucleusKind.ofFixedIdx_1], fun h ↦ by rw [h, NucleusKind.ofFixedIdx_2]⟩,
    sigmaANucleus_isostrophe_eq_iff q θ σ u, fun hσ ↦ ?_⟩
  have htr := congrArg θ.triple (hfix hσ)
  exact ⟨sigmaANucleus_isostrophe_eq_of_triple_eq q θ σ u htr,
    sigmaANucleusComp_isostrophe q θ σ u i₁ htr,
    sigmaANucleusComp_isostrophe q θ σ u i₂ htr⟩

/-- Theorem 4(1) (, left $\sigma$-A-nucleus, lines 669–678). -/
theorem thm4_left (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3) :
    let v := NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 1)
    ((θ.perm⁻¹.unop 1 = 0 → v = .right) ∧
      (θ.perm⁻¹.unop 1 = 1 → v = .left) ∧ (θ.perm⁻¹.unop 1 = 2 → v = .mid)) ∧
    (sigmaANucleus (isostrophe q θ) σ .left =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ↔
      θ.triple (σ⁻¹.unop 1) = θ.triple 1 ∨
        (sigmaANucleus (isostrophe q θ) σ .left = ∅ ∧
          sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v = ∅)) ∧
    ((σ = 1 ∨ σ = perm13) →
      sigmaANucleus (isostrophe q θ) σ .left =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ∧
      sigmaANucleusComp (isostrophe q θ) σ .left 0 = {(θ.triple (σ⁻¹.unop 0))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 0) * {θ.triple 0} ∧
      sigmaANucleusComp (isostrophe q θ) σ .left 2 = {(θ.triple (σ⁻¹.unop 2))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 2) * {θ.triple 2}) :=
  thm4_aux q θ σ perm13 .left 1 0 2 NucleusKind.fixedIdx_left fun h ↦
    (perm3_inv_fix_iff σ 1).mpr ((perm3_fix_1_iff σ).mpr h)

/-- Theorem 4(2) (, right $\sigma$-A-nucleus, lines 680–688). -/
theorem thm4_right (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3) :
    let v := NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 0)
    ((θ.perm⁻¹.unop 0 = 0 → v = .right) ∧
      (θ.perm⁻¹.unop 0 = 1 → v = .left) ∧ (θ.perm⁻¹.unop 0 = 2 → v = .mid)) ∧
    (sigmaANucleus (isostrophe q θ) σ .right =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ↔
      θ.triple (σ⁻¹.unop 0) = θ.triple 0 ∨
        (sigmaANucleus (isostrophe q θ) σ .right = ∅ ∧
          sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v = ∅)) ∧
    ((σ = 1 ∨ σ = perm23) →
      sigmaANucleus (isostrophe q θ) σ .right =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ∧
      sigmaANucleusComp (isostrophe q θ) σ .right 1 = {(θ.triple (σ⁻¹.unop 1))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 1) * {θ.triple 1} ∧
      sigmaANucleusComp (isostrophe q θ) σ .right 2 = {(θ.triple (σ⁻¹.unop 2))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 2) * {θ.triple 2}) :=
  thm4_aux q θ σ perm23 .right 0 1 2 NucleusKind.fixedIdx_right fun h ↦
    (perm3_inv_fix_iff σ 0).mpr ((perm3_fix_0_iff σ).mpr h)

/-- Theorem 4(3) (, middle $\sigma$-A-nucleus, lines 690–698). -/
theorem thm4_mid (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3) :
    let v := NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 2)
    ((θ.perm⁻¹.unop 2 = 0 → v = .right) ∧
      (θ.perm⁻¹.unop 2 = 1 → v = .left) ∧ (θ.perm⁻¹.unop 2 = 2 → v = .mid)) ∧
    (sigmaANucleus (isostrophe q θ) σ .mid =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ↔
      θ.triple (σ⁻¹.unop 2) = θ.triple 2 ∨
        (sigmaANucleus (isostrophe q θ) σ .mid = ∅ ∧
          sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v = ∅)) ∧
    ((σ = 1 ∨ σ = perm12) →
      sigmaANucleus (isostrophe q θ) σ .mid =
        {θ⁻¹} * sigmaANucleus q (θ.perm * σ * θ.perm⁻¹) v * {θ} ∧
      sigmaANucleusComp (isostrophe q θ) σ .mid 0 = {(θ.triple (σ⁻¹.unop 0))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 0) * {θ.triple 0} ∧
      sigmaANucleusComp (isostrophe q θ) σ .mid 1 = {(θ.triple (σ⁻¹.unop 1))⁻¹} *
        sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹) v (θ.perm⁻¹.unop 1) * {θ.triple 1}) :=
  thm4_aux q θ σ perm12 .mid 2 0 1 NucleusKind.fixedIdx_mid fun h ↦
    (perm3_inv_fix_iff σ 2).mpr ((perm3_fix_2_iff σ).mpr h)

end Theorem4

/-! ### Table 2 and A-Nucleus Component Subgroup Isomorphism ($\sigma = \varepsilon$) -/

section Table2

variable {Q : Type*}

/-- Component-set transformation at $\sigma = \varepsilon$ (Table 2, ). -/
theorem sigmaANucleusComp_isostrophe_one (q : Quasigroup Q) (θ : Isostrophism Q)
    (u : NucleusKind) (i : Fin 3) :
    sigmaANucleusComp (isostrophe q θ) 1 u i =
      {(θ.triple i)⁻¹} *
        sigmaANucleusComp q 1 (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))
          (θ.perm⁻¹.unop i) *
        {θ.triple i} := by
  simpa only [inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, mul_one, mul_inv_cancel]
    using sigmaANucleusComp_isostrophe q θ 1 u i rfl

/-- Subgroup isomorphism of A-nucleus components under isostrophy ($\sigma = \varepsilon$). -/
def aNucleusCompSubgroupEquiv (q : Quasigroup Q) (θ : Isostrophism Q)
    (u : NucleusKind) (i : Fin 3) :
    aNucleusCompSubgroup (isostrophe q θ) u i ≃*
      aNucleusCompSubgroup q (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))
        (θ.perm⁻¹.unop i) where
  toFun f := ⟨θ.triple i * f.1 * (θ.triple i)⁻¹, by
    have hf : f.1 ∈ (aNucleusCompSubgroup (isostrophe q θ) u i : Set (RPerm Q)) := f.2
    rw [coe_aNucleusCompSubgroup, sigmaANucleusComp_isostrophe_one, mem_conj_set_iff] at hf
    change _ ∈ (aNucleusCompSubgroup q _ _ : Set (RPerm Q))
    rw [coe_aNucleusCompSubgroup]; exact hf⟩
  invFun g := ⟨(θ.triple i)⁻¹ * g.1 * θ.triple i, by
    have hg : g.1 ∈ (aNucleusCompSubgroup q (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))
      (θ.perm⁻¹.unop i) : Set (RPerm Q)) := g.2
    rw [coe_aNucleusCompSubgroup] at hg
    change _ ∈ (aNucleusCompSubgroup (isostrophe q θ) u i : Set (RPerm Q))
    rw [coe_aNucleusCompSubgroup, sigmaANucleusComp_isostrophe_one q θ u i, mem_conj_set_iff]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hg⟩
  left_inv f := by ext : 1; simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  right_inv g := by ext : 1; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  map_mul' f₁ f₂ := by ext : 1; simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]

theorem aNucleusCompSubgroupEquiv_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (u : NucleusKind) (i : Fin 3) (f : aNucleusCompSubgroup (isostrophe q θ) u i) :
    (aNucleusCompSubgroupEquiv q θ u i f : RPerm Q) = θ.triple i * f.1 * (θ.triple i)⁻¹ := (rfl)

theorem aNucleusCompSubgroupEquiv_symm_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (u : NucleusKind) (i : Fin 3)
    (g : aNucleusCompSubgroup q (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))
      (θ.perm⁻¹.unop i)) :
    ((aNucleusCompSubgroupEquiv q θ u i).symm g : RPerm Q) =
      (θ.triple i)⁻¹ * g.1 * θ.triple i := (rfl)

private theorem table2_step (q : Quasigroup Q) (t : P3) (R : Fin 3 → RPerm Q)
    (u v : NucleusKind) (i j : Fin 3)
    (hv : kindOfIdx (t.inv.act (kindIdx u)) = v := by rfl) (hj : t.inv.act i = j := by rfl) :
    sigmaANucleusComp (isostrophe q ⟨t.toPerm3, R⟩) 1 u i =
      {(R i)⁻¹} * sigmaANucleusComp q 1 v j * {R i} := by
  rw [sigmaANucleusComp_isostrophe_one]; dsimp only
  rw [P3.toPerm3_inv, P3.toPerm3_act, P3.toPerm3_act, kind_fixedIdx_eq, ofFixedIdx_eq_kindOfIdx,
    hv, hj]

/-- Table 2 (, row 1, line 252): $\prescript{}{1} N_l^\circ$. -/
theorem table2_row_left_0 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .left 0
    let C := fun v j ↦ {α⁻¹} * sigmaANucleusComp q 1 v j * {α}
    L 1 = C .left 0 ∧ L perm12 = C .right 1 ∧ L perm13 = C .left 2 ∧
    L perm23 = C .mid 0 ∧ L perm132 = C .mid 1 ∧ L perm123 = C .right 2 :=
  ⟨table2_step q .e _ .left .left 0 0, table2_step q .s12 _ .left .right 0 1,
   table2_step q .s13 _ .left .left 0 2, table2_step q .s23 _ .left .mid 0 0,
   table2_step q .c132 _ .left .mid 0 1, table2_step q .c123 _ .left .right 0 2⟩

/-- Table 2 (, row 2, line 254): $\prescript{}{3} N_l^\circ$. -/
theorem table2_row_left_2 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .left 2
    let C := fun v j ↦ {γ⁻¹} * sigmaANucleusComp q 1 v j * {γ}
    L 1 = C .left 2 ∧ L perm12 = C .right 2 ∧ L perm13 = C .left 0 ∧
    L perm23 = C .mid 1 ∧ L perm132 = C .mid 0 ∧ L perm123 = C .right 1 :=
  ⟨table2_step q .e _ .left .left 2 2, table2_step q .s12 _ .left .right 2 2,
   table2_step q .s13 _ .left .left 2 0, table2_step q .s23 _ .left .mid 2 1,
   table2_step q .c132 _ .left .mid 2 0, table2_step q .c123 _ .left .right 2 1⟩

/-- Table 2 (, row 3, line 256): $\prescript{}{2} N_r^\circ$. -/
theorem table2_row_right_1 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .right 1
    let C := fun v j ↦ {β⁻¹} * sigmaANucleusComp q 1 v j * {β}
    L 1 = C .right 1 ∧ L perm12 = C .left 0 ∧ L perm13 = C .mid 1 ∧
    L perm23 = C .right 2 ∧ L perm132 = C .left 2 ∧ L perm123 = C .mid 0 :=
  ⟨table2_step q .e _ .right .right 1 1, table2_step q .s12 _ .right .left 1 0,
   table2_step q .s13 _ .right .mid 1 1, table2_step q .s23 _ .right .right 1 2,
   table2_step q .c132 _ .right .left 1 2, table2_step q .c123 _ .right .mid 1 0⟩

/-- Table 2 (, row 4, line 258): $\prescript{}{3} N_r^\circ$. -/
theorem table2_row_right_2 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .right 2
    let C := fun v j ↦ {γ⁻¹} * sigmaANucleusComp q 1 v j * {γ}
    L 1 = C .right 2 ∧ L perm12 = C .left 2 ∧ L perm13 = C .mid 0 ∧
    L perm23 = C .right 1 ∧ L perm132 = C .left 0 ∧ L perm123 = C .mid 1 :=
  ⟨table2_step q .e _ .right .right 2 2, table2_step q .s12 _ .right .left 2 2,
   table2_step q .s13 _ .right .mid 2 0, table2_step q .s23 _ .right .right 2 1,
   table2_step q .c132 _ .right .left 2 0, table2_step q .c123 _ .right .mid 2 1⟩

/-- Table 2 (, row 5, line 260): $\prescript{}{1} N_m^\circ$. -/
theorem table2_row_mid_0 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .mid 0
    let C := fun v j ↦ {α⁻¹} * sigmaANucleusComp q 1 v j * {α}
    L 1 = C .mid 0 ∧ L perm12 = C .mid 1 ∧ L perm13 = C .right 2 ∧
    L perm23 = C .left 0 ∧ L perm132 = C .right 1 ∧ L perm123 = C .left 2 :=
  ⟨table2_step q .e _ .mid .mid 0 0, table2_step q .s12 _ .mid .mid 0 1,
   table2_step q .s13 _ .mid .right 0 2, table2_step q .s23 _ .mid .left 0 0,
   table2_step q .c132 _ .mid .right 0 1, table2_step q .c123 _ .mid .left 0 2⟩

/-- Table 2 (, row 6, line 262): $\prescript{}{2} N_m^\circ$. -/
theorem table2_row_mid_1 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) 1 .mid 1
    let C := fun v j ↦ {β⁻¹} * sigmaANucleusComp q 1 v j * {β}
    L 1 = C .mid 1 ∧ L perm12 = C .mid 0 ∧ L perm13 = C .right 1 ∧
    L perm23 = C .left 2 ∧ L perm132 = C .right 2 ∧ L perm123 = C .left 0 :=
  ⟨table2_step q .e _ .mid .mid 1 1, table2_step q .s12 _ .mid .mid 1 0,
   table2_step q .s13 _ .mid .right 1 1, table2_step q .s23 _ .mid .left 1 2,
   table2_step q .c132 _ .mid .right 1 2, table2_step q .c123 _ .mid .left 1 0⟩

end Table2

/-! ### Table 5: $\sigma$-A-Nucleus Components for $\sigma \in \{(1\,3), (2\,3), (1\,2)\}$ -/

section Table5

variable {Q : Type*}

private theorem table5_step (q : Quasigroup Q) (t s s' : P3) (R : Fin 3 → RPerm Q)
    (u v : NucleusKind) (i i' j : Fin 3)
    (hfix : s.inv.act (kindIdx u) = kindIdx u := by rfl)
    (hs' : t.mul (s.mul t.inv) = s' := by rfl)
    (hv : kindOfIdx (t.inv.act (kindIdx u)) = v := by rfl)
    (hj : t.inv.act i = j := by rfl) (hi' : s.inv.act i = i' := by rfl) :
    sigmaANucleusComp (isostrophe q ⟨t.toPerm3, R⟩) s.toPerm3 u i =
      {(R i')⁻¹} * sigmaANucleusComp q s'.toPerm3 v j * {R i} := by
  have htr : R (s.toPerm3⁻¹.unop u.fixedIdx) = R u.fixedIdx := by
    rw [P3.toPerm3_inv, P3.toPerm3_act, kind_fixedIdx_eq, hfix]
  rw [sigmaANucleusComp_isostrophe q ⟨t.toPerm3, R⟩ s.toPerm3 u i htr]; dsimp only
  rw [P3.toPerm3_conj]
  simp only [P3.toPerm3_inv, P3.toPerm3_act, kind_fixedIdx_eq, ofFixedIdx_eq_kindOfIdx,
    hs', hv, hj, hi']

/-- Table 5 (, row 1, line 777): $\prescript{(1\,3)}{1} N_l^\circ$. -/
theorem table5_row_13_l_0 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm13 .left 0
    let C := fun s' v j ↦ {γ⁻¹} * sigmaANucleusComp q s' v j * {α}
    L 1 = C perm13 .left 0 ∧ L perm12 = C perm23 .right 1 ∧ L perm13 = C perm13 .left 2 ∧
    L perm23 = C perm12 .mid 0 ∧ L perm123 = C perm23 .right 2 ∧ L perm132 = C perm12 .mid 1 :=
  ⟨table5_step q .e .s13 .s13 _ .left .left 0 2 0,
   table5_step q .s12 .s13 .s23 _ .left .right 0 2 1,
   table5_step q .s13 .s13 .s13 _ .left .left 0 2 2,
   table5_step q .s23 .s13 .s12 _ .left .mid 0 2 0,
   table5_step q .c123 .s13 .s23 _ .left .right 0 2 2,
   table5_step q .c132 .s13 .s12 _ .left .mid 0 2 1⟩

/-- Table 5 (, row 2, line 780): $\prescript{(1\,3)}{3} N_l^\circ$. -/
theorem table5_row_13_l_2 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm13 .left 2
    let C := fun s' v j ↦ {α⁻¹} * sigmaANucleusComp q s' v j * {γ}
    L 1 = C perm13 .left 2 ∧ L perm12 = C perm23 .right 2 ∧ L perm13 = C perm13 .left 0 ∧
    L perm23 = C perm12 .mid 1 ∧ L perm123 = C perm23 .right 1 ∧ L perm132 = C perm12 .mid 0 :=
  ⟨table5_step q .e .s13 .s13 _ .left .left 2 0 2,
   table5_step q .s12 .s13 .s23 _ .left .right 2 0 2,
   table5_step q .s13 .s13 .s13 _ .left .left 2 0 0,
   table5_step q .s23 .s13 .s12 _ .left .mid 2 0 1,
   table5_step q .c123 .s13 .s23 _ .left .right 2 0 1,
   table5_step q .c132 .s13 .s12 _ .left .mid 2 0 0⟩

/-- Table 5 (, row 3, line 783): $\prescript{(2\,3)}{2} N_r^\circ$. -/
theorem table5_row_23_r_1 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm23 .right 1
    let C := fun s' v j ↦ {γ⁻¹} * sigmaANucleusComp q s' v j * {β}
    L 1 = C perm23 .right 1 ∧ L perm12 = C perm13 .left 0 ∧ L perm13 = C perm12 .mid 1 ∧
    L perm23 = C perm23 .right 2 ∧ L perm123 = C perm12 .mid 0 ∧ L perm132 = C perm13 .left 2 :=
  ⟨table5_step q .e .s23 .s23 _ .right .right 1 2 1,
   table5_step q .s12 .s23 .s13 _ .right .left 1 2 0,
   table5_step q .s13 .s23 .s12 _ .right .mid 1 2 1,
   table5_step q .s23 .s23 .s23 _ .right .right 1 2 2,
   table5_step q .c123 .s23 .s12 _ .right .mid 1 2 0,
   table5_step q .c132 .s23 .s13 _ .right .left 1 2 2⟩

/-- Table 5 (, row 4, line 786): $\prescript{(2\,3)}{3} N_r^\circ$. -/
theorem table5_row_23_r_2 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm23 .right 2
    let C := fun s' v j ↦ {β⁻¹} * sigmaANucleusComp q s' v j * {γ}
    L 1 = C perm23 .right 2 ∧ L perm12 = C perm13 .left 2 ∧ L perm13 = C perm12 .mid 0 ∧
    L perm23 = C perm23 .right 1 ∧ L perm123 = C perm12 .mid 1 ∧ L perm132 = C perm13 .left 0 :=
  ⟨table5_step q .e .s23 .s23 _ .right .right 2 1 2,
   table5_step q .s12 .s23 .s13 _ .right .left 2 1 2,
   table5_step q .s13 .s23 .s12 _ .right .mid 2 1 0,
   table5_step q .s23 .s23 .s23 _ .right .right 2 1 1,
   table5_step q .c123 .s23 .s12 _ .right .mid 2 1 1,
   table5_step q .c132 .s23 .s13 _ .right .left 2 1 0⟩

/-- Table 5 (, row 5, line 789): $\prescript{(1\,2)}{1} N_m^\circ$. -/
theorem table5_row_12_m_0 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm12 .mid 0
    let C := fun s' v j ↦ {β⁻¹} * sigmaANucleusComp q s' v j * {α}
    L 1 = C perm12 .mid 0 ∧ L perm12 = C perm12 .mid 1 ∧ L perm13 = C perm23 .right 2 ∧
    L perm23 = C perm13 .left 0 ∧ L perm123 = C perm13 .left 2 ∧ L perm132 = C perm23 .right 1 :=
  ⟨table5_step q .e .s12 .s12 _ .mid .mid 0 1 0,
   table5_step q .s12 .s12 .s12 _ .mid .mid 0 1 1,
   table5_step q .s13 .s12 .s23 _ .mid .right 0 1 2,
   table5_step q .s23 .s12 .s13 _ .mid .left 0 1 0,
   table5_step q .c123 .s12 .s13 _ .mid .left 0 1 2,
   table5_step q .c132 .s12 .s23 _ .mid .right 0 1 1⟩

/-- Table 5 (, row 6, line 792): $\prescript{(1\,2)}{2} N_m^\circ$. -/
theorem table5_row_12_m_1 (q : Quasigroup Q) (α β γ : RPerm Q) :
    let R : Fin 3 → RPerm Q := fun | 0 => α | 1 => β | 2 => γ
    let L := fun p ↦ sigmaANucleusComp (isostrophe q ⟨p, R⟩) perm12 .mid 1
    let C := fun s' v j ↦ {α⁻¹} * sigmaANucleusComp q s' v j * {β}
    L 1 = C perm12 .mid 1 ∧ L perm12 = C perm12 .mid 0 ∧ L perm13 = C perm23 .right 1 ∧
    L perm23 = C perm13 .left 2 ∧ L perm123 = C perm13 .left 0 ∧ L perm132 = C perm23 .right 2 :=
  ⟨table5_step q .e .s12 .s12 _ .mid .mid 1 0 1,
   table5_step q .s12 .s12 .s12 _ .mid .mid 1 0 0,
   table5_step q .s13 .s12 .s23 _ .mid .right 1 0 1,
   table5_step q .s23 .s12 .s13 _ .mid .left 1 0 2,
   table5_step q .c123 .s12 .s13 _ .mid .left 1 0 0,
   table5_step q .c132 .s12 .s23 _ .mid .right 1 0 2⟩

end Table5

/-! ### Corollary: Bijections of $\sigma$-A-Nuclei and Component Sets Under Isostrophy -/

section CorollaryIso

variable {Q : Type*}

/-- Corollary (lines 799–804): bijection between $\sigma$-A-nuclei of isostrophic quasigroups
when $\sigma^{-1}(u.\mathrm{fixedIdx}) = u.\mathrm{fixedIdx}$. -/
def sigmaANucleusEquiv (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3)
    (u : NucleusKind) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx) :
    sigmaANucleus (isostrophe q θ) σ u ≃
      sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) where
  toFun φ := ⟨θ * φ.1 * θ⁻¹, (mem_conj_set_iff θ θ _ φ.1).mp
    (Eq.mp (congrArg (φ.1 ∈ ·) (sigmaANucleus_isostrophe_eq_of_fix q θ σ u hfix)) φ.2)⟩
  invFun ψ := ⟨θ⁻¹ * ψ.1 * θ, by
    rw [sigmaANucleus_isostrophe_eq_of_fix q θ σ u hfix, mem_conj_set_iff]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using ψ.2⟩
  left_inv φ := by ext : 1; simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  right_inv ψ := by ext : 1; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

theorem sigmaANucleusEquiv_apply (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3)
    (u : NucleusKind) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx)
    (φ : sigmaANucleus (isostrophe q θ) σ u) :
    (sigmaANucleusEquiv q θ σ u hfix φ : Isostrophism Q) = θ * φ.1 * θ⁻¹ := (rfl)

theorem sigmaANucleusEquiv_symm_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ : Perm3) (u : NucleusKind) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx)
    (ψ : sigmaANucleus q (θ.perm * σ * θ.perm⁻¹)
      (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))) :
    ((sigmaANucleusEquiv q θ σ u hfix).symm ψ : Isostrophism Q) = θ⁻¹ * ψ.1 * θ := (rfl)

/-- Corollary (lines 799–804): bijection between component sets of $\sigma$-A-nuclei of
isostrophic quasigroups when $\sigma^{-1}(u.\mathrm{fixedIdx}) = u.\mathrm{fixedIdx}$. -/
def sigmaANucleusCompEquiv (q : Quasigroup Q) (θ : Isostrophism Q) (σ : Perm3)
    (u : NucleusKind) (i : Fin 3) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx) :
    sigmaANucleusComp (isostrophe q θ) σ u i ≃
      sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) (θ.perm⁻¹.unop i) where
  toFun f := ⟨θ.triple (σ⁻¹.unop i) * f.1 * (θ.triple i)⁻¹,
    (mem_conj_set_iff (θ.triple (σ⁻¹.unop i)) (θ.triple i) _ f.1).mp
      (Eq.mp (congrArg (f.1 ∈ ·) (sigmaANucleusComp_isostrophe q θ σ u i
        (congrArg θ.triple hfix))) f.2)⟩
  invFun g := ⟨(θ.triple (σ⁻¹.unop i))⁻¹ * g.1 * θ.triple i, by
    rw [sigmaANucleusComp_isostrophe q θ σ u i (congrArg θ.triple hfix), mem_conj_set_iff]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using g.2⟩
  left_inv f := by ext : 1; simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  right_inv g := by ext : 1; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

theorem sigmaANucleusCompEquiv_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ : Perm3) (u : NucleusKind) (i : Fin 3) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx)
    (f : sigmaANucleusComp (isostrophe q θ) σ u i) :
    (sigmaANucleusCompEquiv q θ σ u i hfix f : RPerm Q) =
      θ.triple (σ⁻¹.unop i) * f.1 * (θ.triple i)⁻¹ := (rfl)

theorem sigmaANucleusCompEquiv_symm_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ : Perm3) (u : NucleusKind) (i : Fin 3) (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx)
    (g : sigmaANucleusComp q (θ.perm * σ * θ.perm⁻¹)
      (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx)) (θ.perm⁻¹.unop i)) :
    ((sigmaANucleusCompEquiv q θ σ u i hfix).symm g : RPerm Q) =
      (θ.triple (σ⁻¹.unop i))⁻¹ * g.1 * θ.triple i := (rfl)

/-- Corollary (lines 799–804): summary of component isomorphisms across
$\sigma \in \{\varepsilon, (1\,3), (2\,3), (1\,2)\}$. -/
theorem corollary_sigmaANucleusComp_equiv (q : Quasigroup Q) (θ : Isostrophism Q) (i : Fin 3) :
    (∀ u : NucleusKind, Nonempty (aNucleusCompSubgroup (isostrophe q θ) u i ≃*
      aNucleusCompSubgroup q (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx))
        (θ.perm⁻¹.unop i))) ∧
    Nonempty (sigmaANucleusComp (isostrophe q θ) perm13 .left i ≃
      sigmaANucleusComp q (θ.perm * perm13 * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 1)) (θ.perm⁻¹.unop i)) ∧
    Nonempty (sigmaANucleusComp (isostrophe q θ) perm23 .right i ≃
      sigmaANucleusComp q (θ.perm * perm23 * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 0)) (θ.perm⁻¹.unop i)) ∧
    Nonempty (sigmaANucleusComp (isostrophe q θ) perm12 .mid i ≃
      sigmaANucleusComp q (θ.perm * perm12 * θ.perm⁻¹)
        (NucleusKind.ofFixedIdx (θ.perm⁻¹.unop 2)) (θ.perm⁻¹.unop i)) := by
  have e13 := sigmaANucleusCompEquiv q θ perm13 .left i (by simp)
  have e23 := sigmaANucleusCompEquiv q θ perm23 .right i (by simp)
  have e12 := sigmaANucleusCompEquiv q θ perm12 .mid i (by simp)
  rw [NucleusKind.fixedIdx_left] at e13
  rw [NucleusKind.fixedIdx_right] at e23
  rw [NucleusKind.fixedIdx_mid] at e12
  exact ⟨fun u ↦ ⟨aNucleusCompSubgroupEquiv q θ u i⟩, ⟨e13⟩, ⟨e23⟩, ⟨e12⟩⟩

end CorollaryIso

/-! ### Theorem 5: $\sigma$-A-Nuclei of Parastrophes -/

section Theorem5

variable {Q : Type*}

/-- Theorem 5: $\sigma$-A-nuclei of parastrophes for $\sigma, \tau \in S_3$. -/
theorem sigmaANucleus_parastrophe (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind) :
    sigmaANucleus (parastrophe q τ) σ u =
      {(Isostrophism.ofPerm τ)⁻¹} *
        sigmaANucleus q (τ * σ * τ⁻¹) (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx)) *
        {Isostrophism.ofPerm τ} := by
  rw [← isostrophe_ofPerm q τ]
  have htr : (Isostrophism.ofPerm (Q := Q) τ).triple (σ⁻¹.unop u.fixedIdx) =
      (Isostrophism.ofPerm (Q := Q) τ).triple u.fixedIdx := by
    simp only [Isostrophism.ofPerm_triple]
  simpa only [Isostrophism.ofPerm_perm] using
    sigmaANucleus_isostrophe_eq_of_triple_eq q (Isostrophism.ofPerm τ) σ u htr

/-- Theorem 5, component sets: for all $\sigma, \tau \in S_3$, `u`, and `i`. -/
theorem sigmaANucleusComp_parastrophe (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind)
    (i : Fin 3) :
    sigmaANucleusComp (parastrophe q τ) σ u i =
      sigmaANucleusComp q (τ * σ * τ⁻¹) (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx))
        (τ⁻¹.unop i) := by
  rw [← isostrophe_ofPerm q τ]
  have htr : (Isostrophism.ofPerm (Q := Q) τ).triple (σ⁻¹.unop u.fixedIdx) =
      (Isostrophism.ofPerm (Q := Q) τ).triple u.fixedIdx := by
    simp only [Isostrophism.ofPerm_triple]
  simpa only [Isostrophism.ofPerm_perm, Isostrophism.ofPerm_triple, inv_one,
    singleton_one_mul_singleton_one] using
    sigmaANucleusComp_isostrophe q (Isostrophism.ofPerm τ) σ u i htr

private theorem thm5_aux (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind) (k i₁ i₂ : Fin 3)
    (hk : u.fixedIdx = k) :
    let θ := Isostrophism.ofPerm (Q := Q) τ
    let v := NucleusKind.ofFixedIdx (τ⁻¹.unop k)
    ((τ⁻¹.unop k = 0 → v = .right) ∧
      (τ⁻¹.unop k = 1 → v = .left) ∧ (τ⁻¹.unop k = 2 → v = .mid)) ∧
    sigmaANucleus (parastrophe q τ) σ u = {θ⁻¹} * sigmaANucleus q (τ * σ * τ⁻¹) v * {θ} ∧
    sigmaANucleusComp (parastrophe q τ) σ u i₁ =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop i₁) ∧
    sigmaANucleusComp (parastrophe q τ) σ u i₂ =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop i₂) := by
  subst hk
  exact ⟨⟨fun h ↦ by rw [h, NucleusKind.ofFixedIdx_0],
    fun h ↦ by rw [h, NucleusKind.ofFixedIdx_1], fun h ↦ by rw [h, NucleusKind.ofFixedIdx_2]⟩,
    sigmaANucleus_parastrophe q σ τ u, sigmaANucleusComp_parastrophe q σ τ u i₁,
    sigmaANucleusComp_parastrophe q σ τ u i₂⟩

/-- Theorem 5(1) (, left $\sigma$-A-nucleus, lines 821–829). -/
theorem thm5_left (q : Quasigroup Q) (σ τ : Perm3) :
    let θ := Isostrophism.ofPerm (Q := Q) τ
    let v := NucleusKind.ofFixedIdx (τ⁻¹.unop 1)
    ((τ⁻¹.unop 1 = 0 → v = .right) ∧
      (τ⁻¹.unop 1 = 1 → v = .left) ∧ (τ⁻¹.unop 1 = 2 → v = .mid)) ∧
    sigmaANucleus (parastrophe q τ) σ .left = {θ⁻¹} * sigmaANucleus q (τ * σ * τ⁻¹) v * {θ} ∧
    sigmaANucleusComp (parastrophe q τ) σ .left 0 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 0) ∧
    sigmaANucleusComp (parastrophe q τ) σ .left 2 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 2) :=
  thm5_aux q σ τ .left 1 0 2 NucleusKind.fixedIdx_left

/-- Theorem 5(2) (, right $\sigma$-A-nucleus, lines 831–839). -/
theorem thm5_right (q : Quasigroup Q) (σ τ : Perm3) :
    let θ := Isostrophism.ofPerm (Q := Q) τ
    let v := NucleusKind.ofFixedIdx (τ⁻¹.unop 0)
    ((τ⁻¹.unop 0 = 0 → v = .right) ∧
      (τ⁻¹.unop 0 = 1 → v = .left) ∧ (τ⁻¹.unop 0 = 2 → v = .mid)) ∧
    sigmaANucleus (parastrophe q τ) σ .right = {θ⁻¹} * sigmaANucleus q (τ * σ * τ⁻¹) v * {θ} ∧
    sigmaANucleusComp (parastrophe q τ) σ .right 1 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 1) ∧
    sigmaANucleusComp (parastrophe q τ) σ .right 2 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 2) :=
  thm5_aux q σ τ .right 0 1 2 NucleusKind.fixedIdx_right

/-- Theorem 5(3) (, middle $\sigma$-A-nucleus, lines 841–849). -/
theorem thm5_mid (q : Quasigroup Q) (σ τ : Perm3) :
    let θ := Isostrophism.ofPerm (Q := Q) τ
    let v := NucleusKind.ofFixedIdx (τ⁻¹.unop 2)
    ((τ⁻¹.unop 2 = 0 → v = .right) ∧
      (τ⁻¹.unop 2 = 1 → v = .left) ∧ (τ⁻¹.unop 2 = 2 → v = .mid)) ∧
    sigmaANucleus (parastrophe q τ) σ .mid = {θ⁻¹} * sigmaANucleus q (τ * σ * τ⁻¹) v * {θ} ∧
    sigmaANucleusComp (parastrophe q τ) σ .mid 0 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 0) ∧
    sigmaANucleusComp (parastrophe q τ) σ .mid 1 =
      sigmaANucleusComp q (τ * σ * τ⁻¹) v (τ⁻¹.unop 1) :=
  thm5_aux q σ τ .mid 2 0 1 NucleusKind.fixedIdx_mid

end Theorem5

/-! ### Table 6: All 216 Component Relations for Parastrophes -/

section Table6

private def perm3ToFin6 (σ : Perm3) : Fin 6 :=
  if σ = 1 then 0 else if σ = perm12 then 1 else if σ = perm13 then 2
  else if σ = perm23 then 3 else if σ = perm123 then 4 else 5

private def fin6ToP3 : Fin 6 → P3
  | 0 => .e | 1 => .s12 | 2 => .s13 | 3 => .s23 | 4 => .c123 | 5 => .c132

private def rowToFin6 : NucleusKind → Fin 3 → Fin 6
  | .left, 0 => 0 | .left, 2 => 1 | .right, 1 => 2 | .right, 2 => 3
  | .mid, 0 => 4 | .mid, 1 => 5 | _, _ => 0

private def rowToPair : Fin 6 → NucleusKind × Fin 3
  | 0 => (.left, 0) | 1 => (.left, 2) | 2 => (.right, 1)
  | 3 => (.right, 2) | 4 => (.mid, 0) | 5 => (.mid, 1)

private def pick6 {α : Type*} (a b c d e f : α) : Fin 6 → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

private abbrev kL : NucleusKind := .left
private abbrev kR : NucleusKind := .right
private abbrev kM : NucleusKind := .mid

private def table6Cell (s r : Fin 6) : Fin 6 → P3 × NucleusKind × Fin 3 :=
  match s, r with
  | 0, 0 => pick6 (.e,kL,0) (.e,kR,1) (.e,kL,2) (.e,kM,0) (.e,kR,2) (.e,kM,1)
  | 0, 1 => pick6 (.e,kL,2) (.e,kR,2) (.e,kL,0) (.e,kM,1) (.e,kR,1) (.e,kM,0)
  | 0, 2 => pick6 (.e,kR,1) (.e,kL,0) (.e,kM,1) (.e,kR,2) (.e,kM,0) (.e,kL,2)
  | 0, 3 => pick6 (.e,kR,2) (.e,kL,2) (.e,kM,0) (.e,kR,1) (.e,kM,1) (.e,kL,0)
  | 0, 4 => pick6 (.e,kM,0) (.e,kM,1) (.e,kR,2) (.e,kL,0) (.e,kL,2) (.e,kR,1)
  | 0, 5 => pick6 (.e,kM,1) (.e,kM,0) (.e,kR,1) (.e,kL,2) (.e,kL,0) (.e,kR,2)
  | 1, 0 => pick6 (.s12,kL,0) (.s12,kR,1) (.s23,kL,2) (.s13,kM,0) (.s13,kR,2) (.s23,kM,1)
  | 1, 1 => pick6 (.s12,kL,2) (.s12,kR,2) (.s23,kL,0) (.s13,kM,1) (.s13,kR,1) (.s23,kM,0)
  | 1, 2 => pick6 (.s12,kR,1) (.s12,kL,0) (.s23,kM,1) (.s13,kR,2) (.s13,kM,0) (.s23,kL,2)
  | 1, 3 => pick6 (.s12,kR,2) (.s12,kL,2) (.s23,kM,0) (.s13,kR,1) (.s13,kM,1) (.s23,kL,0)
  | 1, 4 => pick6 (.s12,kM,0) (.s12,kM,1) (.s23,kR,2) (.s13,kL,0) (.s13,kL,2) (.s23,kR,1)
  | 1, 5 => pick6 (.s12,kM,1) (.s12,kM,0) (.s23,kR,1) (.s13,kL,2) (.s13,kL,0) (.s23,kR,2)
  | 2, 0 => pick6 (.s13,kL,0) (.s23,kR,1) (.s13,kL,2) (.s12,kM,0) (.s23,kR,2) (.s12,kM,1)
  | 2, 1 => pick6 (.s13,kL,2) (.s23,kR,2) (.s13,kL,0) (.s12,kM,1) (.s23,kR,1) (.s12,kM,0)
  | 2, 2 => pick6 (.s13,kR,1) (.s23,kL,0) (.s13,kM,1) (.s12,kR,2) (.s23,kM,0) (.s12,kL,2)
  | 2, 3 => pick6 (.s13,kR,2) (.s23,kL,2) (.s13,kM,0) (.s12,kR,1) (.s23,kM,1) (.s12,kL,0)
  | 2, 4 => pick6 (.s13,kM,0) (.s23,kM,1) (.s13,kR,2) (.s12,kL,0) (.s23,kL,2) (.s12,kR,1)
  | 2, 5 => pick6 (.s13,kM,1) (.s23,kM,0) (.s13,kR,1) (.s12,kL,2) (.s23,kL,0) (.s12,kR,2)
  | 3, 0 => pick6 (.s23,kL,0) (.s13,kR,1) (.s12,kL,2) (.s23,kM,0) (.s12,kR,2) (.s13,kM,1)
  | 3, 1 => pick6 (.s23,kL,2) (.s13,kR,2) (.s12,kL,0) (.s23,kM,1) (.s12,kR,1) (.s13,kM,0)
  | 3, 2 => pick6 (.s23,kR,1) (.s13,kL,0) (.s12,kM,1) (.s23,kR,2) (.s12,kM,0) (.s13,kL,2)
  | 3, 3 => pick6 (.s23,kR,2) (.s13,kL,2) (.s12,kM,0) (.s23,kR,1) (.s12,kM,1) (.s13,kL,0)
  | 3, 4 => pick6 (.s23,kM,0) (.s13,kM,1) (.s12,kR,2) (.s23,kL,0) (.s12,kL,2) (.s13,kR,1)
  | 3, 5 => pick6 (.s23,kM,1) (.s13,kM,0) (.s12,kR,1) (.s23,kL,2) (.s12,kL,0) (.s13,kR,2)
  | 4, 0 => pick6 (.c123,kL,0) (.c132,kR,1) (.c132,kL,2) (.c132,kM,0) (.c123,kR,2) (.c123,kM,1)
  | 4, 1 => pick6 (.c123,kL,2) (.c132,kR,2) (.c132,kL,0) (.c132,kM,1) (.c123,kR,1) (.c123,kM,0)
  | 4, 2 => pick6 (.c123,kR,1) (.c132,kL,0) (.c132,kM,1) (.c132,kR,2) (.c123,kM,0) (.c123,kL,2)
  | 4, 3 => pick6 (.c123,kR,2) (.c132,kL,2) (.c132,kM,0) (.c132,kR,1) (.c123,kM,1) (.c123,kL,0)
  | 4, 4 => pick6 (.c123,kM,0) (.c132,kM,1) (.c132,kR,2) (.c132,kL,0) (.c123,kL,2) (.c123,kR,1)
  | 4, 5 => pick6 (.c123,kM,1) (.c132,kM,0) (.c132,kR,1) (.c132,kL,2) (.c123,kL,0) (.c123,kR,2)
  | 5, 0 => pick6 (.c132,kL,0) (.c123,kR,1) (.c123,kL,2) (.c123,kM,0) (.c132,kR,2) (.c132,kM,1)
  | 5, 1 => pick6 (.c132,kL,2) (.c123,kR,2) (.c123,kL,0) (.c123,kM,1) (.c132,kR,1) (.c132,kM,0)
  | 5, 2 => pick6 (.c132,kR,1) (.c123,kL,0) (.c123,kM,1) (.c123,kR,2) (.c132,kM,0) (.c132,kL,2)
  | 5, 3 => pick6 (.c132,kR,2) (.c123,kL,2) (.c123,kM,0) (.c123,kR,1) (.c132,kM,1) (.c132,kL,0)
  | 5, 4 => pick6 (.c132,kM,0) (.c123,kM,1) (.c123,kR,2) (.c123,kL,0) (.c132,kL,2) (.c132,kR,1)
  | 5, 5 => pick6 (.c132,kM,1) (.c123,kM,0) (.c123,kR,1) (.c123,kL,2) (.c132,kL,0) (.c132,kR,2)

/-- Explicit 216-cell lookup `(σ', v, j)` from Table 6 (, lines 914–1037). -/
def table6Entry (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  let c := table6Cell (perm3ToFin6 σ) (rowToFin6 u i) (perm3ToFin6 τ)
  (c.1.toPerm3, c.2.1, c.2.2)

private theorem toPerm3_fin6 (σ : Perm3) : (fin6ToP3 (perm3ToFin6 σ)).toPerm3 = σ := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [perm3ToFin6, fin6ToP3, P3.toPerm3, perm12_ne_one, perm13_ne_one, perm13_ne_perm12,
      perm23_ne_one, perm23_ne_perm12, perm23_ne_perm13, perm123_ne_one, perm123_ne_perm12,
      perm123_ne_perm13, perm123_ne_perm23, perm132_ne_one, perm132_ne_perm12,
      perm132_ne_perm13, perm132_ne_perm23, perm132_ne_perm123]

private theorem rowToPair_rowToFin6 (u : NucleusKind) (i : Fin 3) (hi : i ≠ u.fixedIdx) :
    rowToPair (rowToFin6 u i) = (u, i) := by
  cases u <;> fin_cases i <;> first | rfl | exact absurd (by simp) hi

private theorem table6Cell_correct :
    ∀ s r c : Fin 6,
      table6Cell s r c =
        let τ := fin6ToP3 c
        let σ := fin6ToP3 s
        let (u, i) := rowToPair r
        (τ.mul (σ.mul τ.inv), kindOfIdx (τ.inv.act (kindIdx u)), τ.inv.act i) := by
  decide

/-- Verification of all 216 nontrivial entries of `table6Entry`. -/
theorem table6Entry_eq (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) (hi : i ≠ u.fixedIdx) :
    table6Entry σ τ u i =
      (τ * σ * τ⁻¹, NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx), τ⁻¹.unop i) := by
  dsimp only [table6Entry]
  rw [table6Cell_correct, rowToPair_rowToFin6 u i hi]
  dsimp only
  rw [← P3.toPerm3_conj, ← P3.toPerm3_act, ← P3.toPerm3_act, ← P3.toPerm3_inv,
    ← kind_fixedIdx_eq, ← ofFixedIdx_eq_kindOfIdx, toPerm3_fin6, toPerm3_fin6]

/-- Table 6 (, lines 906–1042): all 216 component relations for parastrophes. -/
theorem table6_eq {Q : Type*} (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind) (i : Fin 3)
    (hi : i ≠ u.fixedIdx) :
    sigmaANucleusComp (parastrophe q τ) σ u i =
      let (σ', v, j) := table6Entry σ τ u i
      sigmaANucleusComp q σ' v j := by
  rw [table6Entry_eq σ τ u i hi, sigmaANucleusComp_parastrophe]

end Table6

end Papers.arxiv_2205_00234

end
