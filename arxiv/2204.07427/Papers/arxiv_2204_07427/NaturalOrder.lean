module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Zubairu, A. Umar, J. A. Aliyu, "On
   certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain",
   arXiv:2204.07427 (v1), https://arxiv.org/abs/2204.07427. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07427.Defs

/-!
# Natural Partial Order on Order-Preserving and Order-Decreasing Contractions

This module formalizes Section 5 of M. M. Zubairu, A. Umar, and J. A. Aliyu, *On certain Semigroup
of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`), under
standard Lean axioms:

1. **Mitsch's natural partial order on semigroups**: `MitschLE`, partial-order laws
   (`MitschLE.refl`, `MitschLE.trans`, `MitschLE.antisymm`, `mitschLE_isPartialOrder`), monoid
   characterization `mitschLE_monoid_iff`, regular-semigroup idempotent characterization
   `mitschLE_iff_of_isRegular`, and semilattice characterization
   `mitschLE_iff_of_isSemilatticeSemigroup`.
2. **Relational characterizations on $\mathcal{P}_n$ and $\mathcal{OCT}_n$**: relational
   composites `partialRelCompInv`, `partialRelKer`, `octRelCompInv`, `octRelKer`, the partial
   transformation order theorem `partialTrans_mitschLE_iff`, and fiber inclusion
   `oct_preimage_subset_of_relCompInv_subset` (`octPreimageNat_subset_of_relCompInv_subset`).
3. **Block-form characterizations on $\mathcal{OCT}_n$ and $n = 10$ benchmark**: rank-1
   characterization `oct_mitschLE_const_iff`, rank-2 characterization
   `oct_mitschLE_iff_of_hasOCTBlockForm_two`, general rank-$p$ ($3 \le p \le n$) characterization
   `oct_mitschLE_iff_of_hasOCTBlockForm`, and concrete transformations on `Chain 10`
   (`example27Alpha`, `example27Beta1`, `example27Beta2`, `example27Lambda`, `example27Mu`,
   `example27_alpha_le_beta1`, `example27_not_alpha_le_beta2`).
4. **Induced natural partial order on $\mathcal{ODCT}_n$**: uniqueness of the rank-1 element
   `odct_eq_odctBot_iff_odctRank_eq_one`, order-embedding equivalence
   `odct_mitschLE_iff_oct_mitschLE`, minimum-element property `odctBot_mitschLE`, rank-2
   characterization `odct_mitschLE_iff_of_hasODCTBlockForm_two`, general block-form
   characterizations `odct_mitschLE_iff_of_hasODCTBlockForm_three_le`,
   `odct_mitschLE_iff_of_hasODCTBlockForm_two_le`, and `odct_mitschLE_iff_of_hasODCTBlockForm`,
   together with concrete counterexamples `corollary30_some_quantifier_counterexample_fin5` and
   `corollary30_rank_one_boundary_counterexample_fin2`.

## Main declarations

- `Papers.arxiv_2204_07427.MitschLE`, `Papers.arxiv_2204_07427.mitschLE_isPartialOrder`,
  `Papers.arxiv_2204_07427.mitschLE_monoid_iff`,
  `Papers.arxiv_2204_07427.mitschLE_iff_of_isRegular`,
  `Papers.arxiv_2204_07427.mitschLE_iff_of_isSemilatticeSemigroup`.
- `Papers.arxiv_2204_07427.partialRelCompInv`, `Papers.arxiv_2204_07427.partialRelKer`,
  `Papers.arxiv_2204_07427.partialTrans_mitschLE_iff`,
  `Papers.arxiv_2204_07427.octRelCompInv`, `Papers.arxiv_2204_07427.octRelKer`,
  `Papers.arxiv_2204_07427.oct_preimage_subset_of_relCompInv_subset`.
- `Papers.arxiv_2204_07427.oct_mitschLE_const_iff`,
  `Papers.arxiv_2204_07427.oct_mitschLE_iff_of_hasOCTBlockForm_two`,
  `Papers.arxiv_2204_07427.oct_mitschLE_iff_of_hasOCTBlockForm`,
  `Papers.arxiv_2204_07427.example27_alpha_le_beta1`,
  `Papers.arxiv_2204_07427.example27_not_alpha_le_beta2`.
- `Papers.arxiv_2204_07427.odct_eq_odctBot_iff_odctRank_eq_one`,
  `Papers.arxiv_2204_07427.odct_mitschLE_iff_oct_mitschLE`,
  `Papers.arxiv_2204_07427.odctBot_mitschLE`,
  `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm_two`,
  `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm_three_le`,
  `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm_two_le`,
  `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm`.
- `Papers.arxiv_2204_07427.corollary30_some_quantifier_counterexample_fin5`,
  `Papers.arxiv_2204_07427.corollary30_rank_one_boundary_counterexample_fin2`.

## Source correspondence

- `main.tex`, Section 5 (lines 385–601):
  - Line 387: `MitschLE`, `mitschLE_isPartialOrder`, `mitschLE_monoid_iff`,
    `mitschLE_iff_of_isRegular`, `mitschLE_iff_of_isSemilatticeSemigroup`.
  - Equations (8)–(9) (lines 389–392): `partialRelCompInv`, `partialRelKer`, `octRelCompInv`,
    `octRelKer`, `octRelCompInv_eq_partialRelCompInv`, `octRelKer_eq_partialRelKer`.
  - Lemma 22 (, line 396; Marques-Smith and Sullivan 2003, Theorem 2):
    `partialTrans_mitschLE_iff`.
  - Lemma 23 (, lines 399–402): `oct_preimage_subset_of_relCompInv_subset`,
    `octPreimageNat_subset_of_relCompInv_subset`.
  - Lemma 24 (, lines 405–420): `oct_mitschLE_const_iff`,
    `oct_mitschLE_iff_of_forall_eval_eq`.
  - Lemma 25 (, lines 422–453): `oct_mitschLE_iff_of_hasOCTBlockForm_two`.
  - Theorem 26 (, lines 455–506): `oct_mitschLE_iff_of_hasOCTBlockForm`.
  - Example 27 (lines 508–539): `example27Alpha`, `example27Beta1`, `example27Beta2`,
    `example27Lambda`, `example27Mu`, `example27_alpha_eq_lambda_mul_beta1`,
    `example27_alpha_eq_beta1_mul_mu`, `example27_alpha_eq_alpha_mul_mu`,
    `example27_alpha_le_beta1`, `example27_not_alpha_le_beta2`.
  - Line 547: `odct_eq_odctBot_iff_odctRank_eq_one`.
  - Corollary 28 (, lines 552–569): `odctBot_mitschLE`.
  - Corollary 29 (, lines 573–587): `odct_mitschLE_iff_of_hasODCTBlockForm_two`.
  - Corollary 30 (, lines 591–600): `odct_mitschLE_iff_of_hasODCTBlockForm_three_le`,
    `odct_mitschLE_iff_of_hasODCTBlockForm_two_le`, `odct_mitschLE_iff_of_hasODCTBlockForm`.

## Formalization Notes

- **Corollary 30 (, `main.tex` lines 591–600, `arXiv:2204.07427v1`)**:
  1. Condition (ii) writes `$(i)\beta^{-1} = A_i$ for some $i \in \{2, 3, \ldots, p - 1\}$` instead
     of `for all $i \in \{2, 3, \ldots, p - 1\}$` (compare Theorem 26 (ii), line 462).
     For $n = 5$ and $p = 4$ ($3 \le p \le n$), taking $\alpha = [1, 2, 3, 3, 4]$ and
     $\beta = [1, 2, 3, 4, 4]$ in $\mathcal{ODCT}_5$ satisfies $(\max A_1)\beta = 1$,
     $(\min A_4)\beta = 4$, and $(2)\beta^{-1} = \{2\} = A_2$, while $\alpha \nleq \beta$ because
     $(3)\beta^{-1} = \{3\} \ne \{3, 4\} = A_3$
     (`corollary30_some_quantifier_counterexample_fin5`).
  2. The stated rank range $1 \le p \le n$ overlaps the rank-1 and rank-2 cases treated in
     Corollaries 28 and 29. At $p = 1$, the constant-bottom map is
     below every $\beta \in \mathcal{ODCT}_n$ even when $(\max A_1)\beta > 1$ (e.g. for $n = 2$ and
     $\beta = \mathrm{id}_{[2]}$, $(\max A_1)\beta = 2 \ne 1$), and for $p \in \{1, 2\}$ the index
     set $\{2, \ldots, p - 1\}$ is empty so the existential form of condition (ii) fails even for
     reflexivity (`corollary30_rank_one_boundary_counterexample_fin2`). The repaired
     characterization with universal quantification over $i \in \{2, \ldots, p - 1\}$ is proved for
     $3 \le p \le n$ in `odct_mitschLE_iff_of_hasODCTBlockForm_three_le`, uniformly for
     $2 \le p \le n$ in `odct_mitschLE_iff_of_hasODCTBlockForm_two_le`, and across all
     $1 \le p \le n$ in `odct_mitschLE_iff_of_hasODCTBlockForm`.
-/

@[expose] public section

namespace Papers.arxiv_2204_07427

/-! ### 1. Mitsch's Natural Partial Order on a Semigroup -/

/-- Mitsch's natural partial order on a semigroup `S`: `α ≤ β` holds if and only if there exist
`l, m : WithOne S` such that `α = l * β`, `α = β * m`, and `α = α * m` in `WithOne S`. -/
def MitschLE {S : Type*} [Semigroup S] (α β : S) : Prop :=
  ∃ l m : WithOne S,
    (α : WithOne S) = l * ↑β ∧ (α : WithOne S) = ↑β * m ∧ (α : WithOne S) = ↑α * m
lemma mitschLE_def {S : Type*} [Semigroup S] (α β : S) :
    MitschLE α β = ∃ l m : WithOne S,
      (α : WithOne S) = l * ↑β ∧ (α : WithOne S) = ↑β * m ∧ (α : WithOne S) = ↑α * m := rfl
@[simp, grind =] theorem mitschLE_iff {S : Type*} [Semigroup S] {α β : S} :
    MitschLE α β ↔ ∃ l m : WithOne S,
      (α : WithOne S) = l * ↑β ∧ (α : WithOne S) = ↑β * m ∧ (α : WithOne S) = ↑α * m := Iff.rfl

/-- Reflexivity of Mitsch's natural partial order on any semigroup. -/
theorem MitschLE.refl {S : Type*} [Semigroup S] (α : S) : MitschLE α α :=
  ⟨1, 1, (one_mul _).symm, (mul_one _).symm, (mul_one _).symm⟩

/-- Transitivity of Mitsch's natural partial order on any semigroup. -/
theorem MitschLE.trans {S : Type*} [Semigroup S] {α β γ : S}
    (h₁ : MitschLE α β) (h₂ : MitschLE β γ) : MitschLE α γ := by
  obtain ⟨l₁, m₁, hl₁, hm₁, hαm₁⟩ := h₁
  obtain ⟨l₂, m₂, hl₂, hm₂, hβm₂⟩ := h₂
  have hαm₂ : (α : WithOne S) * m₂ = ↑α := by rw [hl₁, mul_assoc, ← hβm₂, ← hl₁]
  exact ⟨l₁ * l₂, m₂ * m₁, by rw [mul_assoc, ← hl₂, ← hl₁], by rw [← mul_assoc, ← hm₂, ← hm₁],
    by rw [← mul_assoc, hαm₂, ← hαm₁]⟩

/-- Antisymmetry of Mitsch's natural partial order on any semigroup. -/
theorem MitschLE.antisymm {S : Type*} [Semigroup S] {α β : S}
    (h₁ : MitschLE α β) (h₂ : MitschLE β α) : α = β := by
  obtain ⟨_, m₁, _, hm₁, hαm₁⟩ := h₁; obtain ⟨l₂, _, hl₂, _, _⟩ := h₂
  exact WithOne.coe_inj.mp (by rw [hm₁, hl₂, mul_assoc, ← hαm₁])

/-- Mitsch's relation `MitschLE` is a partial order on every semigroup `S`. -/
theorem mitschLE_isPartialOrder (S : Type*) [Semigroup S] : IsPartialOrder S MitschLE where
  refl := MitschLE.refl
  trans _ _ _ := MitschLE.trans
  antisymm _ _ := MitschLE.antisymm

/-- On a monoid `M`, Mitsch's natural partial order is witnessed directly by multipliers in `M`
without adjoining an external identity. -/
theorem mitschLE_monoid_iff {M : Type*} [Monoid M] {α β : M} :
    MitschLE α β ↔ ∃ l m : M, α = l * β ∧ α = β * m ∧ α = α * m := by
  refine ⟨fun ⟨l, m, hl, hm, hαm⟩ ↦ ⟨l.recOneCoe 1 id, m.recOneCoe 1 id, ?_, ?_, ?_⟩,
    fun ⟨l, m, hl, hm, hαm⟩ ↦ ⟨↑l, ↑m, by rw [← WithOne.coe_mul, ← hl],
      by rw [← WithOne.coe_mul, ← hm], by rw [← WithOne.coe_mul, ← hαm]⟩⟩
  · cases l with
    | one => simpa only [WithOne.recOneCoe_one, one_mul, WithOne.coe_inj] using hl
    | coe l₀ => simpa only [WithOne.recOneCoe_coe, id_eq, ← WithOne.coe_mul,
        WithOne.coe_inj] using hl
  · cases m with
    | one => simpa only [WithOne.recOneCoe_one, mul_one, WithOne.coe_inj] using hm
    | coe m₀ => simpa only [WithOne.recOneCoe_coe, id_eq, ← WithOne.coe_mul,
        WithOne.coe_inj] using hm
  · cases m with
    | one => exact (mul_one α).symm
    | coe m₀ => simpa only [WithOne.recOneCoe_coe, id_eq, ← WithOne.coe_mul,
        WithOne.coe_inj] using hαm

/-- Any multiplicative homomorphism between semigroups preserves `MitschLE`. -/
theorem MitschLE.map {S T : Type*} [Semigroup S] [Semigroup T] {F : Type*} [FunLike F S T]
    [MulHomClass F S T] (φ : F) {α β : S} (h : MitschLE α β) : MitschLE (φ α) (φ β) := by
  obtain ⟨l, m, hl, hm, hαm⟩ := h
  refine ⟨l.recOneCoe 1 (fun x ↦ ↑(φ x)), m.recOneCoe 1 (fun x ↦ ↑(φ x)), ?_, ?_, ?_⟩
  · cases l with
    | one => simp [WithOne.coe_inj.mp (hl.trans (one_mul _))]
    | coe l₀ =>
      simp [WithOne.coe_inj.mp (hl.trans (WithOne.coe_mul l₀ β).symm), map_mul, ← WithOne.coe_mul]
  · cases m with
    | one => simp [WithOne.coe_inj.mp (hm.trans (mul_one _))]
    | coe m₀ =>
      simp [WithOne.coe_inj.mp (hm.trans (WithOne.coe_mul β m₀).symm), map_mul, ← WithOne.coe_mul]
  · cases m with
    | one => simp
    | coe m₀ =>
      have hα : α = α * m₀ := WithOne.coe_inj.mp (hαm.trans (WithOne.coe_mul α m₀).symm)
      simp [← WithOne.coe_mul, ← map_mul, ← hα]

/-- In a regular semigroup `S`, `MitschLE α β` holds if and only if `α = e * β` and `α = β * f`
for some idempotents `e, f : S`. -/
theorem mitschLE_iff_of_isRegular {S : Type*} [Semigroup S] (hReg : Semigroup.IsRegular S)
    {α β : S} :
    MitschLE α β ↔ ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ α = e * β ∧ α = β * f := by
  refine ⟨fun ⟨l, m, hl, hm, hαm⟩ ↦ ?_, fun ⟨e, f, _, hf, heβ, hβf⟩ ↦ ?_⟩
  · obtain ⟨β', hβ'⟩ := Semigroup.isRegular_iff.mp hReg β
    have hβ'_coe : (β : WithOne S) = ↑β * ↑β' * ↑β := by
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, hβ'.eq]
    let e : S := α * β'; let f : S := β' * α
    have heβ_coe : (e : WithOne S) * ↑β = ↑α := by
      change ↑(α * β') * (β : WithOne S) = ↑α
      rw [WithOne.coe_mul, hl, mul_assoc, mul_assoc, ← mul_assoc (β : WithOne S), ← hβ'_coe, ← hl]
    have heβ : α = e * β := WithOne.coe_inj.mp (by rw [WithOne.coe_mul, heβ_coe])
    have heα : e * α = α := WithOne.coe_inj.mp <| by
      rw [WithOne.coe_mul, hm, ← mul_assoc, heβ_coe, ← hαm]; exact hm
    have hee : IsIdempotentElem e := by change e * (α * β') = e; rw [← mul_assoc, heα]
    have hβf_coe : (β : WithOne S) * ↑f = ↑α := by
      change (β : WithOne S) * ↑(β' * α) = ↑α
      rw [WithOne.coe_mul, hm, ← mul_assoc, ← mul_assoc, ← hβ'_coe, ← hm]
    have hβf : α = β * f := WithOne.coe_inj.mp (by rw [WithOne.coe_mul, hβf_coe])
    have hff : IsIdempotentElem f := by
      change (β' * α) * (β' * α) = β' * α
      calc (β' * α) * (β' * α) = β' * (e * α) := by change _ = β' * ((α * β') * α); simp [mul_assoc]
        _ = β' * α := by rw [heα]
    exact ⟨e, f, hee, hff, heβ, hβf⟩
  · have hαf : α = α * f := by rw [hβf, mul_assoc, hf.eq]
    exact ⟨↑e, ↑f, by rw [← WithOne.coe_mul, ← heβ], by rw [← WithOne.coe_mul, ← hβf],
      by rw [← WithOne.coe_mul, ← hαf]⟩

/-- In a semilattice semigroup `S`, `MitschLE e f` holds if and only if `e = e * f` and
`e = f * e`. -/
theorem mitschLE_iff_of_isSemilatticeSemigroup {S : Type*} [Semigroup S]
    (hSL : IsSemilatticeSemigroup S) {e f : S} :
    MitschLE e f ↔ e = e * f ∧ e = f * e := by
  refine ⟨fun ⟨l, _, hl, _, _⟩ ↦ ?_, fun ⟨hef, hfe⟩ ↦ ?_⟩
  · have hef : e = e * f := WithOne.coe_inj.mp <| by
      rw [WithOne.coe_mul, hl, mul_assoc, ← WithOne.coe_mul, hSL.1 f, ← hl]
    exact ⟨hef, by rw [hSL.2 f e, ← hef]⟩
  · exact ⟨↑e, ↑e, by rw [← WithOne.coe_mul, ← hef], by rw [← WithOne.coe_mul, ← hfe],
      by rw [← WithOne.coe_mul, hSL.1 e]⟩

/-! ### 2. Relational Characterizations on `\mathcal{P}_n` and `\mathcal{OCT}_n` -/

/-- Relational composite $\alpha\beta^{-1} = \{(x, y) \in [n] \times [n] \mid \exists z,\,
x\beta = y\alpha = z\}$ for partial transformations `α, β : PartialTrans n`. -/
def partialRelCompInv {n : ℕ} (α β : PartialTrans n) : Set (Chain n × Chain n) :=
  {p | ∃ z : Chain n, β.toFun p.1 = some z ∧ α.toFun p.2 = some z}
lemma partialRelCompInv_def {n : ℕ} (α β : PartialTrans n) :
    partialRelCompInv α β = {p | ∃ z : Chain n, β.toFun p.1 = some z ∧ α.toFun p.2 = some z} := rfl
@[simp, grind =] theorem mem_partialRelCompInv_iff {n : ℕ} {α β : PartialTrans n}
    {p : Chain n × Chain n} :
    p ∈ partialRelCompInv α β ↔ ∃ z : Chain n, β.toFun p.1 = some z ∧ α.toFun p.2 = some z :=
  Iff.rfl

/-- Partial-transformation kernel relation $\alpha\alpha^{-1} = \{(x, y) \in \mathrm{dom}\,\alpha
\times \mathrm{dom}\,\alpha \mid x\alpha = y\alpha\}$ on `Chain n`. -/
def partialRelKer {n : ℕ} (α : PartialTrans n) : Set (Chain n × Chain n) :=
  partialRelCompInv α α
lemma partialRelKer_def {n : ℕ} (α : PartialTrans n) :
    partialRelKer α = partialRelCompInv α α := rfl
@[simp, grind =] theorem mem_partialRelKer_iff {n : ℕ} {α : PartialTrans n}
    {p : Chain n × Chain n} :
    p ∈ partialRelKer α ↔ ∃ z : Chain n, α.toFun p.1 = some z ∧ α.toFun p.2 = some z := Iff.rfl

/-- Characterization of Mitsch's natural partial order on the partial transformation monoid
`PartialTrans n` in terms of domains, images, and kernel relations. -/
theorem partialTrans_mitschLE_iff {n : ℕ} {α β : PartialTrans n} :
    MitschLE α β ↔
      dom α ⊆ dom β ∧ im α ⊆ im β ∧
        partialRelCompInv α β ⊆ partialRelKer α ∧
        partialRelKer β ∩ (dom β ×ˢ dom α) ⊆ partialRelKer α := by
  classical
  rw [mitschLE_monoid_iff]
  refine ⟨fun ⟨l, m, hl, hm, hαm⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨hdom, him, hcomp, hker⟩ ↦ ?_⟩
  · intro x hx hβx
    have hmx : α.toFun x = (β.toFun x).bind m.toFun := congrArg (fun γ ↦ γ.toFun x) hm
    rw [hβx] at hmx; exact hx hmx
  · intro w ⟨x, hx⟩
    have hlx : α.toFun x = (l.toFun x).bind β.toFun := congrArg (fun γ ↦ γ.toFun x) hl
    rw [hx] at hlx
    rcases hlu : l.toFun x with _ | u <;> rw [hlu] at hlx
    · cases hlx
    · exact ⟨u, hlx.symm⟩
  · rintro ⟨x, y⟩ ⟨z, hβx, hαy⟩
    have hαmy : α.toFun y = (α.toFun y).bind m.toFun := congrArg (fun γ ↦ γ.toFun y) hαm
    have hmx : α.toFun x = (β.toFun x).bind m.toFun := congrArg (fun γ ↦ γ.toFun x) hm
    rw [hαy] at hαmy; rw [hβx] at hmx
    exact ⟨z, hmx.trans hαmy.symm, hαy⟩
  · rintro ⟨x, y⟩ ⟨⟨z, hβx, hβy⟩, _, hy⟩
    rcases hαy : α.toFun y with _ | w
    · exact (hy hαy).elim
    · have hmy : α.toFun y = (β.toFun y).bind m.toFun := congrArg (fun γ ↦ γ.toFun y) hm
      have hmx : α.toFun x = (β.toFun x).bind m.toFun := congrArg (fun γ ↦ γ.toFun x) hm
      rw [hαy, hβy] at hmy; rw [hβx, ← hmy] at hmx
      exact ⟨w, hmx, hαy⟩
  · obtain ⟨l, hl⟩ :=
      Semigroup.greenLLE_monoid_iff.mp (partialTrans_greenLLE_iff_im_subset.mpr him)
    let m : PartialTrans n :=
      ⟨fun z ↦ if hz : ∃ y : Chain n, y ∈ dom α ∧ β.toFun y = some z then
          α.toFun (Classical.choose hz) else none⟩
    have hm_indep : ∀ {y₁ y₂ z : Chain n}, y₁ ∈ dom α → β.toFun y₁ = some z →
        y₂ ∈ dom α → β.toFun y₂ = some z → α.toFun y₁ = α.toFun y₂ := by
      intro y₁ y₂ z _ hβ₁ hy₂ hβ₂
      obtain ⟨w, hw₁, hw₂⟩ := @hker (y₁, y₂) ⟨⟨z, hβ₁, hβ₂⟩, ⟨by simp [hβ₁], hy₂⟩⟩
      exact hw₁.trans hw₂.symm
    refine ⟨l, m, hl.symm, PartialTrans.ext (funext fun x ↦ ?_),
      PartialTrans.ext (funext fun x ↦ ?_)⟩
    · change α.toFun x = (β.toFun x).bind m.toFun
      by_cases hxα : x ∈ dom α
      · rcases hβx : β.toFun x with _ | z
        · exact (hdom hxα hβx).elim
        · have hz : ∃ y : Chain n, y ∈ dom α ∧ β.toFun y = some z := ⟨x, hxα, hβx⟩
          obtain ⟨hy₀, hβy₀⟩ := Classical.choose_spec hz
          change α.toFun x = m.toFun z; simp only [m, hz, ↓reduceDIte]
          exact hm_indep hxα hβx hy₀ hβy₀
      · rw [Classical.not_not.mp hxα]
        rcases hβx : β.toFun x with _ | z
        · rfl
        · change none = m.toFun z
          have hnotz : ¬∃ y : Chain n, y ∈ dom α ∧ β.toFun y = some z := fun ⟨y, hyα, hβy⟩ ↦ by
            obtain ⟨w, hwx, _⟩ := @hker (x, y) ⟨⟨z, hβx, hβy⟩, ⟨by simp [hβx], hyα⟩⟩
            exact hxα (by simp [hwx])
          simp only [m, hnotz, ↓reduceDIte]
    · change α.toFun x = (α.toFun x).bind m.toFun
      rcases hαx : α.toFun x with _ | w
      · rfl
      · obtain ⟨u, hβu⟩ := him ⟨x, hαx⟩
        obtain ⟨w', hαu, hαx'⟩ := @hcomp (u, x) ⟨w, hβu, hαx⟩
        have hαu' : α.toFun u = some w := (Option.some.inj (hαx'.symm.trans hαx)) ▸ hαu
        have huα : u ∈ dom α := by simp [hαu']
        have hz : ∃ y : Chain n, y ∈ dom α ∧ β.toFun y = some w := ⟨u, huα, hβu⟩
        obtain ⟨hy₀, hβy₀⟩ := Classical.choose_spec hz
        change some w = m.toFun w
        simp only [m, hz, ↓reduceDIte]
        exact hαu'.symm.trans (hm_indep huα hβu hy₀ hβy₀)

/-- Relational composite $\alpha\beta^{-1} = \{(x, y) \in [n] \times [n] \mid x\beta = y\alpha\}$
for `α, β : OCT n`. -/
def octRelCompInv {n : ℕ} (α β : OCT n) : Set (Chain n × Chain n) :=
  {p | octEval β p.1 = octEval α p.2}
lemma octRelCompInv_def {n : ℕ} (α β : OCT n) :
    octRelCompInv α β = {p | octEval β p.1 = octEval α p.2} := rfl
@[simp, grind =] theorem mem_octRelCompInv_iff {n : ℕ} {α β : OCT n} {p : Chain n × Chain n} :
    p ∈ octRelCompInv α β ↔ octEval β p.1 = octEval α p.2 := Iff.rfl

/-- Kernel relation $\alpha\alpha^{-1} = \{(x, y) \in [n] \times [n] \mid x\alpha = y\alpha\}$
for `α : OCT n`. -/
def octRelKer {n : ℕ} (α : OCT n) : Set (Chain n × Chain n) :=
  {p | octEval α p.1 = octEval α p.2}
lemma octRelKer_def {n : ℕ} (α : OCT n) :
    octRelKer α = {p | octEval α p.1 = octEval α p.2} := rfl
@[simp, grind =] theorem mem_octRelKer_iff {n : ℕ} {α : OCT n} {p : Chain n × Chain n} :
    p ∈ octRelKer α ↔ octEval α p.1 = octEval α p.2 := Iff.rfl

/-- Compatibility of `octRelCompInv` with `partialRelCompInv` along `octToPartialTrans`. -/
theorem octRelCompInv_eq_partialRelCompInv {n : ℕ} (α β : OCT n) :
    octRelCompInv α β = partialRelCompInv (octToPartialTrans α) (octToPartialTrans β) := by
  ext ⟨x, y⟩; simp [eq_comm]

/-- Compatibility of `octRelKer` with `partialRelKer` along `octToPartialTrans`. -/
theorem octRelKer_eq_partialRelKer {n : ℕ} (α : OCT n) :
    octRelKer α = partialRelKer (octToPartialTrans α) := by
  rw [partialRelKer_def, ← octRelCompInv_eq_partialRelCompInv]; rfl

/-- If `octRelCompInv α β ⊆ octRelKer α`, then for every `y ∈ octIm α` the `β`-fiber over `y` is
contained in the `α`-fiber over `y`. -/
theorem oct_preimage_subset_of_relCompInv_subset {n : ℕ} {α β : OCT n}
    (h : octRelCompInv α β ⊆ octRelKer α) {y : Chain n} (hy : y ∈ octIm α) :
    octEval β ⁻¹' {y} ⊆ octEval α ⁻¹' {y} := by
  obtain ⟨b, hb⟩ := hy
  intro x hx
  have hxb : (x, b) ∈ octRelCompInv α β := hx.trans hb.symm
  exact (h hxb).trans hb

/-- Finset fiber version of `oct_preimage_subset_of_relCompInv_subset` for `octPreimageNat`. -/
theorem octPreimageNat_subset_of_relCompInv_subset {n : ℕ} {α β : OCT n}
    (h : octRelCompInv α β ⊆ octRelKer α) {m : ℕ} (hm : m ∈ Subtype.val '' octIm α) :
    octPreimageNat β m ⊆ octPreimageNat α m := by
  obtain ⟨y, hy, rfl⟩ := hm
  intro u hu
  have huβ : octEval β u = y := Subtype.ext (mem_octPreimageNat_iff.mp hu)
  have huα : octEval α u = y := oct_preimage_subset_of_relCompInv_subset h hy huβ
  exact mem_octPreimageNat_iff.mpr (congrArg Subtype.val huα)

/-! ### 3. Natural Partial Order on `\mathcal{OCT}_n` and `n = 10` Benchmark -/

/-- A constant mapping `octConst c` in `OCT n` satisfies `MitschLE (octConst c) β` if and only if
`c ∈ octIm β`. -/
theorem oct_mitschLE_const_iff {n : ℕ} (c : Chain n) (β : OCT n) :
    MitschLE (octConst c) β ↔ c ∈ octIm β := by
  rw [mitschLE_monoid_iff]
  refine ⟨fun ⟨l, _, hl, _, _⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · exact ⟨octEval l c, (congrArg (fun γ ↦ octEval γ c) hl).symm⟩
  · refine ⟨octConst y, octConst c, oct_ext fun _ ↦ hy.symm, oct_ext fun _ ↦ rfl,
      oct_ext fun _ ↦ rfl⟩

/-- Any `α : OCT n` taking a constant value `c` satisfies `MitschLE α β` if and only if
`c ∈ octIm β`. -/
theorem oct_mitschLE_iff_of_forall_eval_eq {n : ℕ} {α β : OCT n} {c : Chain n}
    (hα : ∀ u : Chain n, octEval α u = c) :
    MitschLE α β ↔ c ∈ octIm β := by
  have hα_eq : α = octConst c := oct_ext hα
  rw [hα_eq, oct_mitschLE_const_iff]

/-- Helper for adjacent-block boundary values under `MitschLE α β` in `OCT n`. -/
private theorem oct_boundary_eval_eq_of_mitschLE {n p x : ℕ} {α β : OCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasOCTBlockForm α p x A) (hLE : MitschLE α β) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) :
    (octEval β ((A i).max' (hα.nonempty ⟨hi1, hip.le⟩)) : ℕ) = x + i ∧
      (octEval β ((A (i + 1)).min' (hα.nonempty ⟨by omega, hip⟩)) : ℕ) = x + (i + 1) := by
  obtain ⟨_, m, _, hm, hαm⟩ := mitschLE_monoid_iff.mp hLE
  have hxp : x + p ≤ n := hα.add_le_n
  let ci : Chain n := mkChain (x + i) (by omega) (by omega)
  let ci1 : Chain n := mkChain (x + (i + 1)) (by omega) (by omega)
  obtain ⟨ai, hai⟩ := hα.nonempty ⟨hi1, hip.le⟩
  obtain ⟨ai1, hai1⟩ := hα.nonempty ⟨by omega, hip⟩
  have hα_ai : octEval α ai = ci := Subtype.ext (hα.eval_eq ⟨hi1, hip.le⟩ hai)
  have hα_ai1 : octEval α ai1 = ci1 := Subtype.ext (hα.eval_eq ⟨by omega, hip⟩ hai1)
  have hm_ci : octEval m ci = ci := by
    calc
      octEval m ci = octEval m (octEval α ai) := by rw [hα_ai]
      _ = octEval (α * m) ai := rfl
      _ = octEval α ai := by rw [← hαm]
      _ = ci := hα_ai
  have hm_ci1 : octEval m ci1 = ci1 := by
    calc
      octEval m ci1 = octEval m (octEval α ai1) := by rw [hα_ai1]
      _ = octEval (α * m) ai1 := rfl
      _ = octEval α ai1 := by rw [← hαm]
      _ = ci1 := hα_ai1
  let u : Chain n := (A i).max' (hα.nonempty ⟨hi1, hip.le⟩)
  let v : Chain n := (A (i + 1)).min' (hα.nonempty ⟨by omega, hip⟩)
  have hu : u ∈ A i := Finset.max'_mem (A i) _
  have hv : v ∈ A (i + 1) := Finset.min'_mem (A (i + 1)) _
  have hm_βu : (octEval m (octEval β u) : ℕ) = x + i := by
    change (octEval (β * m) u : ℕ) = x + i
    rw [← hm]; exact hα.eval_eq ⟨hi1, hip.le⟩ hu
  have hm_βv : (octEval m (octEval β v) : ℕ) = x + (i + 1) := by
    change (octEval (β * m) v : ℕ) = x + (i + 1)
    rw [← hm]; exact hα.eval_eq ⟨by omega, hip⟩ hv
  have hβu_le : (octEval β u : ℕ) ≤ x + i := by
    by_contra hgt
    have hle : ci1 ≤ octEval β u := by change x + (i + 1) ≤ (octEval β u : ℕ); omega
    have hmle : (octEval m ci1 : ℕ) ≤ (octEval m (octEval β u) : ℕ) := octEval_monotone m hle
    rw [hm_ci1, coe_mkChain, hm_βu] at hmle; omega
  have hβv_ge : x + (i + 1) ≤ (octEval β v : ℕ) := by
    by_contra hlt
    have hle : octEval β v ≤ ci := by change (octEval β v : ℕ) ≤ x + i; omega
    have hmle : (octEval m (octEval β v) : ℕ) ≤ (octEval m ci : ℕ) := octEval_monotone m hle
    rw [hm_ci, coe_mkChain, hm_βv] at hmle; omega
  have huv : (v : ℕ) = (u : ℕ) + 1 := hα.min_succ_eq_max_add_one hi1 hip
  have hstep := (isContractionMap_and_monotone_iff_step.mp
    ⟨octEval_isContraction β, octEval_monotone β⟩ u v huv).2
  change (octEval β u : ℕ) = x + i ∧ (octEval β v : ℕ) = x + (i + 1)
  exact ⟨by omega, by omega⟩

/-- Unified block-form characterization of `MitschLE α β` in `OCT n` for all ranks `2 ≤ p ≤ n`. -/
private theorem oct_mitschLE_iff_of_hasOCTBlockForm_two_le {n p x : ℕ} {α β : OCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasOCTBlockForm α p x A) (hp : 2 ≤ p) :
    MitschLE α β ↔
      octIm α ⊆ octIm β ∧
        (∀ i ∈ Set.Icc 2 (p - 1), octPreimageNat β (x + i) = A i) ∧
        (octEval β ((A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)) : ℕ) = x + 1 ∧
        (octEval β ((A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)) : ℕ) = x + p := by
  refine ⟨fun hLE ↦ ?_, fun ⟨_, hmid, hmax1, hminp⟩ ↦ ?_⟩
  · have hP := partialTrans_mitschLE_iff.mp (hLE.map octToPartialTrans)
    have him : octIm α ⊆ octIm β := by simpa only [im_octToPartialTrans] using hP.2.1
    have hcomp : octRelCompInv α β ⊆ octRelKer α := by
      rw [octRelCompInv_eq_partialRelCompInv, octRelKer_eq_partialRelKer]
      exact hP.2.2.1
    have h1 := (oct_boundary_eval_eq_of_mitschLE hα hLE le_rfl (by omega)).1
    have hp'' : (octEval β ((A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)) : ℕ) = x + p := by
      rcases p with _ | _ | k
      · omega
      · omega
      · exact (oct_boundary_eval_eq_of_mitschLE hα hLE (i := k + 1) (by omega) (by omega)).2
    refine ⟨him, fun i hi ↦ ?_, h1, hp''⟩
    have hi_mem : i ∈ Set.Icc 1 p := ⟨by have := hi.1; omega, by have := hi.2; omega⟩
    have hsub : octPreimageNat β (x + i) ⊆ A i := by
      rw [hα.block_eq hi_mem]
      exact octPreimageNat_subset_of_relCompInv_subset hcomp
        (by rw [hα.im_val_eq]; exact ⟨by have := hi.1; omega, by have := hi.2; omega⟩)
    refine Finset.Subset.antisymm hsub fun a ha ↦ mem_octPreimageNat_iff.mpr ?_
    have hmin_i : (octEval β ((A i).min' (hα.nonempty hi_mem)) : ℕ) = x + i := by
      rcases i with _ | _ | j
      · have := hi.1; omega
      · have := hi.1; omega
      · exact (oct_boundary_eval_eq_of_mitschLE hα hLE (i := j + 1)
          (by omega) (by have := hi.2; omega)).2
    have hmax_i := (oct_boundary_eval_eq_of_mitschLE hα hLE (i := i)
      (by have := hi.1; omega) (by have := hi.2; omega)).1
    have hle1 : (octEval β ((A i).min' (hα.nonempty hi_mem)) : ℕ) ≤ (octEval β a : ℕ) :=
      octEval_monotone β (Finset.min'_le (A i) a ha)
    have hle2 : (octEval β a : ℕ) ≤ (octEval β ((A i).max' (hα.nonempty hi_mem)) : ℕ) :=
      octEval_monotone β (Finset.le_max' (A i) a ha)
    omega
  · rw [mitschLE_monoid_iff]
    have hxp : x + p ≤ n := hα.add_le_n
    let u₁ : Chain n := (A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)
    let vp : Chain n := (A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)
    change (octEval β u₁ : ℕ) = x + 1 at hmax1
    change (octEval β vp : ℕ) = x + p at hminp
    let c₁ : Chain n := mkChain (x + 1) (by omega) (by omega)
    let cp : Chain n := mkChain (x + p) (by omega) hxp
    have hu₁vp : u₁ ≤ vp := (hα.lt_of_lt ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
      (Finset.max'_mem (A 1) _) (Finset.min'_mem (A p) _)).le
    have hc₁cp : c₁ ≤ cp := by change x + 1 ≤ x + p; omega
    refine ⟨octClamp u₁ vp, octClamp c₁ cp, oct_ext fun a ↦ Subtype.ext ?_,
      oct_ext fun a ↦ Subtype.ext ?_, oct_ext fun a ↦ ?_⟩
    · obtain ⟨i, hi, ha⟩ := hα.exists_mem a
      rw [hα.eval_eq hi ha, octEval_mul, octEval_octClamp]
      rcases eq_or_lt_of_le hi.1 with rfl | hi1
      · rw [chainClamp_of_le_left hu₁vp (Finset.le_max' (A 1) a ha), hmax1]
      · rcases eq_or_lt_of_le hi.2 with hip_eq | hip
        · subst hip_eq
          rw [chainClamp_of_right_le (Finset.min'_le (A i) a ha), hminp]
        · have hu₁a : u₁ ≤ a := (hα.lt_of_lt ⟨le_rfl, by omega⟩ hi hi1
            (Finset.max'_mem (A 1) _) ha).le
          have havp : a ≤ vp := (hα.lt_of_lt hi ⟨by omega, le_rfl⟩ hip
            ha (Finset.min'_mem (A p) _)).le
          rw [chainClamp_of_mem_Icc hu₁a havp]
          have ha_pre : a ∈ octPreimageNat β (x + i) := by
            rw [hmid i ⟨by omega, by omega⟩]; exact ha
          exact (mem_octPreimageNat_iff.mp ha_pre).symm
    · obtain ⟨i, hi, ha⟩ := hα.exists_mem a
      rw [hα.eval_eq hi ha, octEval_mul, octEval_octClamp]
      rcases eq_or_lt_of_le hi.1 with rfl | hi1
      · have hβa_le : octEval β a ≤ c₁ := by
          have : (octEval β a : ℕ) ≤ (octEval β u₁ : ℕ) :=
            octEval_monotone β (Finset.le_max' (A 1) a ha)
          change (octEval β a : ℕ) ≤ x + 1; omega
        rw [chainClamp_of_le_left hc₁cp hβa_le]; rfl
      · rcases eq_or_lt_of_le hi.2 with hip_eq | hip
        · subst hip_eq
          have hcp_le : cp ≤ octEval β a := by
            have : (octEval β vp : ℕ) ≤ (octEval β a : ℕ) :=
              octEval_monotone β (Finset.min'_le (A i) a ha)
            change x + i ≤ (octEval β a : ℕ); omega
          rw [chainClamp_of_right_le hcp_le]; rfl
        · have hβa_eq : (octEval β a : ℕ) = x + i := by
            have ha_pre : a ∈ octPreimageNat β (x + i) := by
              rw [hmid i ⟨by omega, by omega⟩]; exact ha
            exact mem_octPreimageNat_iff.mp ha_pre
          have hc₁a : c₁ ≤ octEval β a := by change x + 1 ≤ (octEval β a : ℕ); omega
          have hacp : octEval β a ≤ cp := by change (octEval β a : ℕ) ≤ x + p; omega
          rw [chainClamp_of_mem_Icc hc₁a hacp, hβa_eq]
    · obtain ⟨i, hi, ha⟩ := hα.exists_mem a
      have hαa : (octEval α a : ℕ) = x + i := hα.eval_eq hi ha
      have hc₁α : c₁ ≤ octEval α a := by
        change x + 1 ≤ (octEval α a : ℕ); have := hi.1; omega
      have hαcp : octEval α a ≤ cp := by
        change (octEval α a : ℕ) ≤ x + p; have := hi.2; omega
      rw [octEval_mul, octEval_octClamp, chainClamp_of_mem_Icc hc₁α hαcp]

/-- Rank-2 characterization of Mitsch's natural partial order on `OCT n`: when
`HasOCTBlockForm α 2 x A`, `MitschLE α β` holds if and only if `octIm α ⊆ octIm β`,
`(octEval β (max A₁) : ℕ) = x + 1`, and `(octEval β (min A₂) : ℕ) = x + 2`. -/
theorem oct_mitschLE_iff_of_hasOCTBlockForm_two {n x : ℕ} {α β : OCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasOCTBlockForm α 2 x A) :
    MitschLE α β ↔
      octIm α ⊆ octIm β ∧
        (octEval β ((A 1).max' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = x + 1 ∧
        (octEval β ((A 2).min' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = x + 2 := by
  rw [oct_mitschLE_iff_of_hasOCTBlockForm_two_le hα le_rfl]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩,
    fun ⟨h1, h3, h4⟩ ↦ ⟨h1, fun i hi ↦ by have := hi.1; have := hi.2; omega, h3, h4⟩⟩

/-- General block-form characterization of Mitsch's natural partial order on `OCT n` for rank
`3 ≤ p ≤ n`: when `HasOCTBlockForm α p x A`, `MitschLE α β` holds if and only if
`octIm α ⊆ octIm β`, every interior fiber `octPreimageNat β (x + i)` (`2 ≤ i ≤ p - 1`) equals
`A i`, `(octEval β (max A₁) : ℕ) = x + 1`, and `(octEval β (min Aₚ) : ℕ) = x + p`. -/
theorem oct_mitschLE_iff_of_hasOCTBlockForm {n p x : ℕ} {α β : OCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasOCTBlockForm α p x A) (hp : 3 ≤ p) :
    MitschLE α β ↔
      octIm α ⊆ octIm β ∧
        (∀ i ∈ Set.Icc 2 (p - 1), octPreimageNat β (x + i) = A i) ∧
        (octEval β ((A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)) : ℕ) = x + 1 ∧
        (octEval β ((A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)) : ℕ) = x + p :=
  oct_mitschLE_iff_of_hasOCTBlockForm_two_le hα (by omega)

/-! #### Benchmark Transformations on `Chain 10` -/

/-- Rank-5 transformation `α ∈ OCT 10` sending `{1,2,3} ↦ 4`, `{4,5} ↦ 5`, `6 ↦ 6`, `{7,8} ↦ 7`,
and `{9,10} ↦ 8`. -/
def example27Alpha : OCT 10 :=
  mkOCT
    (fun u ↦ mkChain (if (u : ℕ) ≤ 3 then 4 else if (u : ℕ) ≤ 5 then 5 else if (u : ℕ) = 6 then 6
      else if (u : ℕ) ≤ 8 then 7 else 8) (by split_ifs <;> omega) (by split_ifs <;> omega))
    (by exact (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦ by
      have : (x : ℕ) ≤ (y : ℕ) := hxy
      refine ⟨by change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega,
        by simp only [coe_mkChain]; split_ifs <;> omega⟩).1)
    (by intro x y hxy; have : (x : ℕ) ≤ (y : ℕ) := hxy
        change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega)
@[simp, grind =] theorem coe_octEval_example27Alpha (u : Chain 10) :
    (octEval example27Alpha u : ℕ) = if (u : ℕ) ≤ 3 then 4 else if (u : ℕ) ≤ 5 then 5
      else if (u : ℕ) = 6 then 6 else if (u : ℕ) ≤ 8 then 7 else 8 := rfl

/-- Transformation `β₁ ∈ OCT 10` sending `{1,2} ↦ 3`, `3 ↦ 4`, `{4,5} ↦ 5`, `6 ↦ 6`, `{7,8} ↦ 7`,
`9 ↦ 8`, and `10 ↦ 9`. -/
def example27Beta1 : OCT 10 :=
  mkOCT
    (fun u ↦ mkChain (if (u : ℕ) ≤ 2 then 3 else if (u : ℕ) = 3 then 4 else if (u : ℕ) ≤ 5 then 5
      else if (u : ℕ) = 6 then 6 else if (u : ℕ) ≤ 8 then 7 else if (u : ℕ) = 9 then 8 else 9)
      (by split_ifs <;> omega) (by split_ifs <;> omega))
    (by exact (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦ by
      have : (x : ℕ) ≤ (y : ℕ) := hxy; have := x.2.1; have := y.2.2
      refine ⟨by change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega,
        by simp only [coe_mkChain]; split_ifs <;> omega⟩).1)
    (by intro x y hxy; have : (x : ℕ) ≤ (y : ℕ) := hxy
        change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega)
@[simp, grind =] theorem coe_octEval_example27Beta1 (u : Chain 10) :
    (octEval example27Beta1 u : ℕ) = if (u : ℕ) ≤ 2 then 3 else if (u : ℕ) = 3 then 4
      else if (u : ℕ) ≤ 5 then 5 else if (u : ℕ) = 6 then 6 else if (u : ℕ) ≤ 8 then 7
      else if (u : ℕ) = 9 then 8 else 9 := rfl

/-- Transformation `β₂ ∈ OCT 10` sending `{1,2} ↦ 3`, `3 ↦ 4`, `4 ↦ 5`, `5 ↦ 6`, `{6,7,8} ↦ 7`,
`9 ↦ 8`, and `10 ↦ 9`. -/
def example27Beta2 : OCT 10 :=
  mkOCT
    (fun u ↦ mkChain (if (u : ℕ) ≤ 2 then 3 else if (u : ℕ) = 3 then 4 else if (u : ℕ) = 4 then 5
      else if (u : ℕ) = 5 then 6 else if (u : ℕ) ≤ 8 then 7 else if (u : ℕ) = 9 then 8 else 9)
      (by split_ifs <;> omega) (by split_ifs <;> omega))
    (by exact (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦ by
      have : (x : ℕ) ≤ (y : ℕ) := hxy; have := x.2.1; have := y.2.2
      refine ⟨by change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega,
        by simp only [coe_mkChain]; split_ifs <;> omega⟩).1)
    (by intro x y hxy; have : (x : ℕ) ≤ (y : ℕ) := hxy
        change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega)
@[simp, grind =] theorem coe_octEval_example27Beta2 (u : Chain 10) :
    (octEval example27Beta2 u : ℕ) = if (u : ℕ) ≤ 2 then 3 else if (u : ℕ) = 3 then 4
      else if (u : ℕ) = 4 then 5 else if (u : ℕ) = 5 then 6 else if (u : ℕ) ≤ 8 then 7
      else if (u : ℕ) = 9 then 8 else 9 := rfl

/-- Left multiplier `λ = octClamp 3 9` in `OCT 10` clamping `[10]` onto `{3, ..., 9}`. -/
def example27Lambda : OCT 10 :=
  octClamp (mkChain 3 (by decide) (by decide)) (mkChain 9 (by decide) (by decide))

/-- Right multiplier `μ = octClamp 4 8` in `OCT 10` clamping `[10]` onto `{4, ..., 8}`. -/
def example27Mu : OCT 10 :=
  octClamp (mkChain 4 (by decide) (by decide)) (mkChain 8 (by decide) (by decide))

private theorem chain10_val_cases (u : Chain 10) :
    (u : ℕ) = 1 ∨ (u : ℕ) = 2 ∨ (u : ℕ) = 3 ∨ (u : ℕ) = 4 ∨ (u : ℕ) = 5 ∨
      (u : ℕ) = 6 ∨ (u : ℕ) = 7 ∨ (u : ℕ) = 8 ∨ (u : ℕ) = 9 ∨ (u : ℕ) = 10 := by
  have := u.2.1; have := u.2.2; omega

/-- Left factorization `example27Alpha = example27Lambda * example27Beta1` in `OCT 10`. -/
theorem example27_alpha_eq_lambda_mul_beta1 :
    example27Alpha = example27Lambda * example27Beta1 :=
  oct_ext fun u ↦ Subtype.ext <| by
    rcases chain10_val_cases u with h | h | h | h | h | h | h | h | h | h <;>
      simp [h, example27Lambda]

/-- Right factorization `example27Alpha = example27Beta1 * example27Mu` in `OCT 10`. -/
theorem example27_alpha_eq_beta1_mul_mu :
    example27Alpha = example27Beta1 * example27Mu :=
  oct_ext fun u ↦ Subtype.ext <| by
    rcases chain10_val_cases u with h | h | h | h | h | h | h | h | h | h <;>
      simp [h, example27Mu]

/-- Right stabilization `example27Alpha = example27Alpha * example27Mu` in `OCT 10`. -/
theorem example27_alpha_eq_alpha_mul_mu :
    example27Alpha = example27Alpha * example27Mu :=
  oct_ext fun u ↦ Subtype.ext <| by
    rcases chain10_val_cases u with h | h | h | h | h | h | h | h | h | h <;>
      simp [h, example27Mu]

/-- In `OCT 10`, `MitschLE example27Alpha example27Beta1` holds via `example27Lambda` and
`example27Mu`. -/
theorem example27_alpha_le_beta1 : MitschLE example27Alpha example27Beta1 :=
  mitschLE_monoid_iff.mpr ⟨example27Lambda, example27Mu, example27_alpha_eq_lambda_mul_beta1,
    example27_alpha_eq_beta1_mul_mu, example27_alpha_eq_alpha_mul_mu⟩

/-- In `OCT 10`, `¬ MitschLE example27Alpha example27Beta2` because any right multiplier `m` with
`example27Alpha = example27Beta2 * m` would map `7 ↦ 6` and `8 ↦ 8`, violating contractivity. -/
theorem example27_not_alpha_le_beta2 : ¬ MitschLE example27Alpha example27Beta2 := by
  intro hLE
  obtain ⟨_, m, _, hm, _⟩ := mitschLE_monoid_iff.mp hLE
  let u6 : Chain 10 := mkChain 6 (by decide) (by decide)
  let u7 : Chain 10 := mkChain 7 (by decide) (by decide)
  let u8 : Chain 10 := mkChain 8 (by decide) (by decide)
  let u9 : Chain 10 := mkChain 9 (by decide) (by decide)
  have hβ6 : octEval example27Beta2 u6 = u7 := Subtype.ext (by simp [u6, u7])
  have hβ9 : octEval example27Beta2 u9 = u8 := Subtype.ext (by simp [u9, u8])
  have hm7 : (octEval m u7 : ℕ) = 6 := by
    have h6 := congrArg (fun γ : OCT 10 ↦ (octEval γ u6 : ℕ)) hm
    rw [octEval_mul, hβ6] at h6; exact h6.symm.trans (by simp [u6])
  have hm8 : (octEval m u8 : ℕ) = 8 := by
    have h9 := congrArg (fun γ : OCT 10 ↦ (octEval γ u9 : ℕ)) hm
    rw [octEval_mul, hβ9] at h9; exact h9.symm.trans (by simp [u9])
  have hstep := (isContractionMap_and_monotone_iff_step.mp
    ⟨octEval_isContraction m, octEval_monotone m⟩ u7 u8 rfl).2
  omega

/-! ### 4. Natural Partial Order on `\mathcal{ODCT}_n` and Counterexamples -/

namespace HasODCTBlockForm

/-- Lower bound `1 ≤ p` from `HasODCTBlockForm α p A`. -/
theorem one_le_p {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) : 1 ≤ p := HasOCTBlockForm.one_le_p h

/-- Positivity `1 ≤ n` from `HasODCTBlockForm α p A`. -/
theorem one_le_n {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) : 1 ≤ n := HasOCTBlockForm.one_le_n h

/-- Nonemptiness of each block `A i` (`i ∈ Set.Icc 1 p`) in `HasODCTBlockForm α p A`. -/
theorem nonempty {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) : (A i).Nonempty :=
  HasOCTBlockForm.nonempty h hi

end HasODCTBlockForm

@[simp, grind =] theorem odctRank_odctBot {n : ℕ} (hn : 1 ≤ n) : odctRank (odctBot hn) = 1 := by
  have him : odctImFinset (odctBot hn) = {chainBot hn} := by
    ext y; simp only [mem_odctImFinset_iff, mem_odctIm_iff, odctEval_odctBot, Finset.mem_singleton]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨chainBot hn, hy.symm⟩⟩
  rw [odctRank_def, him, Finset.card_singleton]

/-- When `1 ≤ n`, `odctBot hn` is the unique rank-1 element of `ODCT n`. -/
theorem odct_eq_odctBot_iff_odctRank_eq_one {n : ℕ} (hn : 1 ≤ n) {α : ODCT n} :
    α = odctBot hn ↔ odctRank α = 1 := by
  refine ⟨fun h ↦ h ▸ odctRank_odctBot hn, fun hrank ↦ odct_ext fun x ↦ Subtype.ext ?_⟩
  have hle : (odctEval α x : ℕ) ≤ odctRank α := mem_odctIm_iff_val_le_odctRank.mp ⟨x, rfl⟩
  have hge : 1 ≤ (odctEval α x : ℕ) := one_le_val _
  rw [odctEval_odctBot, coe_chainBot]; omega

/-- When `1 ≤ n`, the constant-bottom map `odctBot hn` is the minimum element of `ODCT n` under
Mitsch's natural partial order. -/
theorem odctBot_mitschLE {n : ℕ} (hn : 1 ≤ n) (β : ODCT n) : MitschLE (odctBot hn) β :=
  mitschLE_monoid_iff.mpr ⟨odctBot hn, odctBot hn,
    odct_ext fun _ ↦ (odctEval_chainBot hn β).symm,
    odct_ext fun _ ↦ rfl, odct_ext fun _ ↦ rfl⟩

/-- The canonical embedding `odctToOCT : ODCT n →* OCT n` reflects and preserves Mitsch's natural
partial order: `MitschLE α β` holds in `ODCT n` if and only if
`MitschLE (odctToOCT α) (odctToOCT β)` holds in `OCT n`. -/
theorem odct_mitschLE_iff_oct_mitschLE {n : ℕ} {α β : ODCT n} :
    MitschLE α β ↔ MitschLE (odctToOCT α) (odctToOCT β) := by
  refine ⟨fun h ↦ h.map odctToOCT, fun hOCT ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : α = β := odct_ext fun x ↦ isEmpty_chain_zero.elim x
    exact MitschLE.refl α
  · let p : ℕ := odctRank α
    have hp1 : 1 ≤ p := one_le_odctRank hn α
    rcases eq_or_lt_of_le hp1 with hp_eq | hp2
    · rw [(odct_eq_odctBot_iff_odctRank_eq_one hn).mpr hp_eq.symm]
      exact odctBot_mitschLE hn β
    · let A : ℕ → Finset (Chain n) := fun i ↦ odctPreimageNat α i
      have hα : HasODCTBlockForm α p A := odct_hasODCTBlockForm hn α
      obtain ⟨_, hmid, hmax1, hminp⟩ :=
        (oct_mitschLE_iff_of_hasOCTBlockForm_two_le hα hp2).mp hOCT
      simp only [Nat.zero_add, octEval_odctToOCT, octPreimageNat_odctToOCT] at hmid hmax1 hminp
      let u₁ : Chain n := (A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)
      let vp : Chain n := (A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)
      change (odctEval β u₁ : ℕ) = 1 at hmax1
      change (odctEval β vp : ℕ) = p at hminp
      let cp : Chain n := mkChain p (by omega) (odctRank_le α)
      refine mitschLE_monoid_iff.mpr ⟨odctCap vp, odctCap cp,
        odct_ext fun a ↦ Subtype.ext ?_, odct_ext fun a ↦ Subtype.ext ?_,
        odct_ext fun a ↦ ?_⟩
      · obtain ⟨i, hi, ha⟩ := HasOCTBlockForm.exists_mem hα a
        rw [hα.eval_eq hi ha, odctEval_mul, odctEval_odctCap]
        rcases eq_or_lt_of_le hi.1 with rfl | hi_gt1
        · have havp : a ≤ vp := (HasOCTBlockForm.lt_of_lt hα ⟨le_rfl, by omega⟩
            ⟨by omega, le_rfl⟩ (by omega) ha (Finset.min'_mem (A p) _)).le
          rw [min_eq_left havp]
          have hβa_le : (odctEval β a : ℕ) ≤ 1 := by
            have : (odctEval β a : ℕ) ≤ (odctEval β u₁ : ℕ) :=
              odctEval_monotone β (Finset.le_max' (A 1) a ha)
            omega
          have hβa_ge : 1 ≤ (odctEval β a : ℕ) := one_le_val _
          omega
        · rcases eq_or_lt_of_le hi.2 with hip_eq | hi_ltp
          · rw [hip_eq, min_eq_right (Finset.min'_le (A p) a (hip_eq ▸ ha)), hminp]
          · have havp : a ≤ vp := (HasOCTBlockForm.lt_of_lt hα hi ⟨by omega, le_rfl⟩ hi_ltp
              ha (Finset.min'_mem (A p) _)).le
            rw [min_eq_left havp]
            have ha_pre : a ∈ odctPreimageNat β i := by
              rw [hmid i ⟨by omega, by omega⟩]; exact ha
            exact (mem_odctPreimageNat_iff.mp ha_pre).symm
      · obtain ⟨i, hi, ha⟩ := HasOCTBlockForm.exists_mem hα a
        rw [hα.eval_eq hi ha, odctEval_mul, odctEval_odctCap]
        rcases eq_or_lt_of_le hi.1 with rfl | hi_gt1
        · have hβa_eq : (odctEval β a : ℕ) = 1 := by
            have : (odctEval β a : ℕ) ≤ (odctEval β u₁ : ℕ) :=
              odctEval_monotone β (Finset.le_max' (A 1) a ha)
            have := one_le_val (odctEval β a); omega
          have hβa_le : odctEval β a ≤ cp := by change (odctEval β a : ℕ) ≤ p; omega
          rw [min_eq_left hβa_le, hβa_eq]
        · rcases eq_or_lt_of_le hi.2 with hip_eq | hi_ltp
          · have hcp_le : cp ≤ odctEval β a := by
              have : (odctEval β vp : ℕ) ≤ (odctEval β a : ℕ) :=
                odctEval_monotone β (Finset.min'_le (A p) a (hip_eq ▸ ha))
              change p ≤ (odctEval β a : ℕ); omega
            rw [hip_eq, min_eq_right hcp_le]; rfl
          · have hβa_eq : (odctEval β a : ℕ) = i := by
              have ha_pre : a ∈ odctPreimageNat β i := by
                rw [hmid i ⟨by omega, by omega⟩]; exact ha
              exact mem_odctPreimageNat_iff.mp ha_pre
            have hβa_le : odctEval β a ≤ cp := by
              change (odctEval β a : ℕ) ≤ p; have := hi.2; omega
            rw [min_eq_left hβa_le, hβa_eq]
      · obtain ⟨i, hi, ha⟩ := HasOCTBlockForm.exists_mem hα a
        have hαa : (odctEval α a : ℕ) = i := hα.eval_eq hi ha
        have hle : odctEval α a ≤ cp := by
          change (odctEval α a : ℕ) ≤ p; have := hi.2; omega
        rw [odctEval_mul, odctEval_odctCap, min_eq_left hle]

/-- Unified block-form characterization of `MitschLE α β` on `ODCT n` for all ranks `2 ≤ p ≤ n`. -/
theorem odct_mitschLE_iff_of_hasODCTBlockForm_two_le {n p : ℕ} {α β : ODCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasODCTBlockForm α p A) (hp : 2 ≤ p) :
    MitschLE α β ↔
      ((odctEval β ((A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)) : ℕ) = 1 ∧
        (odctEval β ((A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)) : ℕ) = p) ∧
        ∀ i ∈ Set.Icc 2 (p - 1), odctPreimageNat β i = A i := by
  rw [odct_mitschLE_iff_oct_mitschLE, oct_mitschLE_iff_of_hasOCTBlockForm_two_le hα hp]
  simp only [octIm_odctToOCT, Nat.zero_add, octPreimageNat_odctToOCT, octEval_odctToOCT]
  refine ⟨fun ⟨_, hmid, h1, hp'⟩ ↦ ⟨⟨h1, hp'⟩, hmid⟩, fun ⟨⟨h1, hp'⟩, hmid⟩ ↦ ⟨?_, hmid, h1, hp'⟩⟩
  refine odctIm_subset_iff_odctRank_le.mpr ?_
  rw [hα.odctRank_eq, ← hp']
  exact mem_odctIm_iff_val_le_odctRank.mp ⟨_, rfl⟩

/-- Rank-2 characterization of Mitsch's natural partial order on `ODCT n`: when
`HasODCTBlockForm α 2 A`, `MitschLE α β` holds if and only if `(odctEval β (max A₁) : ℕ) = 1` and
`(odctEval β (min A₂) : ℕ) = 2`. -/
theorem odct_mitschLE_iff_of_hasODCTBlockForm_two {n : ℕ} {α β : ODCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasODCTBlockForm α 2 A) :
    MitschLE α β ↔
      (odctEval β ((A 1).max' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = 1 ∧
        (odctEval β ((A 2).min' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = 2 := by
  rw [odct_mitschLE_iff_of_hasODCTBlockForm_two_le hα le_rfl]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun i hi ↦ by have := hi.1; have := hi.2; omega⟩⟩

/-- Block-form characterization of Mitsch's natural partial order on `ODCT n` for rank
`3 ≤ p ≤ n`: when `HasODCTBlockForm α p A`, `MitschLE α β` holds if and only if
`(odctEval β (max A₁) : ℕ) = 1`, `(odctEval β (min Aₚ) : ℕ) = p`, and `odctPreimageNat β i = A i`
for every `i ∈ Set.Icc 2 (p - 1)`. -/
theorem odct_mitschLE_iff_of_hasODCTBlockForm_three_le {n p : ℕ} {α β : ODCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasODCTBlockForm α p A) (hp : 3 ≤ p) :
    MitschLE α β ↔
      ((odctEval β ((A 1).max' (hα.nonempty ⟨le_rfl, by omega⟩)) : ℕ) = 1 ∧
        (odctEval β ((A p).min' (hα.nonempty ⟨by omega, le_rfl⟩)) : ℕ) = p) ∧
        ∀ i ∈ Set.Icc 2 (p - 1), odctPreimageNat β i = A i :=
  odct_mitschLE_iff_of_hasODCTBlockForm_two_le hα (by omega)

/-- Complete block-form characterization of Mitsch's natural partial order on `ODCT n` across all
ranks `1 ≤ p ≤ n`. -/
theorem odct_mitschLE_iff_of_hasODCTBlockForm {n p : ℕ} {α β : ODCT n}
    {A : ℕ → Finset (Chain n)} (hα : HasODCTBlockForm α p A) :
    MitschLE α β ↔
      p = 1 ∨
        (2 ≤ p ∧
          ((odctEval β ((A 1).max' (hα.nonempty ⟨le_rfl, hα.one_le_p⟩)) : ℕ) = 1 ∧
            (odctEval β ((A p).min' (hα.nonempty ⟨hα.one_le_p, le_rfl⟩)) : ℕ) = p) ∧
          ∀ i ∈ Set.Icc 2 (p - 1), odctPreimageNat β i = A i) := by
  rcases eq_or_lt_of_le hα.one_le_p with rfl | hp2
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    rw [(odct_eq_odctBot_iff_odctRank_eq_one hα.one_le_n).mpr hα.odctRank_eq]
    exact odctBot_mitschLE hα.one_le_n β
  · rw [odct_mitschLE_iff_of_hasODCTBlockForm_two_le hα hp2]
    exact ⟨fun h ↦ Or.inr ⟨hp2, h⟩, fun h ↦ by
      rcases h with hp1 | ⟨_, h'⟩
      · omega
      · exact h'⟩

/-! #### Counterexamples for Quantifier and Boundary-Rank Edge Cases on `\mathcal{ODCT}_n` -/

/-- Rank-4 element `[1, 2, 3, 3, 4]` of `ODCT 5` with blocks `{1}, {2}, {3, 4}, {5}`. -/
def corollary30CounterAlpha : ODCT 5 :=
  mkODCT
    (fun u ↦ mkChain (if (u : ℕ) ≤ 3 then (u : ℕ) else (u : ℕ) - 1)
      (by have := u.2.1; split_ifs <;> omega) (by have := u.2.2; split_ifs <;> omega))
    (by exact (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦ by
      have : (x : ℕ) ≤ (y : ℕ) := hxy
      refine ⟨by change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega,
        by simp only [coe_mkChain]; split_ifs <;> omega⟩).1)
    (by intro x y hxy; have : (x : ℕ) ≤ (y : ℕ) := hxy
        change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega)
    (by intro u; change (mkChain _ _ _ : ℕ) ≤ _; simp only [coe_mkChain]; split_ifs <;> omega)
@[simp, grind =] theorem coe_odctEval_corollary30CounterAlpha (u : Chain 5) :
    (odctEval corollary30CounterAlpha u : ℕ) =
      if (u : ℕ) ≤ 3 then (u : ℕ) else (u : ℕ) - 1 := rfl

/-- Rank-4 element `[1, 2, 3, 4, 4] = odctCap 4` of `ODCT 5` with blocks `{1}, {2}, {3}, {4, 5}`. -/
def corollary30CounterBeta : ODCT 5 :=
  odctCap (mkChain 4 (by decide) (by decide))

/-- Genuine `ODCT 5` counterexample at rank `p = 4` (`3 ≤ p ≤ 5`) showing that requiring
`odctPreimageNat β i = A i` only *for some* `i ∈ Set.Icc 2 (p - 1)` does not imply
`MitschLE α β`. -/
theorem corollary30_some_quantifier_counterexample_fin5 :
    ∃ A : ℕ → Finset (Chain 5),
      ∃ hα : HasODCTBlockForm corollary30CounterAlpha 4 A,
        (odctEval corollary30CounterBeta
          ((A 1).max' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = 1 ∧
        (odctEval corollary30CounterBeta
          ((A 4).min' (hα.nonempty ⟨by decide, by decide⟩)) : ℕ) = 4 ∧
        (∃ i ∈ Set.Icc 2 (4 - 1), odctPreimageNat corollary30CounterBeta i = A i) ∧
        ¬ MitschLE corollary30CounterAlpha corollary30CounterBeta := by
  have hrank : odctRank corollary30CounterAlpha = 4 := by
    have hge4 : 4 ≤ odctRank corollary30CounterAlpha :=
      (mem_odctIm_iff_val_le_odctRank (y := mkChain 4 (by decide) (by decide))).mp
        ⟨mkChain 5 (by decide) (by decide), Subtype.ext rfl⟩
    have hle4 : odctRank corollary30CounterAlpha ≤ 4 := by
      by_contra hgt
      have h5 : mkChain (n := 5) 5 (by decide) (by decide) ∈ odctIm corollary30CounterAlpha :=
        mem_odctIm_iff_val_le_odctRank.mpr
          (by change 5 ≤ odctRank corollary30CounterAlpha; omega)
      obtain ⟨u, hu⟩ := h5
      have hu5 : (odctEval corollary30CounterAlpha u : ℕ) = 5 := congrArg Subtype.val hu
      have := u.2.2; simp only [coe_odctEval_corollary30CounterAlpha] at hu5
      split_ifs at hu5 <;> omega
    omega
  let A : ℕ → Finset (Chain 5) := odctPreimageNat corollary30CounterAlpha
  have hα : HasODCTBlockForm corollary30CounterAlpha (odctRank corollary30CounterAlpha) A :=
    odct_hasODCTBlockForm (by decide : 1 ≤ 5) corollary30CounterAlpha
  rw [hrank] at hα
  refine ⟨A, hα, ?_, ?_, ⟨2, ⟨by decide, by decide⟩, ?_⟩, ?_⟩
  · have hA1 : A 1 = {mkChain 1 (by decide) (by decide)} := by
      ext u; simp only [A, mem_odctPreimageNat_iff, Finset.mem_singleton, Subtype.ext_iff,
        coe_odctEval_corollary30CounterAlpha, coe_mkChain]
      have := u.2.1; split_ifs <;> omega
    have hmax : (A 1).max' (hα.nonempty ⟨by decide, by decide⟩) =
        mkChain 1 (by decide) (by decide) := by simp [hA1]
    rw [hmax]; rfl
  · have hA4 : A 4 = {mkChain 5 (by decide) (by decide)} := by
      ext u; simp only [A, mem_odctPreimageNat_iff, Finset.mem_singleton, Subtype.ext_iff,
        coe_odctEval_corollary30CounterAlpha, coe_mkChain]
      have := u.2.2; split_ifs <;> omega
    have hmin : (A 4).min' (hα.nonempty ⟨by decide, by decide⟩) =
        mkChain 5 (by decide) (by decide) := by simp [hA4]
    rw [hmin]; rfl
  · ext u
    simp only [A, mem_odctPreimageNat_iff, corollary30CounterBeta, odctEval_odctCap,
      coe_odctEval_corollary30CounterAlpha]
    change min (u : ℕ) 4 = 2 ↔ (if (u : ℕ) ≤ 3 then (u : ℕ) else (u : ℕ) - 1) = 2
    split_ifs <;> omega
  · rw [odct_mitschLE_iff_of_hasODCTBlockForm_three_le hα (by decide)]
    rintro ⟨_, hall⟩
    have h3 := hall 3 ⟨by decide, by decide⟩
    let u4 : Chain 5 := mkChain 4 (by decide) (by decide)
    have hu4_in : u4 ∈ A 3 := by simp [A, u4]
    have hu4_not : u4 ∉ odctPreimageNat corollary30CounterBeta 3 := by
      simp [u4, corollary30CounterBeta]
    exact hu4_not (h3.symm ▸ hu4_in)

/-- Boundary counterexample on `ODCT 2` at ranks `p = 1` and `p = 2`: `MitschLE (odctBot _) 1`
holds even though `(odctEval 1 (max A₁) : ℕ) = 2 ≠ 1`, and for `p ∈ {1, 2}` the interval
`Set.Icc 2 (p - 1)` is empty so `∃ i ∈ Set.Icc 2 (p - 1), ...` fails even for `MitschLE 1 1`. -/
theorem corollary30_rank_one_boundary_counterexample_fin2 :
    (∃ A₁ : ℕ → Finset (Chain 2),
      ∃ hα₁ : HasODCTBlockForm (odctBot (by decide : 1 ≤ 2)) 1 A₁,
        MitschLE (odctBot (by decide : 1 ≤ 2)) (1 : ODCT 2) ∧
        (odctEval (1 : ODCT 2) ((A₁ 1).max' (hα₁.nonempty ⟨le_rfl, le_rfl⟩)) : ℕ) = 2 ∧
        ¬ ∃ i ∈ Set.Icc 2 (1 - 1), odctPreimageNat (1 : ODCT 2) i = A₁ i) ∧
    (∃ A₂ : ℕ → Finset (Chain 2),
      HasODCTBlockForm (1 : ODCT 2) 2 A₂ ∧
        MitschLE (1 : ODCT 2) (1 : ODCT 2) ∧
        ¬ ∃ i ∈ Set.Icc 2 (2 - 1), odctPreimageNat (1 : ODCT 2) i = A₂ i) := by
  refine ⟨?_, ?_⟩
  · let α₁ : ODCT 2 := odctBot (by decide : 1 ≤ 2)
    let A₁ : ℕ → Finset (Chain 2) := odctPreimageNat α₁
    have hα₁ : HasODCTBlockForm α₁ (odctRank α₁) A₁ :=
      odct_hasODCTBlockForm (by decide : 1 ≤ 2) α₁
    rw [odctRank_odctBot (by decide : 1 ≤ 2)] at hα₁
    refine ⟨A₁, hα₁, odctBot_mitschLE (by decide) 1, ?_, ?_⟩
    · have hmax : (A₁ 1).max' (hα₁.nonempty ⟨le_rfl, le_rfl⟩) =
          mkChain 2 (by decide) (by decide) := by
        apply le_antisymm (le_chainTop (by decide : 1 ≤ 2) _)
        exact Finset.le_max' (A₁ 1) (mkChain 2 (by decide) (by decide))
          (mem_odctPreimageNat_iff.mpr rfl)
      rw [hmax]; rfl
    · rintro ⟨i, hi, _⟩; have := hi.1; have := hi.2; omega
  · let A₂ : ℕ → Finset (Chain 2) := odctPreimageNat (1 : ODCT 2)
    have hα₂ : HasODCTBlockForm (1 : ODCT 2) (odctRank (1 : ODCT 2)) A₂ :=
      odct_hasODCTBlockForm (by decide : 1 ≤ 2) (1 : ODCT 2)
    rw [odctRank_one 2] at hα₂
    refine ⟨A₂, hα₂, MitschLE.refl _, ?_⟩
    rintro ⟨i, hi, _⟩; have := hi.1; have := hi.2; omega

end Papers.arxiv_2204_07427
end
