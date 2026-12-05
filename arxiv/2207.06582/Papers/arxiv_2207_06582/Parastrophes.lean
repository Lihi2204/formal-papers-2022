module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Oyem, Temitope Gbolahan Jaiyeola,
   "Parastrophes and Cosets of Soft Quasigroups", arXiv:2207.06582,
   https://arxiv.org/abs/2207.06582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06582.Defs

/-!
# Soft Groups, Parastrophes of Soft Quasigroups, and Distributive Soft Quasigroups

Formalization of the parastrophe and distributivity results in Section 3 of Oyem and Jaiyéọlá
(`arXiv:2207.06582`):
- Equivalence between soft groups, soft loops, and soft groupoids over the right- and
  left-division parastrophes of a group (`thm3_1_softGroup_tfae`).
- Parastrophe invariance of the soft quasigroup property across all six parastrophes
  (`lem3_1_parastrophe_isSoftQuasigroup_tfae`).
- Characterization of soft quasigroups and soft loops via soft groupoids over `(Q, *)`, `(Q, \)`,
  and `(Q, /)` (`thm3_2_softQuasigroup_iff_softGroupoids`, `thm3_2_softLoop_iff_softGroupoids`).
- Preservation of distributivity, idempotence, and flexibility across all five parastrophes of a
  distributive soft quasigroup (`thm3_3_distributive_parastrophes`).
- Non-nuclearity of distributive soft quasigroups over nontrivial quasigroups
  (`lem3_2_distributive_not_nuclear`).

## Main declarations

- `Papers.arxiv_2207_06582.thm3_1_softGroup_tfae`:
  for a non-null soft set `(F, A)` over a group `G`, `(F, A)_{(G, ·)}` is a soft group iff it is
  a soft loop iff `(F, A)_{(G, /)}` is a soft groupoid iff `(F, A)_{(G, \)}` is a soft groupoid.
- `Papers.arxiv_2207_06582.lem3_1_parastrophe_isSoftQuasigroup_tfae`:
  six-way equivalence of `IsSoftQuasigroup` across `(Q, ·)` and its five parastrophes.
- `Papers.arxiv_2207_06582.thm3_2_softQuasigroup_iff_softGroupoids`,
  `Papers.arxiv_2207_06582.thm3_2_softLoop_iff_softGroupoids`:
  characterizations of soft quasigroups and soft loops via subgroupoid closure under `*`, `\`, `/`.
- `Papers.arxiv_2207_06582.thm3_3_distributive_parastrophes`:
  distributivity, idempotence, and flexibility of a distributive soft quasigroup and all five of
  its parastrophes.
- `Papers.arxiv_2207_06582.lem3_2_distributive_not_nuclear`:
  a distributive soft quasigroup over a nontrivial quasigroup cannot realize the left or right
  nucleus at any parameter.

## Source correspondence

`main.tex` (`arXiv:2207.06582`, submitted 2022-07-13):
- Section 3.1, Theorem `\label{Thm33}` (lines 459–476): `thm3_1_softGroup_tfae`.
- Section 3.2, Lemma `\label{Lem1}` (lines 506–530): `lem3_1_parastrophe_isSoftQuasigroup_tfae`.
- Section 3.2, Theorem (lines 538–550): `thm3_2_softQuasigroup_iff_softGroupoids`,
  `thm3_2_softLoop_iff_softGroupoids`.
- Section 3.2, Theorem (lines 721–736): `thm3_3_distributive_parastrophes`.
- Section 3.2, Lemma (lines 738–743): `lem3_2_distributive_not_nuclear`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_06582

/-! ### Soft Groups and Parastrophe Subgroupoids (Theorem 3.1) -/

section SoftGroups

/-- **Theorem 3.1**: Let `(F, A)` be a non-null soft set over a group `(G, ·)`.
Then the following are equivalent:
1. `(F, A)_{(G, ·)}` is a soft group.
2. `(F, A)_{(G, ·)}` is a soft loop.
3. `(F, A)_{(G, /)}` is a soft groupoid.
4. `(F, A)_{(G, \)}` is a soft groupoid. -/
theorem thm3_1_softGroup_tfae {G : Type*} [Group G] {E : Type*} {F : ParamSoftSet G E}
    (hF : F.IsNonNull) :
    List.TFAE [
      IsSoftGroup G F,
      IsSoftLoop G F,
      IsSoftGroupoid (Quasigroup.ParastropheRdiv G) (parastropheRdiv F),
      IsSoftGroupoid (Quasigroup.ParastropheLdiv G) (parastropheLdiv F)
    ] := by
  tfae_have 1 → 2 := fun h ↦ isSoftLoop_iff.mpr fun a ha ↦
    (Quasigroup.group_isSubloop_tfae (hF a ha)).out 2 1 |>.mp (isSoftGroup_iff.mp h a ha)
  tfae_have 2 → 3 := fun h ↦ isSoftGroupoid_iff.mpr fun a ha ↦
    (Quasigroup.group_isSubloop_tfae (hF a ha)).out 1 3 |>.mp (isSoftLoop_iff.mp h a ha)
  tfae_have 3 → 4 := fun h ↦ isSoftGroupoid_iff.mpr fun a ha ↦
    (Quasigroup.group_isSubloop_tfae (hF a ha)).out 3 4 |>.mp (isSoftGroupoid_iff.mp h a ha)
  tfae_have 4 → 1 := fun h ↦ isSoftGroup_iff.mpr fun a ha ↦
    (Quasigroup.group_isSubloop_tfae (hF a ha)).out 4 2 |>.mp (isSoftGroupoid_iff.mp h a ha)
  tfae_finish

/-- A non-null soft set `(F, A)` over a group `G` is a soft group iff it is a soft loop. -/
theorem isSoftGroup_iff_isSoftLoop {G : Type*} [Group G] {E : Type*} {F : ParamSoftSet G E}
    (hF : F.IsNonNull) : IsSoftGroup G F ↔ IsSoftLoop G F :=
  (thm3_1_softGroup_tfae hF).out 1 2

/-- A non-null soft set `(F, A)` over a group `G` is a soft group iff `(F, A)_{(G, /)}` is a soft
groupoid. -/
theorem isSoftGroup_iff_isSoftGroupoid_parastropheRdiv {G : Type*} [Group G] {E : Type*}
    {F : ParamSoftSet G E} (hF : F.IsNonNull) :
    IsSoftGroup G F ↔ IsSoftGroupoid (Quasigroup.ParastropheRdiv G) (parastropheRdiv F) :=
  (thm3_1_softGroup_tfae hF).out 1 3

/-- A non-null soft set `(F, A)` over a group `G` is a soft group iff `(F, A)_{(G, \)}` is a soft
groupoid. -/
theorem isSoftGroup_iff_isSoftGroupoid_parastropheLdiv {G : Type*} [Group G] {E : Type*}
    {F : ParamSoftSet G E} (hF : F.IsNonNull) :
    IsSoftGroup G F ↔ IsSoftGroupoid (Quasigroup.ParastropheLdiv G) (parastropheLdiv F) :=
  (thm3_1_softGroup_tfae hF).out 1 4

end SoftGroups

/-! ### Parastrophe Invariance of Soft Quasigroups and Soft Loops (Lemma 3.1, Theorem 3.2) -/

section SoftQuasigroupParastrophes

/-- **Lemma 3.1**: For any parameterized soft set `(F, A)` over a quasigroup `Q`,
the following six statements are equivalent:
1. `(F, A)_{(Q, ·)}` is a soft quasigroup.
2. `(F, A)_{(Q, ⊛)}` is a soft quasigroup.
3. `(F, A)_{(Q, \)}` is a soft quasigroup.
4. `(F, A)_{(Q, /)}` is a soft quasigroup.
5. `(F, A)_{(Q, \\)}` is a soft quasigroup.
6. `(F, A)_{(Q, //)}` is a soft quasigroup. -/
theorem lem3_1_parastrophe_isSoftQuasigroup_tfae {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    List.TFAE [
      IsSoftQuasigroup Q F,
      IsSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F),
      IsSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F),
      IsSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F),
      IsSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F),
      IsSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)
    ] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOp_iff.mpr (isSoftQuasigroup_iff.mp h a ha),
     fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOp_iff.mp (isSoftQuasigroup_iff.mp h a ha)⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheLdiv_iff.mpr (isSoftQuasigroup_iff.mp h a ha),
     fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheLdiv_iff.mp (isSoftQuasigroup_iff.mp h a ha)⟩
  tfae_have 1 ↔ 4 :=
    ⟨fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheRdiv_iff.mpr (isSoftQuasigroup_iff.mp h a ha),
     fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheRdiv_iff.mp (isSoftQuasigroup_iff.mp h a ha)⟩
  tfae_have 1 ↔ 5 :=
    ⟨fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOpLdiv_iff.mpr (isSoftQuasigroup_iff.mp h a ha),
     fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOpLdiv_iff.mp (isSoftQuasigroup_iff.mp h a ha)⟩
  tfae_have 1 ↔ 6 :=
    ⟨fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOpRdiv_iff.mpr (isSoftQuasigroup_iff.mp h a ha),
     fun h ↦ isSoftQuasigroup_iff.mpr fun a ha ↦
       Quasigroup.isSubquasigroup_parastropheOpRdiv_iff.mp (isSoftQuasigroup_iff.mp h a ha)⟩
  tfae_finish

/-- `(F, A)_{(Q, \)}` is a soft quasigroup iff `(F, A)_{(Q, ·)}` is a soft quasigroup. -/
theorem isSoftQuasigroup_parastropheLdiv_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ↔ IsSoftQuasigroup Q F :=
  (@lem3_1_parastrophe_isSoftQuasigroup_tfae Q _ E F).out 3 1

/-- `(F, A)_{(Q, /)}` is a soft quasigroup iff `(F, A)_{(Q, ·)}` is a soft quasigroup. -/
theorem isSoftQuasigroup_parastropheRdiv_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ↔ IsSoftQuasigroup Q F :=
  (@lem3_1_parastrophe_isSoftQuasigroup_tfae Q _ E F).out 4 1

/-- `(F, A)_{(Q, ⊛)}` is a soft quasigroup iff `(F, A)_{(Q, ·)}` is a soft quasigroup. -/
theorem isSoftQuasigroup_parastropheOp_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ↔ IsSoftQuasigroup Q F :=
  (@lem3_1_parastrophe_isSoftQuasigroup_tfae Q _ E F).out 2 1

/-- `(F, A)_{(Q, //)}` is a soft quasigroup iff `(F, A)_{(Q, ·)}` is a soft quasigroup. -/
theorem isSoftQuasigroup_parastropheOpRdiv_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F) ↔
      IsSoftQuasigroup Q F :=
  (@lem3_1_parastrophe_isSoftQuasigroup_tfae Q _ E F).out 6 1

/-- `(F, A)_{(Q, \\)}` is a soft quasigroup iff `(F, A)_{(Q, ·)}` is a soft quasigroup. -/
theorem isSoftQuasigroup_parastropheOpLdiv_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ↔
      IsSoftQuasigroup Q F :=
  (@lem3_1_parastrophe_isSoftQuasigroup_tfae Q _ E F).out 5 1

/-- **Theorem 3.2 (Quasigroup case)**: `(F, A)_{(Q, ·)}` is a soft quasigroup if and only if
`(F, A)_{(Q, ·)}`, `(F, A)_{(Q, \)}`, and `(F, A)_{(Q, /)}` are soft groupoids. -/
theorem thm3_2_softQuasigroup_iff_softGroupoids {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsSoftQuasigroup Q F ↔
      IsSoftGroupoid Q F ∧
      IsSoftGroupoid (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
      IsSoftGroupoid (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) := by
  constructor
  · intro hF
    have hF' := isSoftQuasigroup_iff.mp hF
    refine ⟨isSoftGroupoid_iff.mpr fun a ha ↦
        (Quasigroup.isSubquasigroup_iff_subgroupoids.mp (hF' a ha)).1,
      isSoftGroupoid_iff.mpr fun a ha ↦
        (Quasigroup.isSubquasigroup_iff_subgroupoids.mp (hF' a ha)).2.2,
      isSoftGroupoid_iff.mpr fun a ha ↦
        (Quasigroup.isSubquasigroup_iff_subgroupoids.mp (hF' a ha)).2.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact isSoftQuasigroup_iff.mpr fun a ha ↦
      Quasigroup.isSubquasigroup_iff_subgroupoids.mpr
        ⟨isSoftGroupoid_iff.mp h1 a ha, isSoftGroupoid_iff.mp h3 a ha,
         isSoftGroupoid_iff.mp h2 a ha⟩

/-- In a loop `L`, every subquasigroup `H` contains `1` and is therefore a subloop. -/
theorem isSubloop_of_isSubquasigroup {L : Type*} [Loop L] {H : Set L}
    (hH : Quasigroup.IsSubquasigroup L H) : Loop.IsSubloop H := by
  obtain ⟨x, hx⟩ := hH.1
  have h1 : (1 : L) ∈ H := by
    rw [← Loop.ldiv_self x]
    exact hH.2.2.1 hx hx
  exact Quasigroup.loop_isSubloop_iff.mpr ⟨hH, h1⟩

/-- Over a loop `L`, `(F, A)_L` is a soft loop if and only if it is a soft quasigroup. -/
theorem isSoftLoop_iff_isSoftQuasigroup {L : Type*} [Loop L] {E : Type*} {F : ParamSoftSet L E} :
    IsSoftLoop L F ↔ IsSoftQuasigroup L F :=
  ⟨IsSoftLoop.toSoftQuasigroup, fun hF ↦ isSoftLoop_iff.mpr fun a ha ↦
    isSubloop_of_isSubquasigroup (isSoftQuasigroup_iff.mp hF a ha)⟩

/-- **Theorem 3.2 (Loop case)**: For a loop `(L, ·)`, `(F, A)_{(L, ·)}` is a soft loop if and only
if `(F, A)_{(L, ·)}`, `(F, A)_{(L, \)}`, and `(F, A)_{(L, /)}` are soft groupoids. -/
theorem thm3_2_softLoop_iff_softGroupoids {L : Type*} [Loop L] {E : Type*}
    {F : ParamSoftSet L E} :
    IsSoftLoop L F ↔
      IsSoftGroupoid L F ∧
      IsSoftGroupoid (Quasigroup.ParastropheLdiv L) (parastropheLdiv F) ∧
      IsSoftGroupoid (Quasigroup.ParastropheRdiv L) (parastropheRdiv F) :=
  isSoftLoop_iff_isSoftQuasigroup.trans thm3_2_softQuasigroup_iff_softGroupoids

end SoftQuasigroupParastrophes

/-! ### Distributive Soft Quasigroups, Parastrophes, and Nuclei (Theorem 3.3, Lemma 3.2) -/

section DistributiveSoftQuasigroups

/-- Every distributive soft quasigroup is an idempotent soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.isIdempotentSoftQuasigroup {Q : Type*} [Quasigroup Q]
    {E : Type*} {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsIdempotentSoftQuasigroup Q F :=
  isIdempotentSoftQuasigroup_iff.mpr
    ⟨(isDistributiveSoftQuasigroup_iff.mp hF).2,
      (isDistributiveSoftQuasigroup_iff.mp hF).1.mul_self⟩

/-- Every distributive soft quasigroup is a flexible soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.isFlexibleSoftQuasigroup {Q : Type*} [Quasigroup Q]
    {E : Type*} {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsFlexibleSoftQuasigroup Q F :=
  isFlexibleSoftQuasigroup_iff.mpr
    ⟨(isDistributiveSoftQuasigroup_iff.mp hF).2,
      (isDistributiveSoftQuasigroup_iff.mp hF).1.flexible⟩

/-- The opposite parastrophe `(F, A)_{(Q, ⊛)}` of a distributive soft quasigroup is a distributive
soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.parastropheOp {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) :=
  isDistributiveSoftQuasigroup_iff.mpr
    ⟨Quasigroup.isDistributive_parastropheOp (isDistributiveSoftQuasigroup_iff.mp hF).1,
     isSoftQuasigroup_parastropheOp_iff.mpr (isDistributiveSoftQuasigroup_iff.mp hF).2⟩

/-- The left-division parastrophe `(F, A)_{(Q, \)}` of a distributive soft quasigroup is a
distributive soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.parastropheLdiv {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsDistributiveSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) :=
  isDistributiveSoftQuasigroup_iff.mpr
    ⟨Quasigroup.isDistributive_parastropheLdiv (isDistributiveSoftQuasigroup_iff.mp hF).1,
     isSoftQuasigroup_parastropheLdiv_iff.mpr (isDistributiveSoftQuasigroup_iff.mp hF).2⟩

/-- The right-division parastrophe `(F, A)_{(Q, /)}` of a distributive soft quasigroup is a
distributive soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.parastropheRdiv {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsDistributiveSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) :=
  isDistributiveSoftQuasigroup_iff.mpr
    ⟨Quasigroup.isDistributive_parastropheRdiv (isDistributiveSoftQuasigroup_iff.mp hF).1,
     isSoftQuasigroup_parastropheRdiv_iff.mpr (isDistributiveSoftQuasigroup_iff.mp hF).2⟩

/-- The opposite left-division parastrophe `(F, A)_{(Q, \\)}` of a distributive soft quasigroup is
a distributive soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.parastropheOpLdiv {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) :=
  isDistributiveSoftQuasigroup_iff.mpr
    ⟨Quasigroup.isDistributive_parastropheOpLdiv (isDistributiveSoftQuasigroup_iff.mp hF).1,
     isSoftQuasigroup_parastropheOpLdiv_iff.mpr (isDistributiveSoftQuasigroup_iff.mp hF).2⟩

/-- The opposite right-division parastrophe `(F, A)_{(Q, //)}` of a distributive soft quasigroup is
a distributive soft quasigroup. -/
theorem IsDistributiveSoftQuasigroup.parastropheOpRdiv {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F) :=
  isDistributiveSoftQuasigroup_iff.mpr
    ⟨Quasigroup.isDistributive_parastropheOpRdiv (isDistributiveSoftQuasigroup_iff.mp hF).1,
     isSoftQuasigroup_parastropheOpRdiv_iff.mpr (isDistributiveSoftQuasigroup_iff.mp hF).2⟩

/-- **Theorem 3.3**: If `(F, A)_{(Q, ·)}` is a distributive soft quasigroup, then:
1. All five parastrophes `(F, A)_{(Q, ⊛)}`, `(F, A)_{(Q, \)}`, `(F, A)_{(Q, /)}`,
   `(F, A)_{(Q, \\)}`, and `(F, A)_{(Q, //)}` are distributive soft quasigroups.
2. `(F, A)_{(Q, ·)}` and all five parastrophes are idempotent soft quasigroups.
3. `(F, A)_{(Q, ·)}` and all five parastrophes are flexible soft quasigroups. -/
theorem thm3_3_distributive_parastrophes {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    (IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ∧
     IsDistributiveSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
     IsDistributiveSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ∧
     IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ∧
     IsDistributiveSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)) ∧
    (IsIdempotentSoftQuasigroup Q F ∧
     IsIdempotentSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ∧
     IsIdempotentSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
     IsIdempotentSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ∧
     IsIdempotentSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ∧
     IsIdempotentSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)) ∧
    (IsFlexibleSoftQuasigroup Q F ∧
     IsFlexibleSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ∧
     IsFlexibleSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
     IsFlexibleSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ∧
     IsFlexibleSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ∧
     IsFlexibleSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)) := by
  refine ⟨⟨hF.parastropheOp, hF.parastropheLdiv, hF.parastropheRdiv,
      hF.parastropheOpLdiv, hF.parastropheOpRdiv⟩,
    ⟨hF.isIdempotentSoftQuasigroup,
      hF.parastropheOp.isIdempotentSoftQuasigroup,
      hF.parastropheLdiv.isIdempotentSoftQuasigroup,
      hF.parastropheRdiv.isIdempotentSoftQuasigroup,
      hF.parastropheOpLdiv.isIdempotentSoftQuasigroup,
      hF.parastropheOpRdiv.isIdempotentSoftQuasigroup⟩,
    ⟨hF.isFlexibleSoftQuasigroup,
      hF.parastropheOp.isFlexibleSoftQuasigroup,
      hF.parastropheLdiv.isFlexibleSoftQuasigroup,
      hF.parastropheRdiv.isFlexibleSoftQuasigroup,
      hF.parastropheOpLdiv.isFlexibleSoftQuasigroup,
      hF.parastropheOpRdiv.isFlexibleSoftQuasigroup⟩⟩

/-- Every active component `F(a)` of an idempotent soft quasigroup satisfies `x * x = x` for
all `x ∈ F(a)`. -/
theorem IsIdempotentSoftQuasigroup.forall_mem {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsIdempotentSoftQuasigroup Q F) :
    ∀ a ∈ F.params, ∀ x ∈ F a, x * x = x :=
  fun _ _ x _ ↦ (isIdempotentSoftQuasigroup_iff.mp hF).2 x

/-- Every active component `F(a)` of a flexible soft quasigroup satisfies
`x * (y * x) = (x * y) * x` for all `x, y ∈ F(a)`. -/
theorem IsFlexibleSoftQuasigroup.forall_mem {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsFlexibleSoftQuasigroup Q F) :
    ∀ a ∈ F.params, ∀ x ∈ F a, ∀ y ∈ F a, x * (y * x) = (x * y) * x :=
  fun _ _ x _ y _ ↦ (isFlexibleSoftQuasigroup_iff.mp hF).2 x y

/-- **Lemma 3.2**: If `(F, A)_Q` is a distributive soft quasigroup over a nontrivial quasigroup
`Q` (`|Q| > 1`), then `(F, A)` is neither left nuclear nor right nuclear (`F(a) ≠ N_λ(Q)` and
`F(a) ≠ N_ρ(Q)` for all `a ∈ A`). -/
theorem lem3_2_distributive_not_nuclear {Q : Type*} [Quasigroup Q] [Nontrivial Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    (¬ ∃ a ∈ F.params, F a = Quasigroup.leftNucleus Q) ∧
    (¬ ∃ a ∈ F.params, F a = Quasigroup.rightNucleus Q) := by
  obtain ⟨hDist, hSQ⟩ := isDistributiveSoftQuasigroup_iff.mp hF
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hEq⟩
    obtain ⟨x, hx⟩ := (isSoftQuasigroup_iff.mp hSQ a ha).1
    rw [hEq, hDist.leftNucleus_eq_empty] at hx
    exact hx
  · rintro ⟨a, ha, hEq⟩
    obtain ⟨x, hx⟩ := (isSoftQuasigroup_iff.mp hSQ a ha).1
    rw [hEq, hDist.rightNucleus_eq_empty] at hx
    exact hx

/-- **Lemma 3.2 (predicate form)**: A distributive soft quasigroup over a nontrivial quasigroup
`Q` is neither a left nuclear soft quasigroup nor a right nuclear soft quasigroup. -/
theorem lem3_2_distributive_not_nuclear_pred {Q : Type*} [Quasigroup Q] [Nontrivial Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    ¬ IsLeftNuclearSoftQuasigroup Q F ∧ ¬ IsRightNuclearSoftQuasigroup Q F :=
  ⟨fun h ↦ (lem3_2_distributive_not_nuclear hF).1 (isLeftNuclearSoftQuasigroup_iff.mp h).2,
   fun h ↦ (lem3_2_distributive_not_nuclear hF).2 (isRightNuclearSoftQuasigroup_iff.mp h).2⟩

end DistributiveSoftQuasigroups

end Papers.arxiv_2207_06582
