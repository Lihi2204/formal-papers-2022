module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Papers.arxiv_2201_07504.ElemAbelianTwoParity

/-!
# Sharp Equality Boundary Case for Elementary Abelian `2`-Subgroups (`℧₁(B) = A`)

This module proves `elemAbelian_two_card_modEq_one_of_equality_bound`: when a maximal normal
elementary abelian subgroup `A ◁ G` of a finite `2`-group `G` (of order `2 ^ n` and exponent
`2 ^ e`, `2 ≤ e`) has order `2 ^ r` attaining equality `2 * n = r * (3 * r - 1) + 2 * e * r`
in Laffey's bound, the number of elementary abelian subgroups of order `2 ^ r` in `G` is odd
(`≡ 1 [MOD 2]`).

It also provides shared centralizer-index bounds (`natCard_monoidHom_elemAbelian_two_le`,
`two_mul_natCard_quotient_centralizer_le`, and `natCard_quotient_centralizer_le_of_comm_le`) reused
by `ElemAbelianTwoOrderEightAux`, `ElemAbelianTwoOrderEight`, `ElemAbelianTwoOrderSixteenAux`, and
`ElemAbelianTwoOrderSixteen`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Private Helpers -/

private lemma natCard_map_subtype {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    Nat.card ↥(K.map H.subtype) = Nat.card ↥K :=
  (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm

private lemma map_subgroupOf_eq_self {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    (A.subgroupOf B).map B.subtype = A := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAB hx, hx⟩⟩

private lemma natCard_subgroupOf_eq {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card ↥(A.subgroupOf B) = Nat.card ↥A := by
  rw [← natCard_map_subtype (A.subgroupOf B), map_subgroupOf_eq_self hAB]

private lemma exponent_subgroup_dvd {G : Type u} [Group G] (H : Subgroup G) :
    Monoid.exponent ↥H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦
    Subtype.ext (Monoid.pow_exponent_eq_one x.1)

private lemma natCard_lt_of_lt {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A < B) : Nat.card ↥A < Nat.card ↥B := by
  classical
  let _ : Fintype ↥A := Fintype.ofFinite ↥A
  let _ : Fintype ↥B := Fintype.ofFinite ↥B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
  refine Fintype.card_lt_of_injective_of_notMem
    (Subgroup.inclusion hAB.le) (Subgroup.inclusion_injective hAB.le) (b := ⟨b, hbB⟩) ?_
  rintro ⟨⟨a, ha⟩, heq⟩
  have hab : a = b := congrArg Subtype.val heq
  exact hbA (hab ▸ ha)

/-- Bound `|Hom(Q, A)| ≤ |A| ^ t` when `Q` is elementary abelian of order `2 ^ t` and `A` is
finite abelian. -/
theorem natCard_monoidHom_elemAbelian_two_le {Q A : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) [IsMulCommutative Q] (hQ2 : ∀ q : Q, q ^ 2 = 1)
    {t : ℕ} (hQcard : Nat.card Q = 2 ^ t) [CommGroup A] [Finite A] :
    Nat.card (Q →* A) ≤ Nat.card A ^ t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfratt : frattini Q = ⊥ := (hQ.frattini_eq_bot_iff).mpr ⟨inferInstance, hQ2⟩
  have hrank : Group.rank Q = t := by
    have h1 := hQ.natCard_quotient_frattini_eq_pow_rank
    have hq : Nat.card (Q ⧸ frattini Q) = Nat.card Q := by
      rw [hfratt]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
    rw [hq, hQcard] at h1
    exact (Nat.pow_right_injective (by decide) h1).symm
  rcases hQ.nonempty_quotient_frattini_mulEquiv with ⟨e₁⟩
  have eQ : Q ≃* Multiplicative (Fin t → ZMod 2) := by
    have e₀ : Q ⧸ frattini Q ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hfratt).trans QuotientGroup.quotientBot
    exact e₀.symm.trans (hrank ▸ e₁)
  let eval : (Q →* A) → (Fin t → A) :=
    fun f i ↦ f (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))))
  have heval_inj : Function.Injective eval := by
    intro f g hfg
    ext x
    have hcomp : ∀ v : Fin t → ZMod 2,
        (f.comp eQ.symm.toMonoidHom) (Multiplicative.ofAdd v) =
          (g.comp eQ.symm.toMonoidHom) (Multiplicative.ofAdd v) := by
      intro v
      have hv : v = ∑ i : Fin t, (v i).val • Pi.single i (1 : ZMod 2) := by
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have hof : Multiplicative.ofAdd v =
          ∏ i : Fin t, Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) ^ (v i).val := by
        conv_lhs => rw [hv]
        rw [ofAdd_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ofAdd_nsmul]
      rw [hof, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow]
      exact congrArg (· ^ (v i).val) (congrFun hfg i)
    simpa using hcomp (Multiplicative.toAdd (eQ x))
  calc Nat.card (Q →* A) ≤ Nat.card (Fin t → A) := Nat.card_le_card_of_injective eval heval_inj
    _ = Nat.card A ^ t := by rw [Nat.card_fun, Nat.card_fin]

/-! ### Reusable Structural Lemmas -/

/-- The centralizer of a normal subgroup is normal. -/
theorem normal_centralizer_of_normal {G : Type u} [Group G] (A : Subgroup G) [A.Normal] :
    (Subgroup.centralizer (A : Set G)).Normal := by
  have hker : (MulAut.conjNormal (H := A)).ker = Subgroup.centralizer (A : Set G) := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg a ha
      have h1 : (MulAut.conjNormal g ⟨a, ha⟩ : ↥A).1 = a := by
        simpa using congrArg (fun f : MulAut ↥A ↦ (f ⟨a, ha⟩).1) hg
      simp only [MulAut.conjNormal_apply] at h1
      calc a * g = (g * a * g⁻¹) * g := by rw [h1]
        _ = g * a := by group
    · intro hg
      ext ⟨a, ha⟩
      simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hg a ha]
        _ = a := by group
  exact hker ▸ (MulAut.conjNormal (H := A)).normal_ker

/-- If a finite `2`-group `G` has a normal elementary abelian `2`-subgroup `A ◁ G` of order at
least `2 ^ k`, then the number of normal elementary abelian subgroups of order `2 ^ k` contained in
`C_G(A)` is odd (`≡ 1 [MOD 2]`). -/
theorem normal_elemAbelian_le_centralizer_count_modEq_one
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {k : ℕ} {A : Subgroup G} (hAnorm : A.Normal) (hAea : A.IsElemAbelian 2)
    (hAcard : 2 ^ k ≤ Nat.card ↥A) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧
      K.Normal ∧ K ≤ Subgroup.centralizer (A : Set G)} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal A
  let SC : Set (Subgroup G) :=
    {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ K ≤ C}
  have hSC_inv : ∀ (g : G) (K : Subgroup G), K ∈ SC →
      K.map (MulAut.conj g).toMonoidHom ∈ SC := fun g K ⟨hKea, hKcard, hKC⟩ ↦
    ⟨hKea.map _, by
      rw [(Nat.card_congr
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm]
      exact hKcard,
      by
        rintro _ ⟨x, hxK, rfl⟩
        exact hCnorm.conj_mem x (hKC hxK) g⟩
  have hmodSC := hG.card_eq_card_normal_modEq SC hSC_inv
  have heq_set :
      {K : Subgroup G | K ∈ SC ∧ K.Normal} =
        {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ K.Normal ∧ K ≤ C} := by
    ext K
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h4⟩, h3⟩⟩
  have hSC_odd : Nat.card SC ≡ 1 [MOD 2] := by
    let eSC : SC ≃ {K : Subgroup ↥C | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} :=
      { toFun := fun ⟨K, hKea, hKcard, hKC⟩ ↦
          ⟨K.subgroupOf C, hKea.comap_of_injective C.subtype_injective,
            by rw [natCard_subgroupOf_eq hKC, hKcard]⟩
        invFun := fun ⟨K, hKea, hKcard⟩ ↦
          ⟨K.map C.subtype, hKea.map C.subtype, by rw [natCard_map_subtype, hKcard],
            by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
        left_inv := fun ⟨K, _, _, hKC⟩ ↦ Subtype.ext (map_subgroupOf_eq_self hKC)
        right_inv := fun ⟨K, _, _⟩ ↦ Subtype.ext (by
          ext x
          simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
          exact ⟨fun ⟨x', hx', heq'⟩ ↦ Subtype.ext heq' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩) }
    rw [Nat.card_congr eSC]
    have hAC : A ≤ C := fun a ha b hb ↦
      (congrArg Subtype.val (hAea.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)).symm
    have hAC_cent : A.subgroupOf C ≤ Subgroup.center ↥C := by
      rintro ⟨a, haC⟩ haA
      rw [Subgroup.mem_center_iff]
      rintro ⟨b, hbC⟩
      exact Subtype.ext (hbC a haA).symm
    have hAC_ea : (A.subgroupOf C).IsElemAbelian 2 :=
      hAea.comap_of_injective C.subtype_injective
    have hAC_card : 2 ^ k ≤ Nat.card ↥(A.subgroupOf C) := by
      rw [natCard_subgroupOf_eq hAC]
      exact hAcard
    exact elemAbelian_two_card_modEq_one_of_central_le (hG.to_subgroup C) hAC_cent hAC_ea hAC_card
  rw [← heq_set]
  exact hmodSC.symm.trans hSC_odd

/-- Hall-type bound on the index `|G : C_G(A)| = 2 ^ m` for a normal elementary abelian
`2`-subgroup `A` of order `2 ^ r`: `2 * m ≤ r * (r - 1)`. -/
theorem two_mul_natCard_quotient_centralizer_le
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {A : Subgroup G} [A.Normal] (hAelem : A.IsElemAbelian 2) {r m : ℕ}
    (hAcard : Nat.card ↥A = 2 ^ r)
    (hCcard : Nat.card (G ⧸ Subgroup.centralizer (A : Set G)) = 2 ^ m) :
    2 * m ≤ r * (r - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal A
  have hker : (MulAut.conjNormal (H := A)).ker = C := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, C]
    constructor
    · intro hg a ha
      have h1 : (MulAut.conjNormal g ⟨a, ha⟩ : ↥A).1 = a := by
        simpa using congrArg (fun f : MulAut ↥A ↦ (f ⟨a, ha⟩).1) hg
      simp only [MulAut.conjNormal_apply] at h1
      calc a * g = (g * a * g⁻¹) * g := by rw [h1]
        _ = g * a := by group
    · intro hg
      ext ⟨a, ha⟩
      simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hg a ha]
        _ = a := by group
  have hdvd : Nat.card (G ⧸ C) ∣ Nat.card (MulAut ↥A) := by
    let φ : G ⧸ C →* MulAut ↥A :=
      QuotientGroup.lift C (MulAut.conjNormal (H := A)) (fun g hg ↦ hker.symm ▸ hg)
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hker]
      exact hq
    have heq : Nat.card (G ⧸ C) = Nat.card ↥φ.range :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
          fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
    rw [heq]
    exact Subgroup.card_subgroup_dvd_card φ.range
  rw [hCcard] at hdvd
  have hm_le : m ≤ (Nat.card (MulAut ↥A)).factorization 2 :=
    ((Nat.prime_two).pow_dvd_iff_le_factorization (Nat.card_pos (α := MulAut ↥A)).ne').mp hdvd
  have hrank : Group.rank ↥A = r := by
    have _ := hAelem.1
    have hA_p := hG.to_subgroup A
    have hmul : Nat.card ↥((⊤ : Subgroup ↥A).ohm 2 1) *
        Nat.card ↥((⊤ : Subgroup ↥A).agemo 2 1) = Nat.card ↥A :=
      Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := ↥A) 2 1
    have htop_ohm : (⊤ : Subgroup ↥A).ohm 2 1 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact Subgroup.mem_ohm_of_pow_eq_one trivial
        (Subtype.ext (by simpa using hAelem.2 x.1 x.2))
    have hag_one : Nat.card ↥((⊤ : Subgroup ↥A).agemo 2 1) = 1 := by
      rw [htop_ohm, Subgroup.card_top] at hmul
      exact mul_left_cancel₀ (Nat.card_pos (α := ↥A)).ne' (by simpa using hmul)
    have hfratt : frattini ↥A = (⊤ : Subgroup ↥A).agemo 2 1 := hA_p.frattini_eq_top_agemo_one
    have hidx : (frattini ↥A).index = 2 ^ Group.rank ↥A := hA_p.index_frattini_eq_pow_rank
    have hcard_eq : 2 ^ Group.rank ↥A = Nat.card ↥A := by
      have := Subgroup.index_mul_card (frattini ↥A)
      rw [hidx, hfratt, hag_one, mul_one] at this
      exact this
    rw [hAcard] at hcard_eq
    exact Nat.pow_right_injective (by decide) hcard_eq
  have hall := (hG.to_subgroup A).two_mul_factorization_mulAut_le hAcard
  rw [hrank, show 2 * r - r - 1 = r - 1 by omega] at hall
  omega

/-- Bounding `|C_G(A) : C_G(B)| ≤ |S| ^ t` when `[C_G(A), B] ≤ S ≤ A` and `|B : A| = 2 ^ t`. -/
theorem natCard_quotient_centralizer_le_of_comm_le
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {A B S : Subgroup G} (hAB : A ≤ B) (hSA : S ≤ A) (hBnorm : B.Normal)
    [hBcomm : IsMulCommutative ↥B] (hSea : S.IsElemAbelian 2)
    (hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A)
    (hcomm_S : ∀ {g b : G}, g ∈ Subgroup.centralizer (A : Set G) → b ∈ B →
      g * b * g⁻¹ * b⁻¹ ∈ S)
    {t : ℕ} (ht : Nat.card (↥B ⧸ A.subgroupOf B) = 2 ^ t) :
    Nat.card (↥(Subgroup.centralizer (A : Set G)) ⧸
      (Subgroup.centralizer (B : Set G)).subgroupOf (Subgroup.centralizer (A : Set G))) ≤
        Nat.card ↥S ^ t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  set D : Subgroup G := Subgroup.centralizer (B : Set G)
  have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  let _ : CommGroup ↥S := hSea.commGroup
  let φB (g : ↥C) : ↥B →* ↥S :=
    { toFun := fun b ↦ ⟨g.1 * b.1 * g.1⁻¹ * b.1⁻¹, hcomm_S g.2 b.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ by
        apply Subtype.ext
        have hc₂ : g.1 * b₂.1 * g.1⁻¹ ∈ B := hBnorm.conj_mem b₂.1 b₂.2 g.1
        have h2 : (g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹) * b₁.1⁻¹ =
            b₁.1⁻¹ * (g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹) :=
          hBcomm_val (B.mul_mem hc₂ (B.inv_mem b₂.2)) (B.inv_mem b₁.2)
        change g.1 * (b₁.1 * b₂.1) * g.1⁻¹ * (b₁.1 * b₂.1)⁻¹ =
          (g.1 * b₁.1 * g.1⁻¹ * b₁.1⁻¹) * (g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹)
        calc g.1 * (b₁.1 * b₂.1) * g.1⁻¹ * (b₁.1 * b₂.1)⁻¹
            = (g.1 * b₁.1 * g.1⁻¹) * ((g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹) * b₁.1⁻¹) := by group
          _ = (g.1 * b₁.1 * g.1⁻¹) * (b₁.1⁻¹ * (g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹)) := by rw [h2]
          _ = (g.1 * b₁.1 * g.1⁻¹ * b₁.1⁻¹) * (g.1 * b₂.1 * g.1⁻¹ * b₂.1⁻¹) := by group }
  let φQ (g : ↥C) : (↥B ⧸ A.subgroupOf B) →* ↥S :=
    QuotientGroup.lift (A.subgroupOf B) (φB g) fun b hb ↦ by
      apply Subtype.ext
      change g.1 * b.1 * g.1⁻¹ * b.1⁻¹ = 1
      calc g.1 * b.1 * g.1⁻¹ * b.1⁻¹ = b.1 * g.1 * g.1⁻¹ * b.1⁻¹ := by rw [g.2 b.1 hb]
        _ = 1 := by group
  let φ : ↥C →* ((↥B ⧸ A.subgroupOf B) →* ↥S) :=
    { toFun := φQ
      map_one' := by
        ext b
        change (1 : G) * b.1 * (1 : G)⁻¹ * b.1⁻¹ = 1
        simp
      map_mul' := fun g₁ g₂ ↦ by
        ext b
        have hS2 : g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹ ∈ S := hcomm_S g₂.2 b.2
        have hS1 : g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹ ∈ S := hcomm_S g₁.2 b.2
        have hconj2 : g₁.1 * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * g₁.1⁻¹ =
            g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹ := by
          calc g₁.1 * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * g₁.1⁻¹
              = (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * g₁.1 * g₁.1⁻¹ := by rw [g₁.2 _ (hSA hS2)]
            _ = g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹ := by group
        have hcomm12 : (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) =
            (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) :=
          hBcomm_val (hAB (hSA hS2)) (hAB (hSA hS1))
        change (g₁.1 * g₂.1) * b.1 * (g₁.1 * g₂.1)⁻¹ * b.1⁻¹ =
          (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹)
        calc (g₁.1 * g₂.1) * b.1 * (g₁.1 * g₂.1)⁻¹ * b.1⁻¹
            = (g₁.1 * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * g₁.1⁻¹) *
                (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) := by group
          _ = (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) * (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) := by rw [hconj2]
          _ = (g₁.1 * b.1 * g₁.1⁻¹ * b.1⁻¹) * (g₂.1 * b.1 * g₂.1⁻¹ * b.1⁻¹) := hcomm12 }
  have hφ_ker : φ.ker = D.subgroupOf C := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, D]
    constructor
    · intro hg b hb
      have h1 : g.1 * b * g.1⁻¹ * b⁻¹ = 1 :=
        congrArg (fun f : (↥B ⧸ A.subgroupOf B) →* ↥S ↦ (f (QuotientGroup.mk ⟨b, hb⟩)).1) hg
      calc b * g.1 = (g.1 * b * g.1⁻¹ * b⁻¹)⁻¹ * (g.1 * b) := by group
        _ = 1⁻¹ * (g.1 * b) := by rw [h1]
        _ = g.1 * b := by simp
    · intro hg
      ext b
      change g.1 * b.1 * g.1⁻¹ * b.1⁻¹ = 1
      calc g.1 * b.1 * g.1⁻¹ * b.1⁻¹ = b.1 * g.1 * g.1⁻¹ * b.1⁻¹ := by rw [hg b.1 b.2]
        _ = 1 := by group
  have hQcomm : IsMulCommutative (↥B ⧸ A.subgroupOf B) := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    rcases QuotientGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientGroup.mk_surjective b with ⟨y, rfl⟩
    exact congrArg QuotientGroup.mk (hBcomm.is_comm.comm x y)
  have hQ2 : ∀ q : ↥B ⧸ A.subgroupOf B, q ^ 2 = 1 := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨b, rfl⟩
    change (QuotientGroup.mk' (A.subgroupOf B) b) ^ 2 = 1
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hsq_mem_A b.2
  have : (D.subgroupOf C).Normal := hφ_ker ▸ φ.normal_ker
  have : Finite ((↥B ⧸ A.subgroupOf B) →* ↥S) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [← hφ_ker]
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [heq]
  calc Nat.card ↥φ.range ≤ Nat.card ((↥B ⧸ A.subgroupOf B) →* ↥S) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card ↥S ^ t :=
        natCard_monoidHom_elemAbelian_two_le
          ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) hQ2 ht

/-! ### Result 3: Sharp Boundary Equality (`t = r`, `℧₁(B) = A`) -/

/-- If a finite `2`-group `G` of order `2 ^ n` and exponent `2 ^ e` (`2 ≤ e`) has a maximal
normal elementary abelian subgroup `A ◁ G` of order `2 ^ r` attaining equality
`2 * n = r * (3 * r - 1) + 2 * e * r` in Laffey's bound, then the number of elementary abelian
subgroups of order `2 ^ r` in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_equality_bound {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e r : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hexp : Monoid.exponent G = 2 ^ e) (he2 : 2 ≤ e) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : Nat.card ↥A = 2 ^ r) (heq : 2 * n = r * (3 * r - 1) + 2 * e * r) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ r} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAnorm : A.Normal := hmax.prop.1
  have hAelem : A.IsElemAbelian 2 := hmax.prop.2
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at hcard
    have : Subsingleton G := by
      let _ : Fintype G := Fintype.ofFinite G
      exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hcard])
    have ebot : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 0} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨⊥, Subgroup.isElemAbelian_bot 2 G, by simp⟩
        left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (Subsingleton.elim ⊥ K)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr ebot, Nat.card_unique]
  · let P : Subgroup G → Prop := fun H ↦
      H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2 ∧ A ≤ H
    have hAP : P A := by
      refine ⟨hAnorm, hAelem.1, ?_, le_rfl⟩
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro x
      have hx2 : x ^ 2 = 1 := Subtype.ext (hAelem.2 x.1 x.2)
      calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
        _ = 1 := by rw [hx2, one_pow]
    rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup G | P H}) hAP with
      ⟨B, hAB, hBmaxP⟩
    have hBnorm : B.Normal := hBmaxP.prop.1
    have hBcomm : IsMulCommutative ↥B := hBmaxP.prop.2.1
    have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmaxP.prop.2.2.1
    have hBmax : Maximal
        (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2) B :=
      ⟨⟨hBnorm, hBcomm, hBexp⟩, fun H hH hBH ↦
        hBmaxP.le_of_ge ⟨hH.1, hH.2.1, hH.2.2, hAB.trans hBH⟩ hBH⟩
    have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
      congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    have hBpow4 : ∀ {x : G}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
      have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hBexp) ⟨x, hx⟩
      simpa using congrArg Subtype.val this
    have hBohm1 : B.ohm 2 1 = A := by
      have hAle : A ≤ B.ohm 2 1 := fun a ha ↦
        Subgroup.mem_ohm_of_pow_eq_one (hAB ha) (by simpa using hAelem.2 a ha)
      have hElem : (B.ohm 2 1).IsElemAbelian 2 := by
        refine ⟨⟨⟨fun a b ↦ Subtype.ext (hBcomm_val (Subgroup.ohm_le_self a.2)
          (Subgroup.ohm_le_self b.2))⟩⟩, fun x hx ↦ ?_⟩
        rw [Subgroup.ohm_def] at hx
        refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
          (fun y hy ↦ by simpa using hy.2) (one_pow 2)
          (fun a b ha hb ha2 hb2 ↦ ?_)
          (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
        have haB : a ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
        have hbB : b ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact hb)
        have hc : Commute a b := hBcomm_val haB hbB
        rw [hc.mul_pow, ha2, hb2, one_mul]
      exact le_antisymm (hmax.le_of_ge ⟨Subgroup.ohm_normal, hElem⟩ hAle) hAle
    have hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ by
      rw [← hBohm1]
      refine Subgroup.mem_ohm_of_pow_eq_one (B.pow_mem hx 2) ?_
      rw [pow_one, ← pow_mul]
      exact hBpow4 hx
    let sqHom : ↥B →* ↥B :=
      { toFun := fun b ↦ b ^ 2
        map_one' := one_pow 2
        map_mul' := fun x y ↦ Commute.mul_pow (hBcomm.is_comm.comm x y) 2 }
    have hsq_ker : sqHom.ker = A.subgroupOf B := by
      ext b
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sqHom, MonoidHom.coe_mk,
        OneHom.coe_mk]
      constructor
      · intro hb
        rw [← hBohm1]
        exact Subgroup.mem_ohm_of_pow_eq_one b.2 (by simpa using congrArg Subtype.val hb)
      · intro hb
        exact Subtype.ext (by simpa using hAelem.2 b.1 hb)
    have hsq_range : sqHom.range ≤ A.subgroupOf B := by
      rintro _ ⟨b, rfl⟩
      exact hsq_mem_A b.2
    have hBA_le : Nat.card (↥B ⧸ A.subgroupOf B) ≤ 2 ^ r := by
      rw [← hsq_ker]
      have heq' := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      rw [heq']
      calc Nat.card ↥sqHom.range ≤ Nat.card ↥(A.subgroupOf B) :=
            Nat.card_le_card_of_injective (Subgroup.inclusion hsq_range)
              (Subgroup.inclusion_injective hsq_range)
        _ = Nat.card ↥A := natCard_subgroupOf_eq hAB
        _ = 2 ^ r := hAcard
    rcases IsPGroup.iff_card.mp ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) with ⟨t, ht⟩
    have ht_le : t ≤ r := by
      rw [ht] at hBA_le
      exact (Nat.pow_le_pow_iff_right (by decide)).mp hBA_le
    have hBcard : Nat.card ↥B = 2 ^ (t + r) := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
      rw [ht, natCard_subgroupOf_eq hAB, hAcard, ← pow_add] at hmul
      exact hmul
    set C : Subgroup G := Subgroup.centralizer (A : Set G)
    set D : Subgroup G := Subgroup.centralizer (B : Set G)
    have hDC : D ≤ C := Subgroup.centralizer_le hAB
    have hBD : B ≤ D := fun b hb a ha ↦ hBcomm_val ha hb
    have hcomm_in_A : ∀ {g b : G}, g ∈ C → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ A := fun {g b} hg hb ↦ by
      have hconjB : g * b * g⁻¹ ∈ B := hBnorm.conj_mem b hb g
      have hmemB : g * b * g⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
      rw [← hBohm1]
      refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
      rw [pow_one]
      have hc : Commute (g * b * g⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
      rw [hc.mul_pow, conj_pow, inv_pow]
      have hg_b2 : g * b ^ 2 * g⁻¹ = b ^ 2 := by
        calc g * b ^ 2 * g⁻¹ = b ^ 2 * g * g⁻¹ := by rw [hg (b ^ 2) (hsq_mem_A hb)]
          _ = b ^ 2 := by group
      rw [hg_b2, mul_inv_cancel]
    have hCD_bound : Nat.card (↥C ⧸ D.subgroupOf C) ≤ 2 ^ (r * t) := by
      have h1 := natCard_quotient_centralizer_le_of_comm_le hG hAB le_rfl hBnorm hAelem hsq_mem_A
        hcomm_in_A ht
      rwa [hAcard, ← pow_mul] at h1
    have hDohm2 : D.ohm 2 2 = B :=
      hG.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd (s := 2) (by decide) hBmax
    have hDohm2_map : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := by
      rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
        Subgroup.range_subtype, hDohm2]
    have hDohm2_cent : (⊤ : Subgroup ↥D).ohm 2 2 ≤ Subgroup.center ↥D := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      have hxB : x.1 ∈ B := by
        have hmap : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := hDohm2_map
        rw [← hmap]
        exact ⟨x, hx, rfl⟩
      exact (y.2 x.1 hxB).symm
    have hDohm1_map : ((⊤ : Subgroup ↥D).ohm 2 1).map D.subtype = A := by
      rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
        Subgroup.range_subtype, ← hBohm1]
      refine le_antisymm ?_ (Subgroup.ohm_mono hBD)
      rw [Subgroup.ohm_le_iff]
      intro x hx hx2
      have hx2' : x ^ 2 = 1 := by simpa using hx2
      have hx4 : x ^ (2 ^ 2) = 1 := by
        calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
          _ = 1 := by rw [hx2', one_pow]
      have hxB : x ∈ B := hDohm2 ▸ Subgroup.mem_ohm_of_pow_eq_one hx hx4
      exact Subgroup.mem_ohm_of_pow_eq_one hxB hx2
    have hD_bound : Nat.card ↥D ≤ 2 ^ (t + r + r * (e - 2)) := by
      have h1 := (hG.to_subgroup D).natCard_le_natCard_ohm_mul_pow
        (dvd_trans (exponent_subgroup_dvd D) (by rw [hexp])) (by decide) hDohm2_cent
      have h2card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 2) = 2 ^ (t + r) := by
        rw [← natCard_map_subtype, hDohm2_map, hBcard]
      have h1card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 1) = 2 ^ r := by
        rw [← natCard_map_subtype, hDohm1_map, hAcard]
      rw [h2card, h1card, ← pow_mul, ← pow_add] at h1
      exact h1
    rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
    rcases IsPGroup.iff_card.mp ((hG.to_subgroup C).to_quotient (D.subgroupOf C)) with ⟨c, hc⟩
    rcases IsPGroup.iff_card.mp (hG.to_subgroup D) with ⟨d, hd⟩
    have hnmcd : n = m + c + d := by
      have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.subgroupOf C)
      rw [natCard_subgroupOf_eq hDC, hc, hd, ← pow_add] at hmul₂
      rw [hcard, hm, hmul₂, ← pow_add, ← add_assoc] at hmul₁
      exact Nat.pow_right_injective (by decide) hmul₁
    have hm_bound : 2 * m ≤ r * (r - 1) :=
      two_mul_natCard_quotient_centralizer_le hG hAelem hAcard hm
    have hc_bound : c ≤ r * t := by
      rw [hc] at hCD_bound
      exact (Nat.pow_le_pow_iff_right (by decide)).mp hCD_bound
    have hd_bound : d ≤ t + r + r * (e - 2) := by
      rw [hd] at hD_bound
      exact (Nat.pow_le_pow_iff_right (by decide)).mp hD_bound
    have hring1 : r * (r - 1) + 2 * (r * r) = r * (3 * r - 1) := by
      have hsub : r - 1 + 2 * r = 3 * r - 1 := by omega
      calc r * (r - 1) + 2 * (r * r) = r * (r - 1 + 2 * r) := by ring
        _ = r * (3 * r - 1) := by rw [hsub]
    have hring2 : r + r + r * (e - 2) = e * r := by
      calc r + r + r * (e - 2) = r * (2 + (e - 2)) := by ring
        _ = r * e := by rw [Nat.add_sub_cancel' he2]
        _ = e * r := mul_comm r e
    have ht_eq_r : t = r := by
      by_contra hne
      have ht_lt : t < r := lt_of_le_of_ne ht_le hne
      have hrt_lt : r * t < r * r := Nat.mul_lt_mul_of_pos_left ht_lt hr_pos
      have h2n_lt : 2 * n < r * (3 * r - 1) + 2 * e * r := by
        rw [mul_assoc 2 e r]
        omega
      omega
    have hsq_card_eq : Nat.card ↥sqHom.range = Nat.card ↥(A.subgroupOf B) := by
      have heq' := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      rw [← heq', hsq_ker, ht, ht_eq_r, natCard_subgroupOf_eq hAB, hAcard]
    have hsq_eq : sqHom.range = A.subgroupOf B := by
      let _ : Fintype ↥sqHom.range := Fintype.ofFinite _
      let _ : Fintype ↥(A.subgroupOf B) := Fintype.ofFinite _
      by_contra hne
      have hlt : sqHom.range < A.subgroupOf B := lt_of_le_of_ne hsq_range hne
      have hclt := natCard_lt_of_lt hlt
      omega
    have ha_sq : ∀ a ∈ A, ∃ b ∈ B, b ^ 2 = a := fun a ha ↦ by
      have hmem : (⟨a, hAB ha⟩ : ↥B) ∈ sqHom.range := by
        rw [hsq_eq, Subgroup.mem_subgroupOf]
        exact ha
      obtain ⟨⟨b, hbB⟩, hsqb⟩ := hmem
      exact ⟨b, hbB, congrArg Subtype.val hsqb⟩
    have hnorm_le_C : ∀ K : Subgroup G, K.Normal → K.IsElemAbelian 2 → K ≤ C := by
      intro K hKnorm hKea k hkK a haA
      obtain ⟨b, hbB, rfl⟩ := ha_sq a haA
      set c₀ : G := k * b * k⁻¹ * b⁻¹
      have hcK : c₀ ∈ K := by
        have hkb : b * k⁻¹ * b⁻¹ ∈ K := hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) b
        simpa [c₀, mul_assoc] using K.mul_mem hkK hkb
      have hc2 : c₀ ^ 2 = 1 := hKea.2 c₀ hcK
      have hcB : c₀ ∈ B := B.mul_mem (hBnorm.conj_mem b hbB k) (B.inv_mem hbB)
      have hcA : c₀ ∈ A := hBohm1 ▸ Subgroup.mem_ohm_of_pow_eq_one hcB (by simpa using hc2)
      have hkb_eq : k * b * k⁻¹ = c₀ * b := by simp [c₀]
      have hkb_sq : k * b ^ 2 * k⁻¹ = b ^ 2 := by
        calc k * b ^ 2 * k⁻¹ = (k * b * k⁻¹) ^ 2 := by rw [conj_pow]
          _ = (c₀ * b) ^ 2 := by rw [hkb_eq]
          _ = c₀ ^ 2 * b ^ 2 := Commute.mul_pow (hBcomm_val (hAB hcA) hbB) 2
          _ = b ^ 2 := by rw [hc2, one_mul]
      calc b ^ 2 * k = (k * b ^ 2 * k⁻¹) * k := by rw [hkb_sq]
        _ = k * b ^ 2 := by group
    let E : Set (Subgroup G) := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ r}
    have hE_inv : ∀ (g : G) (K : Subgroup G), K ∈ E →
        K.map (MulAut.conj g).toMonoidHom ∈ E := fun g K ⟨hKea, hKcard⟩ ↦
      ⟨hKea.map _, by
        rw [(Nat.card_congr
          (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm]
        exact hKcard⟩
    have hmodE := hG.card_eq_card_normal_modEq E hE_inv
    have heq_norm :
        {K : Subgroup G | K ∈ E ∧ K.Normal} =
          {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ r ∧ K.Normal ∧ K ≤ C} := by
      ext K
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3, hnorm_le_C K h3 h1⟩,
        fun ⟨h1, h2, h3, _⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have hnormC_odd := normal_elemAbelian_le_centralizer_count_modEq_one hG hAnorm hAelem
      (by rw [hAcard])
    exact hmodE.trans (by rw [heq_norm]; exact hnormC_odd)

end Papers.arxiv_2201_07504
