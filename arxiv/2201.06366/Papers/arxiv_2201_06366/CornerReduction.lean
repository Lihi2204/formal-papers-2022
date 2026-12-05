module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Papers.arxiv_2201_06366.Defs
public import Papers.arxiv_2201_06366.IdempotentAlgebra
public import TauCeti.RingTheory.Idempotents.Corner.Basic


/-!
# Corner Algebra Isomorphism and Weight Reduction

Corner-algebra isomorphism $\widehat{T}(\mathbb{F}G)\widehat{T} \simeq \mathbb{F}(G/T)$ for a
normal subgroup $T \trianglelefteq G$ with $|T| \ne 0$ in $\mathbb{F}$, together with
dimension, Hamming weight, and weight-distribution preservation and the image of cocyclic ideals.

## Main declarations

- `quotientCornerAlgEquiv`, `quotientCornerAlgEquiv_apply`, `quotientCornerAlgEquiv_compress`,
  `quotientCornerAlgEquiv_symm_single`: $\mathbb{F}$-algebra isomorphism
  $\varphi_T : \widehat{T}(\mathbb{F}G)\widehat{T} \simeq \mathbb{F}(G/T)$ induced by the
  quotient map $G \to G/T$.
- `wordWeight_eq_card_mul_wordWeight_quotientCornerAlgEquiv`: weight scaling
  $w(\alpha) = |T| \cdot w(\varphi_T(\alpha))$ on $\widehat{T}(\mathbb{F}G)\widehat{T}$.
- `quotientIdealOfCornerIdeal`, `mem_quotientIdealOfCornerIdeal_iff`: image ideal $\varphi_T(I)$
  in $\mathbb{F}(G/T)$.
- `idealDim_quotientIdealOfCornerIdeal`, `idealWeight_quotientIdealOfCornerIdeal`,
  `idealWeightDist_quotientIdealOfCornerIdeal_mul`,
  `idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd`: preservation of dimension, minimum
  weight, and weight distribution under $\varphi_T$ for ideals in $(\mathbb{F}G)\widehat{T}$.
- `quotientIdealOfCornerIdeal_cocyclicIdeal`, `quotientIdealOfCornerIdeal_cocyclicIdeal_self`,
  `cocyclicIdeal_mul_subgroupIdem_of_le`: absorption of $\widehat{T}$ into $I_H$ for $T \le H$
  and corner reduction $\varphi_T(I_H) = I_{H/T}$ and $\varphi_H(I_H) = I_\perp$.

## Source correspondence

- Formalizes the Section 2 corner-algebra isomorphism $\varphi_T$ (`\cite{MS}`, Proposition
  3.6.7) and Lemma `\ref{reduction1}` in `main.tex`, together with
  its application to cocyclic ideals $I_H$ used in Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2201_06366

section CornerReduction

private lemma mapDomain_finset_sum {F G H ι : Type*} [Semiring F] [Monoid G] [Monoid H]
    (f : G →* H) (s : Finset ι) (u : ι → MonoidAlgebra F G) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, u i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (u i) := by
  simpa only [← MonoidAlgebra.mapDomainRingHom_apply] using
    map_sum (MonoidAlgebra.mapDomainRingHom F f) u s

private lemma mapDomain_mk'_subgroupIdem (F G : Type*) [Field F] [Group G]
    (T : Subgroup G) [Finite T] [T.Normal] (hT : (Nat.card T : F) ≠ 0) :
    MonoidAlgebra.mapDomain (QuotientGroup.mk' T) (subgroupIdem F T) = 1 := by
  let _ := Fintype.ofFinite T
  rw [subgroupIdem_eq_smul_sum, MonoidAlgebra.mapDomain_smul, mapDomain_finset_sum,
    Finset.sum_congr rfl fun t _ ↦ by
      rw [MonoidAlgebra.mapDomain_single, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff (t : G)).mpr t.2, ← MonoidAlgebra.one_def],
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F,
    smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- For a normal subgroup $T \trianglelefteq G$ of a finite group with $|T| \ne 0$ in
$\mathbb{F}$, the corner algebra $\widehat{T}(\mathbb{F}G)\widehat{T}$ is isomorphic as an
$\mathbb{F}$-algebra to $\mathbb{F}(G/T)$ via $x \mapsto \mathrm{mapDomain}(\pi_T)(x)$. -/
noncomputable def quotientCornerAlgEquiv (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0) :
    (isIdempotentElem_subgroupIdem F T hT).Corner ≃ₐ[F] MonoidAlgebra F (G ⧸ T) := by
  let he := isIdempotentElem_subgroupIdem F T hT
  have hcent : IsMulCentral (subgroupIdem F T) := isMulCentral_subgroupIdem F T
  let toAlg : he.Corner →ₐ[F] MonoidAlgebra F (G ⧸ T) :=
    { toFun b := MonoidAlgebra.mapDomain (QuotientGroup.mk' T) b.1
      map_one' := by
        rw [IsIdempotentElem.Corner.val_one]
        exact mapDomain_mk'_subgroupIdem F G T hT
      map_mul' b c := by
        rw [IsIdempotentElem.Corner.val_mul]
        exact MonoidAlgebra.mapDomain_mul (QuotientGroup.mk' T) b.1 c.1
      map_zero' := by
        rw [@IsIdempotentElem.Corner.val_zero (MonoidAlgebra F G) _ (subgroupIdem F T) he]
        exact MonoidAlgebra.mapDomain_zero (QuotientGroup.mk' T)
      map_add' b c := by
        rw [IsIdempotentElem.Corner.val_add]
        exact MonoidAlgebra.mapDomain_add (QuotientGroup.mk' T) b.1 c.1
      commutes' r := by
        rw [IsIdempotentElem.Corner.val_algebraMap, MonoidAlgebra.mapDomain_smul,
          mapDomain_mk'_subgroupIdem F G T hT, Algebra.algebraMap_eq_smul_one] }
  let φ₀ : G →* he.Corner :=
    { toFun g := he.compress (MonoidAlgebra.single g 1)
      map_one' := Subtype.ext <| by
        rw [he.val_compress, IsIdempotentElem.Corner.val_one, ← MonoidAlgebra.one_def, mul_one,
          he.eq]
      map_mul' g₁ g₂ := Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_mul, he.val_compress, he.val_compress, he.val_compress,
          ← one_mul (1 : F), ← MonoidAlgebra.single_mul_single, one_mul]
        symm
        calc subgroupIdem F T * MonoidAlgebra.single g₁ 1 * subgroupIdem F T *
              (subgroupIdem F T * MonoidAlgebra.single g₂ 1 * subgroupIdem F T)
            = subgroupIdem F T * MonoidAlgebra.single g₁ 1 *
                (subgroupIdem F T * subgroupIdem F T) *
                (MonoidAlgebra.single g₂ 1 * subgroupIdem F T) := by simp only [mul_assoc]
          _ = subgroupIdem F T * MonoidAlgebra.single g₁ 1 *
                (subgroupIdem F T * MonoidAlgebra.single g₂ 1) * subgroupIdem F T := by
                rw [he.eq]; simp only [mul_assoc]
          _ = subgroupIdem F T * (MonoidAlgebra.single g₁ 1 * MonoidAlgebra.single g₂ 1) *
                subgroupIdem F T := by
                rw [(hcent.comm (MonoidAlgebra.single g₂ 1)).eq]
                simp only [mul_assoc, he.eq] }
  have hker : T ≤ φ₀.ker := fun t ht ↦ Subtype.ext <| by
    change (he.compress (MonoidAlgebra.single t 1)).1 = (1 : he.Corner).1
    rw [he.val_compress, IsIdempotentElem.Corner.val_one,
      (hcent.comm (MonoidAlgebra.single t 1)).eq, single_mul_subgroupIdem_of_mem F ht, he.eq]
  let invAlg : MonoidAlgebra F (G ⧸ T) →ₐ[F] he.Corner :=
    MonoidAlgebra.lift F he.Corner (G ⧸ T) (QuotientGroup.lift T φ₀ hker)
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ ?_
  · refine MonoidAlgebra.algHom_ext (fun q ↦ ?_) (AlgHom.ext fun r ↦ ?_)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      have hinv : invAlg (MonoidAlgebra.single (QuotientGroup.mk' T g) 1) =
          he.compress (MonoidAlgebra.single g 1) := by
        change MonoidAlgebra.lift F he.Corner (G ⧸ T) (QuotientGroup.lift T φ₀ hker)
          (MonoidAlgebra.single (QuotientGroup.mk' T g) 1) = _
        rw [MonoidAlgebra.lift_single, one_smul, QuotientGroup.mk'_apply, QuotientGroup.lift_mk']
        rfl
      rw [hinv]
      change MonoidAlgebra.mapDomain (QuotientGroup.mk' T)
        (he.compress (MonoidAlgebra.single g 1)).1 =
        MonoidAlgebra.single (QuotientGroup.mk' T g) 1
      rw [he.val_compress, MonoidAlgebra.mapDomain_mul, MonoidAlgebra.mapDomain_mul,
        mapDomain_mk'_subgroupIdem F G T hT, one_mul, mul_one, MonoidAlgebra.mapDomain_single]
    · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        MonoidAlgebra.singleOneAlgHom_apply]
      rw [show MonoidAlgebra.single (1 : G ⧸ T) r =
          algebraMap F (MonoidAlgebra F (G ⧸ T)) r from by
          rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
            smul_eq_mul, mul_one],
        AlgHom.commutes, AlgHom.commutes]
  · ext b
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    change invAlg (MonoidAlgebra.mapDomain (QuotientGroup.mk' T) b.1) = b
    rw [MonoidAlgebra.lift_mapDomain]
    have hlift : ∀ x : MonoidAlgebra F G,
        MonoidAlgebra.lift F he.Corner G ((QuotientGroup.lift T φ₀ hker).comp
          (QuotientGroup.mk' T)) x = he.compress x := fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, IsIdempotentElem.compress_add, hx, hy]
      | single g r =>
        rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.lift_mk', show MonoidAlgebra.single g r =
            r • MonoidAlgebra.single g (1 : F) from by simp, he.compress_smul]
        rfl
    rw [hlift b.1, he.compress_val b]

/-- Evaluation of `quotientCornerAlgEquiv` as `MonoidAlgebra.mapDomain (QuotientGroup.mk' T)`. -/
@[simp]
theorem quotientCornerAlgEquiv_apply (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (b : (isIdempotentElem_subgroupIdem F T hT).Corner) :
    quotientCornerAlgEquiv F G T hT b =
      MonoidAlgebra.mapDomain (QuotientGroup.mk' T) b.1 :=
  (rfl)

/-- Applying `quotientCornerAlgEquiv` to `compress x` agrees with `mapDomain` on `x`. -/
theorem quotientCornerAlgEquiv_compress (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0) (x : MonoidAlgebra F G) :
    quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress x) =
      MonoidAlgebra.mapDomain (QuotientGroup.mk' T) x := by
  rw [quotientCornerAlgEquiv_apply, IsIdempotentElem.val_compress, MonoidAlgebra.mapDomain_mul,
    MonoidAlgebra.mapDomain_mul, mapDomain_mk'_subgroupIdem F G T hT, one_mul, mul_one]

/-- Inverse of `quotientCornerAlgEquiv` on a single coset element `single (g : G ⧸ T) r`. -/
@[simp]
theorem quotientCornerAlgEquiv_symm_single (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0) (g : G) (r : F) :
    (quotientCornerAlgEquiv F G T hT).symm (MonoidAlgebra.single (g : G ⧸ T) r) =
      (isIdempotentElem_subgroupIdem F T hT).compress (MonoidAlgebra.single g r) := by
  apply (quotientCornerAlgEquiv F G T hT).injective
  rw [AlgEquiv.apply_symm_apply, quotientCornerAlgEquiv_compress, MonoidAlgebra.mapDomain_single,
    QuotientGroup.mk'_apply]

private lemma coeff_mapDomain_mk' {F G : Type*} [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] [Fintype T] (x : MonoidAlgebra F G) (g : G) :
    (MonoidAlgebra.mapDomain (QuotientGroup.mk' T) x).coeff (QuotientGroup.mk' T g) =
      ∑ t : T, x.coeff (g * (t : G)⁻¹) := by
  classical
  let _ := Fintype.ofFinite G
  rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype _ _ (fun a ↦ by rw [Finsupp.single_zero, Finsupp.zero_apply])]
  simp_rw [Finsupp.single_apply,
    show ∀ a : G, (QuotientGroup.mk' T a = QuotientGroup.mk' T g) ↔ a⁻¹ * g ∈ T from
      fun a ↦ by rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq],
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun a ha ↦ ⟨a⁻¹ * g, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ inv_inj.mp (mul_right_cancel (Subtype.ext_iff.mp h)))
    (fun t _ ↦ ⟨g * (t : G)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [show (g * (t : G)⁻¹)⁻¹ * g = t.1 by group]; exact t.2⟩, Subtype.ext (by group)⟩)
    (fun a _ ↦ by rw [show g * (a⁻¹ * g)⁻¹ = a by group])

private lemma coeff_corner_eq_inv_card_mul_coeff_quotientCornerAlgEquiv
    (F G : Type*) [Field F] [Group G] [Finite G] (T : Subgroup G) [T.Normal]
    (hT : (Nat.card T : F) ≠ 0) (b : (isIdempotentElem_subgroupIdem F T hT).Corner) (g : G) :
    b.1.coeff g = (Nat.card T : F)⁻¹ *
      (quotientCornerAlgEquiv F G T hT b).coeff (QuotientGroup.mk' T g) := by
  classical
  let _ := Fintype.ofFinite T
  calc b.1.coeff g
      = (b.1 * subgroupIdem F T).coeff g := by
          rw [(isIdempotentElem_subgroupIdem F T hT).corner_val_mul b]
    _ = (Nat.card T : F)⁻¹ * ∑ t : T, b.1.coeff (g * (t : G)⁻¹) :=
          coeff_mul_subgroupIdem F b.1 T g
    _ = (Nat.card T : F)⁻¹ *
          (quotientCornerAlgEquiv F G T hT b).coeff (QuotientGroup.mk' T g) := by
          rw [quotientCornerAlgEquiv_apply, coeff_mapDomain_mk']

/-- For any element $b \in \widehat{T}(\mathbb{F}G)\widehat{T}$, its Hamming weight equals
$|T| \cdot w(\varphi_T(b))$. -/
theorem wordWeight_eq_card_mul_wordWeight_quotientCornerAlgEquiv
    (F G : Type*) [Field F] [Group G] [Fintype G] (T : Subgroup G) [T.Normal]
    [Fintype (G ⧸ T)] (hT : (Nat.card T : F) ≠ 0)
    (b : (isIdempotentElem_subgroupIdem F T hT).Corner) :
    wordWeight b.1 = Nat.card T * wordWeight (quotientCornerAlgEquiv F G T hT b) := by
  classical
  let y := quotientCornerAlgEquiv F G T hT b
  rw [wordWeight_eq_card_support b.1, wordWeight_eq_card_support y]
  have hsupp : ∀ g : G, g ∈ b.1.coeff.support ↔ QuotientGroup.mk' T g ∈ y.coeff.support :=
    fun g ↦ by
      simp only [Finsupp.mem_support_iff]
      rw [coeff_corner_eq_inv_card_mul_coeff_quotientCornerAlgEquiv F G T hT b g,
        mul_ne_zero_iff, and_iff_right (inv_ne_zero hT)]
  let _ := Fintype.ofFinite T
  let φ : {g : G // g ∈ b.1.coeff.support} ≃ {q : G ⧸ T // q ∈ y.coeff.support} × T :=
    { toFun g := (⟨QuotientGroup.mk' T g.1, (hsupp g.1).mp g.2⟩,
        ⟨(Quotient.out (QuotientGroup.mk' T g.1))⁻¹ * g.1, QuotientGroup.eq.mp (by simp)⟩)
      invFun p := ⟨Quotient.out p.1.1 * p.2.1, (hsupp _).mpr (by
        rw [show QuotientGroup.mk' T (Quotient.out p.1.1 * (p.2.1 : G)) = p.1.1 from by
          rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.out_eq', QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff (p.2.1 : G)).mpr p.2.2, mul_one]]
        exact p.1.2)⟩
      left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
      right_inv p := by ext <;> simp [QuotientGroup.mk'_apply, p.2.2] }
  have hcard := Fintype.card_congr φ
  rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card,
    mul_comm] at hcard

/-- Image ideal $\varphi_T(I) \subseteq \mathbb{F}(G/T)$ of an ideal $I \subseteq \mathbb{F}G$
under the corner algebra isomorphism $\varphi_T : \widehat{T}(\mathbb{F}G)\widehat{T} \simeq
\mathbb{F}(G/T)$. -/
noncomputable def quotientIdealOfCornerIdeal (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) : Ideal (MonoidAlgebra F (G ⧸ T)) :=
  Ideal.map (quotientCornerAlgEquiv F G T hT).toRingEquiv
    { carrier := {b | b.1 ∈ I}
      zero_mem' := I.zero_mem
      add_mem' ha hb := I.add_mem ha hb
      smul_mem' c _ hx := I.mul_mem_left c.1 hx }

/-- Membership in `quotientIdealOfCornerIdeal` via the inverse corner equivalence. -/
@[simp]
theorem mem_quotientIdealOfCornerIdeal_iff (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (y : MonoidAlgebra F (G ⧸ T)) :
    y ∈ quotientIdealOfCornerIdeal F G T hT I ↔
      ((quotientCornerAlgEquiv F G T hT).symm y).1 ∈ I := by
  let e := quotientCornerAlgEquiv F G T hT
  change y ∈ Ideal.map e.toRingEquiv _ ↔ (e.symm y).1 ∈ I
  rw [Ideal.mem_map_iff_of_surjective _ e.toRingEquiv.surjective]
  exact ⟨fun ⟨b, hb, hby⟩ ↦ by
    have hby' : e b = y := hby; rw [← hby', e.symm_apply_apply]; exact hb,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private noncomputable def quotientIdealLinearEquiv (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x) :
    I ≃ₗ[F] quotientIdealOfCornerIdeal F G T hT I where
  toFun x := ⟨quotientCornerAlgEquiv F G T hT
      ((isIdempotentElem_subgroupIdem F T hT).compress x.1), by
    rw [mem_quotientIdealOfCornerIdeal_iff, AlgEquiv.symm_apply_apply,
      IsIdempotentElem.val_compress, ((isMulCentral_subgroupIdem F T).comm x.1).eq, mul_assoc,
      (isIdempotentElem_subgroupIdem F T hT).eq, hI x.1 x.2]
    exact x.2⟩
  invFun y := ⟨((quotientCornerAlgEquiv F G T hT).symm y.1).1,
    (mem_quotientIdealOfCornerIdeal_iff F G T hT I y.1).mp y.2⟩
  left_inv x := Subtype.ext <| by
    have h1 : ((quotientCornerAlgEquiv F G T hT).symm (quotientCornerAlgEquiv F G T hT
        ((isIdempotentElem_subgroupIdem F T hT).compress x.1))).1 = x.1 := by
      rw [AlgEquiv.symm_apply_apply, IsIdempotentElem.val_compress,
        ((isMulCentral_subgroupIdem F T).comm x.1).eq, mul_assoc,
        (isIdempotentElem_subgroupIdem F T hT).eq, hI x.1 x.2]
    exact h1
  right_inv y := Subtype.ext <| by
    change quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress
      ((quotientCornerAlgEquiv F G T hT).symm y.1).1) = y.1
    rw [IsIdempotentElem.compress_val, AlgEquiv.apply_symm_apply]
  map_add' x₁ x₂ := Subtype.ext <| by
    change quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress
      (x₁.1 + x₂.1)) =
      quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress x₁.1) +
      quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress x₂.1)
    rw [IsIdempotentElem.compress_add, map_add]
  map_smul' r x := Subtype.ext <| by
    change quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress
      (r • x.1)) =
      r • quotientCornerAlgEquiv F G T hT ((isIdempotentElem_subgroupIdem F T hT).compress x.1)
    rw [IsIdempotentElem.compress_smul, map_smul]

private lemma wordWeight_quotientIdealLinearEquiv (F G : Type*) [Field F] [Group G] [Fintype G]
    (T : Subgroup G) [T.Normal] [Fintype (G ⧸ T)] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x) (x : I) :
    wordWeight (x : MonoidAlgebra F G) =
      Nat.card T * wordWeight ((quotientIdealLinearEquiv F G T hT I hI x :
        quotientIdealOfCornerIdeal F G T hT I) : MonoidAlgebra F (G ⧸ T)) := by
  have h1 := wordWeight_eq_card_mul_wordWeight_quotientCornerAlgEquiv F G T hT
    ((isIdempotentElem_subgroupIdem F T hT).compress x.1)
  rwa [show ((isIdempotentElem_subgroupIdem F T hT).compress x.1).1 = x.1 from by
    rw [IsIdempotentElem.val_compress, ((isMulCentral_subgroupIdem F T).comm x.1).eq,
      mul_assoc, (isIdempotentElem_subgroupIdem F T hT).eq, hI x.1 x.2]] at h1

/-- Dimension preservation under the corner reduction:
$\dim_{\mathbb{F}}(I) = \dim_{\mathbb{F}}(\varphi_T(I))$. -/
theorem idealDim_quotientIdealOfCornerIdeal (F G : Type*) [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x) :
    idealDim F I = idealDim F (quotientIdealOfCornerIdeal F G T hT I) := by
  rw [idealDim_def, idealDim_def]
  exact (quotientIdealLinearEquiv F G T hT I hI).finrank_eq

/-- Minimum Hamming weight preservation under the corner reduction:
$w(I) = |T| \cdot w(\varphi_T(I))$. -/
theorem idealWeight_quotientIdealOfCornerIdeal (F G : Type*) [Field F] [Group G] [Fintype G]
    (T : Subgroup G) [T.Normal] [Fintype (G ⧸ T)] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x) :
    idealWeight I = Nat.card T * idealWeight (quotientIdealOfCornerIdeal F G T hT I) := by
  let eI := quotientIdealLinearEquiv F G T hT I hI
  have hwt := wordWeight_quotientIdealLinearEquiv F G T hT I hI
  by_cases hbot : I = ⊥
  · have hbot' : quotientIdealOfCornerIdeal F G T hT I = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
        have hy0 := congrArg eI (Subtype.ext ((Submodule.eq_bot_iff _).mp hbot _
          (eI.symm ⟨y, hy⟩).2) : eI.symm ⟨y, hy⟩ = 0)
        rw [eI.apply_symm_apply, map_zero] at hy0; exact congrArg Subtype.val hy0
    rw [hbot', hbot, idealWeight_eq_sInf, idealWeight_eq_sInf]; simp
  · have hbot' : quotientIdealOfCornerIdeal F G T hT I ≠ ⊥ := fun h0 ↦
      hbot ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hy0 : eI ⟨x, hx⟩ = 0 :=
          Subtype.ext ((Submodule.eq_bot_iff _).mp h0 _ (eI ⟨x, hx⟩).2)
        exact congrArg Subtype.val (eI.injective (hy0.trans eI.map_zero.symm)))
    apply le_antisymm
    · obtain ⟨y, hy, hy0, hwy⟩ := exists_wordWeight_eq_idealWeight hbot'
      have hx_ne : ((eI.symm ⟨y, hy⟩ : I) : MonoidAlgebra F G) ≠ 0 := fun h0 ↦ by
        have hyz := congrArg eI (Subtype.ext h0 : eI.symm ⟨y, hy⟩ = 0)
        rw [eI.apply_symm_apply, map_zero] at hyz
        exact hy0 (congrArg Subtype.val hyz)
      calc idealWeight I
          ≤ wordWeight ((eI.symm ⟨y, hy⟩ : I) : MonoidAlgebra F G) :=
              idealWeight_le (eI.symm ⟨y, hy⟩).2 hx_ne
        _ = Nat.card T * wordWeight y := by
              have h := hwt (eI.symm ⟨y, hy⟩)
              change wordWeight (eI.symm ⟨y, hy⟩).1 =
                Nat.card T * wordWeight (eI (eI.symm ⟨y, hy⟩)).1 at h
              rwa [eI.apply_symm_apply] at h
        _ = Nat.card T * idealWeight (quotientIdealOfCornerIdeal F G T hT I) := by rw [hwy]
    · obtain ⟨x, hx, hx0, hwx⟩ := exists_wordWeight_eq_idealWeight hbot
      have hy_ne : ((eI ⟨x, hx⟩ : quotientIdealOfCornerIdeal F G T hT I) :
          MonoidAlgebra F (G ⧸ T)) ≠ 0 := fun h0 ↦ hx0
        (congrArg Subtype.val (eI.injective ((Subtype.ext h0).trans eI.map_zero.symm)))
      calc Nat.card T * idealWeight (quotientIdealOfCornerIdeal F G T hT I)
          ≤ Nat.card T * wordWeight ((eI ⟨x, hx⟩ : quotientIdealOfCornerIdeal F G T hT I) :
              MonoidAlgebra F (G ⧸ T)) :=
              Nat.mul_le_mul_left _ (idealWeight_le (eI ⟨x, hx⟩).2 hy_ne)
        _ = wordWeight x := (hwt ⟨x, hx⟩).symm
        _ = idealWeight I := hwx

/-- Weight distribution preservation under the corner reduction at multiples of $|T|$. -/
theorem idealWeightDist_quotientIdealOfCornerIdeal_mul (F G : Type*) [Field F] [Group G]
    [Fintype G] (T : Subgroup G) [T.Normal] [Fintype (G ⧸ T)] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x) (w : ℕ) :
    idealWeightDist I (Nat.card T * w) =
      idealWeightDist (quotientIdealOfCornerIdeal F G T hT I) w := by
  rw [idealWeightDist_eq_card, idealWeightDist_eq_card]
  let eI := quotientIdealLinearEquiv F G T hT I hI
  have hwt := wordWeight_quotientIdealLinearEquiv F G T hT I hI
  refine Nat.card_congr
    { toFun x := ⟨(eI ⟨x.1, x.2.1⟩).1, (eI ⟨x.1, x.2.1⟩).2, by
        have h := hwt ⟨x.1, x.2.1⟩
        change wordWeight x.1 = Nat.card T * wordWeight (eI ⟨x.1, x.2.1⟩).1 at h
        exact Nat.mul_left_cancel Nat.card_pos (h.symm.trans x.2.2)⟩
      invFun y := ⟨(eI.symm ⟨y.1, y.2.1⟩).1, (eI.symm ⟨y.1, y.2.1⟩).2, by
        have h := hwt (eI.symm ⟨y.1, y.2.1⟩)
        change wordWeight (eI.symm ⟨y.1, y.2.1⟩).1 =
          Nat.card T * wordWeight (eI (eI.symm ⟨y.1, y.2.1⟩)).1 at h
        rw [eI.apply_symm_apply] at h
        exact h.trans (congrArg (Nat.card T * ·) y.2.2)⟩
      left_inv x := Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (eI.symm_apply_apply _))
      right_inv y := Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (eI.apply_symm_apply _)) }

/-- Weight distribution vanishes outside multiples of $|T|$ for ideals in
$(\mathbb{F}G)\widehat{T}$. -/
theorem idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd (F G : Type*) [Field F] [Group G]
    [Fintype G] (T : Subgroup G) [T.Normal] (hT : (Nat.card T : F) ≠ 0)
    (I : Ideal (MonoidAlgebra F G)) (hI : ∀ x ∈ I, x * subgroupIdem F T = x)
    {m : ℕ} (hm : ¬ Nat.card T ∣ m) :
    idealWeightDist I m = 0 := by
  have := Fintype.ofFinite (G ⧸ T)
  rw [idealWeightDist_eq_card]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hm
    ⟨wordWeight (quotientIdealLinearEquiv F G T hT I hI ⟨x.1, x.2.1⟩).1, ?_⟩⟩)
  have h := wordWeight_quotientIdealLinearEquiv F G T hT I hI ⟨x.1, x.2.1⟩
  exact x.2.2.symm.trans h

private lemma mapDomain_mk'_subgroupIdem_of_le (F G : Type*) [Field F] [CommGroup G]
    [Finite G] {T L : Subgroup G} (hTL : T ≤ L) (hT : (Nat.card T : F) ≠ 0) :
    MonoidAlgebra.mapDomain (QuotientGroup.mk' T) (subgroupIdem F L) =
      subgroupIdem F (L.map (QuotientGroup.mk' T)) := by
  classical
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite (L.map (QuotientGroup.mk' T))
  let _ := Fintype.ofFinite T
  rw [subgroupIdem_eq_smul_sum, subgroupIdem_eq_smul_sum,
    MonoidAlgebra.mapDomain_smul, mapDomain_finset_sum]
  let φ : L ≃ (L.map (QuotientGroup.mk' T)) × T :=
    { toFun l := (⟨QuotientGroup.mk' T l.1, Subgroup.mem_map_of_mem _ l.2⟩,
        ⟨(Quotient.out (QuotientGroup.mk' T l.1))⁻¹ * l.1, QuotientGroup.eq.mp (by simp)⟩)
      invFun p := ⟨Quotient.out p.1.1 * p.2.1, by
        obtain ⟨x, hx, hxq⟩ := p.1.2
        have hdiff : (Quotient.out p.1.1 * (p.2.1 : G)) * x⁻¹ ∈ T := by
          rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_mul, map_inv,
            QuotientGroup.mk'_apply, QuotientGroup.out_eq', hxq, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff (p.2.1 : G)).mpr p.2.2, mul_one, mul_inv_cancel]
        simpa using L.mul_mem (hTL hdiff) hx⟩
      left_inv l := Subtype.ext (mul_inv_cancel_left _ _)
      right_inv p := by ext <;> simp [QuotientGroup.mk'_apply, p.2.2] }
  have hcard : Nat.card L = Nat.card (L.map (QuotientGroup.mk' T)) * Nat.card T := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_prod]
    exact Fintype.card_congr φ
  have hsum : (∑ l : L, MonoidAlgebra.mapDomain (QuotientGroup.mk' T)
        (MonoidAlgebra.single (l : G) (1 : F))) =
      Nat.card T • ∑ q : L.map (QuotientGroup.mk' T),
        MonoidAlgebra.single (q : G ⧸ T) (1 : F) := by
    rw [← Fintype.sum_equiv φ.symm (fun p : (L.map (QuotientGroup.mk' T)) × T ↦
        MonoidAlgebra.single (p.1.1 : G ⧸ T) (1 : F)) _ (fun p ↦ by
      simp only [φ, Equiv.coe_fn_symm_mk, MonoidAlgebra.mapDomain_single]
      congr 1
      rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.out_eq', QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff (p.2.1 : G)).mpr p.2.2, mul_one])]
    rw [Fintype.sum_prod_type_right]
    simp [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Finset.smul_sum]
  rw [hsum, hcard, Nat.cast_mul, mul_inv, ← Nat.cast_smul_eq_nsmul F, smul_smul,
    mul_assoc (Nat.card (L.map (QuotientGroup.mk' T)) : F)⁻¹, inv_mul_cancel₀ hT, mul_one]

private lemma map_cocyclicPrimeLift_mk'_of_le {G : Type*} [CommGroup G] {T H : Subgroup G}
    (hTH : T ≤ H) (S : Finset ℕ) :
    (cocyclicPrimeLift G H S).map (QuotientGroup.mk' T) =
      cocyclicPrimeLift (G ⧸ T) (H.map (QuotientGroup.mk' T)) S := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q
  simp only [Subgroup.mem_map, mem_cocyclicPrimeLift_iff, QuotientGroup.mk'_apply]
  refine ⟨fun ⟨x, hx, hxg⟩ ↦ ⟨g ^ (∏ p ∈ S, p), ?_, rfl⟩,
    fun ⟨y, hy, hyg⟩ ↦ ⟨g, ?_, rfl⟩⟩
  · have hdiff : x⁻¹ * g ∈ T := QuotientGroup.eq.mp hxg
    rw [show g ^ (∏ p ∈ S, p) = x ^ (∏ p ∈ S, p) * (x⁻¹ * g) ^ (∏ p ∈ S, p) by
      rw [← mul_pow, mul_inv_cancel_left]]
    exact H.mul_mem hx (hTH (T.pow_mem hdiff _))
  · have hdiff : y⁻¹ * g ^ (∏ p ∈ S, p) ∈ T := QuotientGroup.eq.mp hyg
    rw [show g ^ (∏ p ∈ S, p) = y * (y⁻¹ * g ^ (∏ p ∈ S, p)) from (mul_inv_cancel_left _ _).symm]
    exact H.mul_mem hy (hTH hdiff)

/-- Corner reduction of a cocyclic ideal $I_H$ along a subgroup $T \le H$ yields the cocyclic
ideal $I_{H/T}$ in $\mathbb{F}(G/T)$. -/
theorem quotientIdealOfCornerIdeal_cocyclicIdeal (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (T H : Subgroup G) [Fintype (G ⧸ T)] (hTH : T ≤ H)
    (hT : (Nat.card T : F) ≠ 0) :
    quotientIdealOfCornerIdeal F G T hT (cocyclicIdeal F G H) =
      cocyclicIdeal F (G ⧸ T) (H.map (QuotientGroup.mk' T)) := by
  classical
  let he := isIdempotentElem_subgroupIdem F T hT
  have himg_gen : quotientCornerAlgEquiv F G T hT (he.compress (cocyclicIdem F G H)) =
      cocyclicIdem F (G ⧸ T) (H.map (QuotientGroup.mk' T)) := by
    rw [quotientCornerAlgEquiv_compress, cocyclicIdem_def, cocyclicIdem_def]
    have hidx : (H.map (QuotientGroup.mk' T)).index = H.index := by
      rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient T H hTH).toEquiv
    rw [hidx, mapDomain_finset_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [MonoidAlgebra.mapDomain_smul,
      mapDomain_mk'_subgroupIdem_of_le F G (hTH.trans (le_cocyclicPrimeLift G H S)) hT,
      map_cocyclicPrimeLift_mk'_of_le hTH S]
  rw [cocyclicIdeal_def, cocyclicIdeal_def]
  apply le_antisymm
  · intro y hy
    rw [mem_quotientIdealOfCornerIdeal_iff, Ideal.mem_span_singleton] at hy
    obtain ⟨r, hr⟩ := hy
    rw [← himg_gen, quotientCornerAlgEquiv_compress, Ideal.mem_span_singleton]
    refine ⟨MonoidAlgebra.mapDomain (QuotientGroup.mk' T) r, ?_⟩
    rw [← MonoidAlgebra.mapDomain_mul, ← hr, ← quotientCornerAlgEquiv_apply F G T hT,
      AlgEquiv.apply_symm_apply]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_quotientIdealOfCornerIdeal_iff, ← himg_gen, AlgEquiv.symm_apply_apply, he.val_compress]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

/-- Corner reduction of a cocyclic ideal $I_H$ along $H$ itself produces $I_\perp$ in
$\mathbb{F}(G/H)$. -/
theorem quotientIdealOfCornerIdeal_cocyclicIdeal_self (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (H : Subgroup G) [Fintype (G ⧸ H)] (hH : (Nat.card H : F) ≠ 0) :
    quotientIdealOfCornerIdeal F G H hH (cocyclicIdeal F G H) =
      cocyclicIdeal F (G ⧸ H) ⊥ := by
  rw [quotientIdealOfCornerIdeal_cocyclicIdeal F G H H le_rfl hH]
  congr 1
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  simp [QuotientGroup.eq_one_iff]

/-- Every element of a cocyclic ideal $I_H$ is fixed under right multiplication by $\widehat{T}$
whenever $T \le H$ and $|T| \ne 0$ in $\mathbb{F}$. -/
theorem cocyclicIdeal_mul_subgroupIdem_of_le {F G : Type*} [Field F] [CommGroup G] [Fintype G]
    {T H : Subgroup G} (hTH : T ≤ H) (hT : (Nat.card T : F) ≠ 0) :
    ∀ x ∈ cocyclicIdeal F G H, x * subgroupIdem F T = x := by
  intro x hx
  rw [cocyclicIdeal_def, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨r, rfl⟩
  have hidem : cocyclicIdem F G H * subgroupIdem F T = cocyclicIdem F G H := by
    rw [cocyclicIdem_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_mul_assoc,
      subgroupIdem_mul_subgroupIdem_of_le F (hTH.trans (le_cocyclicPrimeLift G H S)) hT]
  rw [mul_right_comm, hidem]

end CornerReduction

end Papers.arxiv_2201_06366
