module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14980.StableSubspaces

/-!
# Affine-Inversion Maps Without Nontrivial Invariant Subspaces (`arXiv:2206.14980v1`)

This module formalizes the first half of Section 3 (`main.tex:273-337`) of Nikolay Kolomeec and
Denis Bykov, *On the image of an affine subspace under the inverse function within a finite field*
(`arXiv:2206.14980v1`) on canonical `AffineSubspace (ZMod p) F`, `Set.MapsTo`, and
`IntermediateField.frobeniusPow`:

1. **The proper-subfield complement $\mathcal{S}(\mathbb{F}_{p^n})$**:
   `properSubfieldCompl p F` consists of all elements of $F$ not lying in any proper subfield
   $\mathbb{F}_{p^k}$ ($k \mid n$, $k < n$), characterized via intermediate fields, subfields, and
   Frobenius non-fixedness $x^{p^k} \neq x$ (`mem_properSubfieldCompl_iff_pow_ne_self`, Remark 3),
   invariant under $\mathbb{F}_p$-shifts (`add_algebraMap_mem_properSubfieldCompl_iff`), and always
   nonempty (`properSubfieldCompl_nonempty`).
2. **Sufficient condition for no nontrivial invariant affine subspaces (Theorem 3 & Remark 2)**:
   if $A : F \simeq_{\mathbb{F}_p} F$, $b \in F^\times$, and
   $b^{-1} A(b^{-1}) \in \mathcal{S}(F)$ (equivalently $b^{-1} \sigma_{A,b}(b) \in \mathcal{S}(F)$,
   `remark_invatiantSuffCondition`), then $\sigma_{A,b}$ has no invariant affine
   $\mathbb{F}_p$-subspace $U$ with $2 < |U| < |F|$ (`th_invatiantSuffCondition`).
3. **Rescaling corollary (Corollary 1 & Case-1 erratum)**:
   for $b \neq 0$ and $\alpha \in \mathcal{S}(F) \setminus \{0\}$, the rescaled linear equivalence
   $A'(x) = \alpha (b^{-1} A(b^{-1}))^{-1} A(x)$ (`rescaledLinearEquiv`) satisfies Theorem 3
   (`corollary_rescaled_no_nontrivial_invariant`). When $[F : \mathbb{F}_p] = 1$, however,
   $0 \in \mathcal{S}(F)$ vacuously (`corollary1_counterexample_finrank_one`), so Corollary 1's
   unqualified claim that $\alpha \in \mathcal{S}(F)$ yields an invertible $A'$ requires
   $\alpha \neq 0$ or $1 < [F : \mathbb{F}_p]$.
4. **Small-cardinality invariant affine subspace criteria ($1 \le |U| \le 2$)**:
   singleton invariance equals fixed points (`mapsTo_singleton_sigmaAffine_iff`) and pair
   invariance holds iff $p = 2$ and the pair consists of two fixed points or a $2$-cycle
   (`affineSubspace_pair_mapsTo_sigmaAffine_iff`).

## Main declarations

* `Papers.arxiv_2206_14980.properSubfieldCompl`,
  `Papers.arxiv_2206_14980.mem_properSubfieldCompl_iff_pow_ne_self`,
  `Papers.arxiv_2206_14980.properSubfieldCompl_nonempty`: the proper-subfield complement
  $\mathcal{S}(F)$ and its characterizations and nonemptiness.
* `Papers.arxiv_2206_14980.th_invatiantSuffCondition`,
  `Papers.arxiv_2206_14980.remark_invatiantSuffCondition`,
  `Papers.arxiv_2206_14980.th_invatiantSuffCondition_of_sigmaAffine_mem`: Theorem 3 and Remark 2.
* `Papers.arxiv_2206_14980.rescaledLinearMap`, `Papers.arxiv_2206_14980.rescaledLinearEquiv`,
  `Papers.arxiv_2206_14980.corollary_rescaled_no_nontrivial_invariant`,
  `Papers.arxiv_2206_14980.corollary1_counterexample_finrank_one`: Corollary 1, sharp repairs,
  and the degree-$1$ counterexample.
* `Papers.arxiv_2206_14980.mapsTo_singleton_sigmaAffine_iff`,
  `Papers.arxiv_2206_14980.affineSubspace_pair_mapsTo_sigmaAffine_iff`: small-cardinality
  invariant subspace criteria.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 3, lines 273–337):
  * $\mathcal{S}(\mathbb{F}_{p^n})$ (lines 280–284) & Remark 3 (lines 312–314):
    `properSubfieldCompl`, `mem_properSubfieldCompl_iff_forall_subfield`,
    `mem_properSubfieldCompl_iff_pow_ne_self`, `properSubfieldCompl_nonempty`
  * Equation (2) (`\label{eq:ABcondition}`, line 288) & Theorem 3
    (`\label{th:invatiantSuffCondition}`, lines 285–302): `th_invatiantSuffCondition`,
    `th_invatiantSuffCondition_galoisField`
  * Equation (4) (`\label{eq:InvABcondition}`, line 306) & Remark 2
    (`\label{remark:invatiantSuffCondition}`, lines 303–311): `remark_invatiantSuffCondition`,
    `th_invatiantSuffCondition_of_sigmaAffine_mem`
  * Corollary 1 (lines 317–331): `rescaledLinearMap`, `rescaledLinearEquiv`,
    `inv_mul_rescaledLinearEquiv_apply_inv`, `corollary_rescaled_no_nontrivial_invariant`,
    `corollary_rescaled_no_nontrivial_invariant_of_one_lt_finrank`,
    `corollary1_counterexample_finrank_one`
  * Small-cardinality bullets (lines 333–337): `mapsTo_singleton_sigmaAffine_iff`,
    `mapsTo_isFlatOfDim_zero_sigmaAffine_iff`, `affineSubspace_pair_mapsTo_sigmaAffine_iff`

## Formalization Notes

* Corollary 1 (`main.tex:317-323`): the hypothesis $\alpha \in \mathcal{S}(\mathbb{F}_{p^n})$ does
  not guarantee invertibility of $A'(x) = \alpha \beta A(x)$ when $n = 1$, because $0$ lies in
  $\mathcal{S}(\mathbb{F}_p)$ vacuously (`corollary1_counterexample_finrank_one` on `ZMod 2`).
  See `README.md#formalization-notes` and the sharp repairs
  `corollary_rescaled_no_nontrivial_invariant` ($\alpha \neq 0$) and
  `corollary_rescaled_no_nontrivial_invariant_of_one_lt_finrank` ($n > 1$).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2206_14980

/-! ### 1. The Proper-Subfield Complement $\mathcal{S}(\mathbb{F}_{p^n})$ -/

section ProperSubfieldCompl

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]

/-- The set
$\mathcal{S}(F) = \{x \in F : \forall k \mid n,\ k < n \implies x \notin \mathbb{F}_{p^k}\}$
of elements of $F$ lying outside every proper subfield of $F$, where $n = [F : \mathbb{F}_p]$. -/
def properSubfieldCompl : Set F :=
  {x : F | ∀ k, k ∣ Module.finrank (ZMod p) F → k < Module.finrank (ZMod p) F →
    x ∉ IntermediateField.frobeniusPow (ZMod p) F k}

/-- Definitional unfolding of `properSubfieldCompl`. -/
theorem properSubfieldCompl_def :
    properSubfieldCompl p F =
      {x : F | ∀ k, k ∣ Module.finrank (ZMod p) F → k < Module.finrank (ZMod p) F →
        x ∉ IntermediateField.frobeniusPow (ZMod p) F k} := by rfl

variable {p F}

/-- Membership in `properSubfieldCompl p F`. -/
@[simp, grind =]
theorem mem_properSubfieldCompl_iff {x : F} :
    x ∈ properSubfieldCompl p F ↔
      ∀ k, k ∣ Module.finrank (ZMod p) F → k < Module.finrank (ZMod p) F →
        x ∉ IntermediateField.frobeniusPow (ZMod p) F k := by rfl

private def subfieldToIntermediateField (K : Subfield F) : IntermediateField (ZMod p) F where
  toSubalgebra :=
    { K.toSubring with
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← ZMod.natCast_zmod_val c,
          Nat.cast_smul_eq_nsmul (ZMod p) c.val (1 : F), nsmul_one]
        exact natCast_mem K c.val }
  inv_mem' _ hx := K.inv_mem hx

private lemma subfieldToIntermediateField_eq_top_iff (K : Subfield F) :
    subfieldToIntermediateField (p := p) K = ⊤ ↔ K = ⊤ := by
  refine ⟨fun h ↦ SetLike.ext fun x ↦ ?_, fun h ↦ SetLike.ext fun x ↦ ?_⟩
  · have hx : x ∈ (subfieldToIntermediateField (p := p) K) := h ▸ trivial
    change x ∈ K at hx
    simpa [Subfield.mem_top] using hx
  · change x ∈ K ↔ _; simp [h]

/-- An element $x \in F$ belongs to $\mathcal{S}(F)$ iff $x$ lies in no proper intermediate field
$E \neq \top$ of $F / \mathbb{F}_p$. -/
theorem mem_properSubfieldCompl_iff_forall_intermediateField [Finite F] {x : F} :
    x ∈ properSubfieldCompl p F ↔
      ∀ E : IntermediateField (ZMod p) F, E ≠ ⊤ → x ∉ E := by
  rw [mem_properSubfieldCompl_iff]
  refine ⟨fun hx E hE hxE ↦ ?_, fun hx k hkd hklt hxk ↦ ?_⟩
  · set k := Module.finrank (ZMod p) E
    have hkd : k ∣ Module.finrank (ZMod p) F := Module.finrank_dvd_finrank_right (ZMod p) E F
    have hkle : k ≤ Module.finrank (ZMod p) F := Submodule.finrank_le E.toSubmodule
    have hkne : k ≠ Module.finrank (ZMod p) F := fun heq ↦ hE
      ((IntermediateField.eq_iff_finrank_eq E ⊤).mpr (by rwa [IntermediateField.finrank_top']))
    apply hx k hkd (lt_of_le_of_ne hkle hkne)
    rwa [IntermediateField.frobeniusPow_finrank]
  · refine hx (IntermediateField.frobeniusPow (ZMod p) F k) (fun htop ↦ ?_) hxk
    have hfin := congrArg (fun E : IntermediateField (ZMod p) F ↦ Module.finrank (ZMod p) E) htop
    rw [IntermediateField.finrank_frobeniusPow_of_dvd hkd, IntermediateField.finrank_top'] at hfin
    omega

/-- An element $x \in F$ belongs to $\mathcal{S}(F)$ iff $x$ lies in no proper subfield
$K \neq \top$ of $F$. -/
theorem mem_properSubfieldCompl_iff_forall_subfield [Finite F] {x : F} :
    x ∈ properSubfieldCompl p F ↔ ∀ K : Subfield F, K ≠ ⊤ → x ∉ K := by
  rw [mem_properSubfieldCompl_iff_forall_intermediateField]
  refine ⟨fun hx K hK hxK ↦ ?_, fun hx E hE hxE ↦ ?_⟩
  · exact hx (subfieldToIntermediateField (p := p) K)
      ((subfieldToIntermediateField_eq_top_iff K).not.mpr hK) hxK
  · exact hx E.toSubfield (fun htop ↦ hE (SetLike.ext fun y ↦ SetLike.ext_iff.mp htop y)) hxE

/-- **Remark 3 (`main.tex:312-314`)**: $x \in \mathcal{S}(F)$ if and only if $x^{p^k} \neq x$ for
every proper divisor $k \mid [F : \mathbb{F}_p]$ with $k < [F : \mathbb{F}_p]$. -/
theorem mem_properSubfieldCompl_iff_pow_ne_self {x : F} :
    x ∈ properSubfieldCompl p F ↔
      ∀ k, k ∣ Module.finrank (ZMod p) F → k < Module.finrank (ZMod p) F → x ^ (p ^ k) ≠ x := by
  rw [mem_properSubfieldCompl_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- If $c \in F$ lies in every subfield of $F$, then translating by $c$ preserves membership in
$\mathcal{S}(F)$. -/
theorem add_mem_properSubfieldCompl_iff_of_forall_subfield_mem [Finite F] {c x : F}
    (hc : ∀ K : Subfield F, c ∈ K) :
    x + c ∈ properSubfieldCompl p F ↔ x ∈ properSubfieldCompl p F := by
  simp only [mem_properSubfieldCompl_iff_forall_subfield]
  refine forall_congr' fun K ↦ imp_congr_right fun _ ↦ not_congr ?_
  exact ⟨fun h ↦ by simpa using K.sub_mem h (hc K), fun h ↦ K.add_mem h (hc K)⟩

/-- Translating by any element of $\mathbb{F}_p$ preserves membership in $\mathcal{S}(F)$. -/
theorem add_algebraMap_mem_properSubfieldCompl_iff [Finite F] (c : ZMod p) {x : F} :
    x + algebraMap (ZMod p) F c ∈ properSubfieldCompl p F ↔ x ∈ properSubfieldCompl p F :=
  add_mem_properSubfieldCompl_iff_of_forall_subfield_mem fun K ↦
    (subfieldToIntermediateField (p := p) K).algebraMap_mem c

/-- Translating by $1$ preserves membership in $\mathcal{S}(F)$:
$x + 1 \in \mathcal{S}(F) \iff x \in \mathcal{S}(F)$. -/
theorem add_one_mem_properSubfieldCompl_iff [Finite F] {x : F} :
    x + 1 ∈ properSubfieldCompl p F ↔ x ∈ properSubfieldCompl p F :=
  add_mem_properSubfieldCompl_iff_of_forall_subfield_mem fun K ↦ K.one_mem

/-- When $[F : \mathbb{F}_p] > 1$, no element of the prime subfield $\mathbb{F}_p$ belongs to
$\mathcal{S}(F)$. -/
theorem algebraMap_not_mem_properSubfieldCompl_of_one_lt_finrank [Finite F]
    (hn : 1 < Module.finrank (ZMod p) F) (c : ZMod p) :
    algebraMap (ZMod p) F c ∉ properSubfieldCompl p F := by
  rw [mem_properSubfieldCompl_iff_forall_intermediateField]
  intro hall
  have hbot_ne : (⊥ : IntermediateField (ZMod p) F) ≠ ⊤ := by
    intro h
    have hfin := congrArg (fun E : IntermediateField (ZMod p) F ↦ Module.finrank (ZMod p) E) h
    rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at hfin
    omega
  exact hall ⊥ hbot_ne ((⊥ : IntermediateField (ZMod p) F).algebraMap_mem c)

/-- When $[F : \mathbb{F}_p] > 1$, every element of $\mathcal{S}(F)$ is nonzero. -/
theorem ne_zero_of_mem_properSubfieldCompl [Finite F] (hn : 1 < Module.finrank (ZMod p) F) {x : F}
    (hx : x ∈ properSubfieldCompl p F) :
    x ≠ 0 := by
  rintro rfl
  have h0 := algebraMap_not_mem_properSubfieldCompl_of_one_lt_finrank (p := p) hn 0
  rw [map_zero] at h0
  exact h0 hx

/-- When $[F : \mathbb{F}_p] > 1$, $-1 \notin \mathcal{S}(F)$. -/
theorem neg_one_not_mem_properSubfieldCompl_of_one_lt_finrank [Finite F]
    (hn : 1 < Module.finrank (ZMod p) F) :
    (-1 : F) ∉ properSubfieldCompl p F := by
  have h := algebraMap_not_mem_properSubfieldCompl_of_one_lt_finrank (p := p) hn (-1)
  rwa [map_neg, map_one] at h

/-- Every generator of the cyclic multiplicative group $F^\times$ belongs to $\mathcal{S}(F)$. -/
theorem units_generator_mem_properSubfieldCompl [Finite F] {g : Fˣ}
    (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    (g : F) ∈ properSubfieldCompl p F := by
  rw [mem_properSubfieldCompl_iff_forall_subfield]
  intro K hK hgK
  apply hK
  ext x
  simp only [Subfield.mem_top, iff_true]
  by_cases hx0 : x = 0
  · subst hx0
    exact K.zero_mem
  · rcases Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx0)) with ⟨m, hm⟩
    have hval := congrArg (fun u : Fˣ ↦ (u : F)) hm
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] at hval
    rw [← hval]
    exact K.zpow_mem hgK m

variable (p F) in
/-- `main.tex:284`: the proper-subfield complement $\mathcal{S}(F)$ is always nonempty for every
finite field $F$. -/
theorem properSubfieldCompl_nonempty [Finite F] : (properSubfieldCompl p F).Nonempty := by
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  exact ⟨(g : F), units_generator_mem_properSubfieldCompl hg⟩

end ProperSubfieldCompl

/-! ### 2. Sufficient Condition for No Nontrivial Invariant Subspaces & Rescaling Corollary -/

section SufficientCondition

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

private lemma mapsTo_iff_image_eq {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Injective f) {S : Set α} :
    Set.MapsTo f S S ↔ f '' S = S := by
  let _ := Fintype.ofFinite α
  classical
  refine ⟨fun h ↦ ?_, fun h x hx ↦ h ▸ ⟨x, hx, rfl⟩⟩
  have hfin : (Set.toFinite (f '' S)).toFinset = (Set.toFinite S).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact h.image_subset hx
    · rw [Set.Finite.card_toFinset, Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, Nat.card_image_of_injective hf S]
  ext x
  have hmem := Finset.ext_iff.mp hfin x
  simpa only [Set.Finite.mem_toFinset] using hmem

/-- **Theorem 3 (`\label{th:invatiantSuffCondition}`, `main.tex:285-302`)**: if
$A : F \simeq_{\mathbb{F}_p} F$ is an invertible $\mathbb{F}_p$-linear transformation,
$b \in F^\times$, and $b^{-1} A(b^{-1}) \in \mathcal{S}(F)$, then $\sigma_{A,b}$ has no invariant
affine $\mathbb{F}_p$-subspace `U : AffineSubspace (ZMod p) F` with $2 < |U| < |F|$. -/
theorem th_invatiantSuffCondition [Finite F] (A : F ≃ₗ[ZMod p] F) {b : F} (hb : b ≠ 0)
    (hcond : b⁻¹ * A b⁻¹ ∈ properSubfieldCompl p F)
    {U : AffineSubspace (ZMod p) F} (hgt : 2 < Nat.card U) (hlt : Nat.card U < Nat.card F) :
    ¬ Set.MapsTo (sigmaAffine A b) (U : Set F) (U : Set F) := by
  intro hinv
  have himg_eq : sigmaAffine A b '' (U : Set F) = (U : Set F) :=
    (mapsTo_iff_image_eq (sigmaAffine_injective A b)).mp hinv
  have hsigmaU : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F) := by
    have h1 : ∃ V : AffineSubspace (ZMod p) F,
        (V : Set F) = b +ᵥ (A '' (sigmaInv '' (U : Set F))) :=
      ⟨U, by rw [← image_sigmaAffine, himg_eq]⟩
    exact (exists_affineSubspace_image_linearEquiv_iff A _).mp
      ((exists_affineSubspace_vaddSet_iff b _).mp h1)
  rcases (th_stableSubspaces_subfield U hgt).mp hsigmaU with ⟨K, q₁, hq₁0, hU_eq⟩
  set q : F := q₁⁻¹
  have hq0 : q ≠ 0 := inv_ne_zero hq₁0
  have hU_scale : (U : Set F) = q⁻¹ • (K : Set F) := by
    simpa [q] using hU_eq
  have hsigma_scale : sigmaInv '' (U : Set F) = q • (K : Set F) := by
    rw [hU_scale, image_sigmaInv_smul_set, inv_inv, image_sigmaInv_subfield]
  have hinvK : ∀ x ∈ K, q * b + q * A (q * x) ∈ K := by
    intro x hx
    have hmemU : b + A (q * x) ∈ (U : Set F) := by
      rw [← himg_eq, image_sigmaAffine, hsigma_scale, Set.mem_vadd_set]
      refine ⟨A (q * x), ⟨q * x, ⟨x, hx, smul_eq_mul _ _⟩, rfl⟩, ?_⟩
      rw [vadd_eq_add, add_comm]
    rw [hU_scale, Set.mem_smul_set] at hmemU
    rcases hmemU with ⟨y, hy, hy_eq⟩
    have hmul : y = q * (b + A (q * x)) := by
      calc
        y = q * (q⁻¹ * y) := (mul_inv_cancel_left₀ hq0 y).symm
        _ = q * (b + A (q * x)) := by
          rw [smul_eq_mul] at hy_eq
          rw [hy_eq]
    rwa [hmul, mul_add] at hy
  have hu_mem : q * b ∈ K := by simpa using hinvK 0 K.zero_mem
  set u : F := q * b
  have hu0 : u ≠ 0 := mul_ne_zero hq0 hb
  have hqu : q * u⁻¹ = b⁻¹ := by
    dsimp only [u]
    rw [mul_inv_rev, mul_comm b⁻¹ q⁻¹, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  have hstep : u + q * A b⁻¹ ∈ K := hqu ▸ hinvK u⁻¹ (K.inv_mem hu_mem)
  have hqA_mem : q * A b⁻¹ ∈ K := by simpa [add_sub_cancel_left] using K.sub_mem hstep hu_mem
  have hq_eq : q = u * b⁻¹ := by dsimp only [u]; rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
  have hbA_mem : b⁻¹ * A b⁻¹ ∈ K := by
    have h := K.mul_mem (K.inv_mem hu_mem) hqA_mem
    rwa [hq_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at h
  have hK_top : K = ⊤ := by
    by_contra hK_ne
    exact (mem_properSubfieldCompl_iff_forall_subfield.mp hcond) K hK_ne hbA_mem
  have hcardU : Nat.card U = Nat.card F := by
    change Nat.card ↥(U : Set F) = Nat.card F
    rw [hU_scale, natCard_smul_set_of_ne_zero (inv_ne_zero hq0), hK_top]
    simp
  omega

variable (p) in
/-- Specialization of `th_invatiantSuffCondition` to `GaloisField p n`. -/
theorem th_invatiantSuffCondition_galoisField {n : ℕ}
    (A : GaloisField p n ≃ₗ[ZMod p] GaloisField p n) {b : GaloisField p n} (hb : b ≠ 0)
    (hcond : b⁻¹ * A b⁻¹ ∈ properSubfieldCompl p (GaloisField p n))
    {U : AffineSubspace (ZMod p) (GaloisField p n)} (hgt : 2 < Nat.card U)
    (hlt : Nat.card U < Nat.card (GaloisField p n)) :
    ¬ Set.MapsTo (sigmaAffine A b) (U : Set (GaloisField p n)) (U : Set (GaloisField p n)) :=
  th_invatiantSuffCondition A hb hcond hgt hlt

/-- **Remark 2 (`\label{remark:invatiantSuffCondition}`, `main.tex:303-311`)**:
$b^{-1} A(b^{-1}) \in \mathcal{S}(F) \iff b^{-1} \sigma_{A,b}(b) \in \mathcal{S}(F)$. -/
theorem remark_invatiantSuffCondition [Finite F] (A : F ≃ₗ[ZMod p] F) {b : F} (hb : b ≠ 0) :
    b⁻¹ * A b⁻¹ ∈ properSubfieldCompl p F ↔
      b⁻¹ * sigmaAffine A b b ∈ properSubfieldCompl p F := by
  have heq : b⁻¹ * sigmaAffine A b b = b⁻¹ * A b⁻¹ + 1 := by
    rw [sigmaAffine_apply, mul_add, inv_mul_cancel₀ hb]
  rw [heq, add_one_mem_properSubfieldCompl_iff]

/-- Reformulation of `th_invatiantSuffCondition` under $b^{-1} \sigma_{A,b}(b) \in \mathcal{S}(F)$.
-/
theorem th_invatiantSuffCondition_of_sigmaAffine_mem [Finite F] (A : F ≃ₗ[ZMod p] F) {b : F}
    (hb : b ≠ 0) (hcond : b⁻¹ * sigmaAffine A b b ∈ properSubfieldCompl p F)
    {U : AffineSubspace (ZMod p) F} (hgt : 2 < Nat.card U) (hlt : Nat.card U < Nat.card F) :
    ¬ Set.MapsTo (sigmaAffine A b) (U : Set F) (U : Set F) :=
  th_invatiantSuffCondition A hb ((remark_invatiantSuffCondition A hb).mpr hcond) hgt hlt

/-- The rescaled $\mathbb{F}_p$-linear map $A'(x) = \alpha (b^{-1} A(b^{-1}))^{-1} A(x)$
from Corollary 1 (`main.tex:320`). -/
def rescaledLinearMap (A : F ≃ₗ[ZMod p] F) (b α : F) : F →ₗ[ZMod p] F :=
  (LinearMap.mulLeft (ZMod p) (α * (b⁻¹ * A b⁻¹)⁻¹)).comp A.toLinearMap

/-- Definitional unfolding of `rescaledLinearMap`. -/
theorem rescaledLinearMap_def (A : F ≃ₗ[ZMod p] F) (b α : F) :
    rescaledLinearMap A b α =
      (LinearMap.mulLeft (ZMod p) (α * (b⁻¹ * A b⁻¹)⁻¹)).comp A.toLinearMap := by rfl

/-- Pointwise evaluation of `rescaledLinearMap`. -/
@[simp, grind =]
theorem rescaledLinearMap_apply (A : F ≃ₗ[ZMod p] F) (b α x : F) :
    rescaledLinearMap A b α x = α * (b⁻¹ * A b⁻¹)⁻¹ * A x := by rfl

/-- Algebraic cancellation $b^{-1} A'(b^{-1}) = \alpha$ for `rescaledLinearMap` whenever $b \neq 0$.
-/
theorem inv_mul_rescaledLinearMap_apply_inv (A : F ≃ₗ[ZMod p] F) {b : F} (hb : b ≠ 0) (α : F) :
    b⁻¹ * rescaledLinearMap A b α b⁻¹ = α := by
  have hAb : A b⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hb (A.injective (by rw [h, map_zero]))
  have hprod : b⁻¹ * A b⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hAb
  rw [rescaledLinearMap_apply]
  calc
    b⁻¹ * (α * (b⁻¹ * A b⁻¹)⁻¹ * A b⁻¹)
        = α * ((b⁻¹ * A b⁻¹)⁻¹ * (b⁻¹ * A b⁻¹)) := by ring
    _ = α := by rw [inv_mul_cancel₀ hprod, mul_one]

/-- For $b \neq 0$ and $\alpha \neq 0$, the rescaled transformation
$A'(x) = \alpha (b^{-1} A(b^{-1}))^{-1} A(x)$ is an invertible $\mathbb{F}_p$-linear
transformation $F \simeq_{\mathbb{F}_p} F$. -/
def rescaledLinearEquiv (A : F ≃ₗ[ZMod p] F) {b α : F} (hb : b ≠ 0) (hα0 : α ≠ 0) :
    F ≃ₗ[ZMod p] F :=
  have hAb : A b⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hb (A.injective (by rw [h, map_zero]))
  have hc : α * (b⁻¹ * A b⁻¹)⁻¹ ≠ 0 :=
    mul_ne_zero hα0 (inv_ne_zero (mul_ne_zero (inv_ne_zero hb) hAb))
  A.trans
    { toLinearMap := LinearMap.mulLeft (ZMod p) (α * (b⁻¹ * A b⁻¹)⁻¹)
      invFun := fun y ↦ (α * (b⁻¹ * A b⁻¹)⁻¹)⁻¹ * y
      left_inv := fun x ↦ inv_mul_cancel_left₀ hc x
      right_inv := fun y ↦ mul_inv_cancel_left₀ hc y }

/-- Pointwise evaluation of `rescaledLinearEquiv`. -/
@[simp, grind =]
theorem rescaledLinearEquiv_apply (A : F ≃ₗ[ZMod p] F) {b α : F} (hb : b ≠ 0) (hα0 : α ≠ 0)
    (x : F) :
    rescaledLinearEquiv A hb hα0 x = α * (b⁻¹ * A b⁻¹)⁻¹ * A x := by rfl

/-- For $A' = \mathrm{rescaledLinearEquiv}\ A\ hb\ h\alpha_0$, $b^{-1} A'(b^{-1}) = \alpha$. -/
theorem inv_mul_rescaledLinearEquiv_apply_inv (A : F ≃ₗ[ZMod p] F) {b α : F}
    (hb : b ≠ 0) (hα0 : α ≠ 0) :
    b⁻¹ * rescaledLinearEquiv A hb hα0 b⁻¹ = α :=
  inv_mul_rescaledLinearMap_apply_inv A hb α

/-- **Corollary 1 (`main.tex:317-323`, sharp repair for $\alpha \neq 0$)**: rescaling any
invertible $\mathbb{F}_p$-linear transformation $A$ by $\alpha (b^{-1} A(b^{-1}))^{-1}$ with
$b \neq 0$, $\alpha \neq 0$, and $\alpha \in \mathcal{S}(F)$ produces an invertible linear
transformation $A'$ such that $\sigma_{A', b}$ has no nontrivial invariant affine subspaces
($2 < |U| < |F|$). -/
theorem corollary_rescaled_no_nontrivial_invariant [Finite F] (A : F ≃ₗ[ZMod p] F) {b α : F}
    (hb : b ≠ 0) (hα0 : α ≠ 0) (hα : α ∈ properSubfieldCompl p F)
    {U : AffineSubspace (ZMod p) F} (hgt : 2 < Nat.card U) (hlt : Nat.card U < Nat.card F) :
    ¬ Set.MapsTo (sigmaAffine (rescaledLinearEquiv A hb hα0) b) (U : Set F) (U : Set F) := by
  refine th_invatiantSuffCondition (rescaledLinearEquiv A hb hα0) hb ?_ hgt hlt
  rwa [inv_mul_rescaledLinearEquiv_apply_inv]

/-- **Corollary 1 (`main.tex:317-323`, sharp repair for $[F : \mathbb{F}_p] > 1$)**: when
$[F : \mathbb{F}_p] > 1$, every $\alpha \in \mathcal{S}(F)$ is automatically nonzero, so $A'$
is invertible and satisfies Theorem 3. -/
theorem corollary_rescaled_no_nontrivial_invariant_of_one_lt_finrank [Finite F]
    (A : F ≃ₗ[ZMod p] F) (hn : 1 < Module.finrank (ZMod p) F) {b α : F} (hb : b ≠ 0)
    (hα : α ∈ properSubfieldCompl p F) {U : AffineSubspace (ZMod p) F}
    (hgt : 2 < Nat.card U) (hlt : Nat.card U < Nat.card F) :
    ¬ Set.MapsTo
      (sigmaAffine (rescaledLinearEquiv A hb (ne_zero_of_mem_properSubfieldCompl hn hα)) b)
      (U : Set F) (U : Set F) :=
  corollary_rescaled_no_nontrivial_invariant A hb
    (ne_zero_of_mem_properSubfieldCompl hn hα) hα hgt hlt

/-- **Corollary 1 (`main.tex:317-323`, Case-1 counterexample)**: when $[F : \mathbb{F}_p] = 1$,
$\mathcal{S}(F)$ contains $0$ vacuously, so the choice $\alpha = 0 \in \mathcal{S}(F)$ renders the
rescaled transformation $A'(x) = \alpha (b^{-1} A(b^{-1}))^{-1} A(x)$ identically zero and hence
non-invertible (here on `ZMod 2` with $b = 1$ and $A = \mathrm{id}$). -/
theorem corollary1_counterexample_finrank_one :
    let A : ZMod 2 ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.refl (ZMod 2) (ZMod 2)
    let b : ZMod 2 := 1
    let α : ZMod 2 := 0
    Module.finrank (ZMod 2) (ZMod 2) = 1 ∧
      b ≠ 0 ∧
      α ∈ properSubfieldCompl 2 (ZMod 2) ∧
      rescaledLinearMap A b α = 0 ∧
      ¬ Function.Bijective (rescaledLinearMap A b α) := by
  have hfin : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  refine ⟨hfin, one_ne_zero, ?_, ?_, ?_⟩
  · rw [mem_properSubfieldCompl_iff, hfin]
    intro k hkd hklt
    have hk1 : k = 1 := Nat.eq_one_of_dvd_one hkd
    omega
  · apply LinearMap.ext
    intro x
    simp
  · intro hbij
    have h01 : rescaledLinearMap (LinearEquiv.refl (ZMod 2) (ZMod 2)) 1 0 0 =
        rescaledLinearMap (LinearEquiv.refl (ZMod 2) (ZMod 2)) 1 0 1 := by
      simp
    exact zero_ne_one (hbij.injective h01)

end SufficientCondition

/-! ### 3. Small-Cardinality Invariant Affine Subspace Criteria ($1 \le |U| \le 2$) -/

section SmallCardinalityCriteria

/-- First bullet (`main.tex:335`): a $0$-dimensional affine subspace $\{u\}$ is invariant under
$\sigma_{A,b}$ if and only if $u$ is a fixed point of $\sigma_{A,b}$. -/
theorem mapsTo_singleton_sigmaAffine_iff {K : Type*} [Inv K] [Add K]
    (A : K → K) (b u : K) :
    Set.MapsTo (sigmaAffine A b) ({u} : Set K) ({u} : Set K) ↔ sigmaAffine A b u = u := by
  simp [Set.MapsTo]

/-- Canonical `AffineSubspace` form of the first bullet (`main.tex:335`): a $0$-dimensional flat
$U$ (`U.IsFlatOfDim 0`) is invariant under $\sigma_{A,b}$ iff its unique point is a fixed point
of $\sigma_{A,b}$. -/
theorem mapsTo_isFlatOfDim_zero_sigmaAffine_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (A : F → F) (b : F) {U : AffineSubspace (ZMod p) F}
    (hU : U.IsFlatOfDim 0) :
    Set.MapsTo (sigmaAffine A b) (U : Set F) (U : Set F) ↔
      ∃ u : F, (U : Set F) = {u} ∧ sigmaAffine A b u = u := by
  rcases AffineSubspace.isFlatOfDim_zero_iff_exists_singleton.mp hU with ⟨u, rfl⟩
  have hcoe : (({u} : AffineSubspace (ZMod p) F) : Set F) = {u} := by
    ext x
    simp
  rw [hcoe, mapsTo_singleton_sigmaAffine_iff]
  refine ⟨fun h ↦ ⟨u, rfl, h⟩, ?_⟩
  rintro ⟨v, hv, hfix⟩
  have heq : u = v := Set.mem_singleton_iff.mp (hv ▸ Set.mem_singleton u)
  rwa [heq]

private lemma mapsTo_pair_iff_of_injective {α : Type*} {f : α → α}
    (hf : Function.Injective f) {u v : α} (huv : u ≠ v) :
    Set.MapsTo f ({u, v} : Set α) ({u, v} : Set α) ↔
      (f u = u ∧ f v = v) ∨ (f u = v ∧ f v = u) := by
  simp only [Set.MapsTo, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, ?_⟩
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact False.elim (huv (hf (hu.trans hv.symm)))
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact False.elim (huv (hf (hu.trans hv.symm)))
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨Or.inl hu, Or.inr hv⟩
    · exact ⟨Or.inr hu, Or.inl hv⟩

/-- Second bullet (`main.tex:336`): a two-element subset $\{u, v\} \subseteq F$ ($u \neq v$) is an
invariant affine $\mathbb{F}_p$-subspace of $\sigma_{A,b}$ if and only if $p = 2$ and either
$u, v$ are both fixed points of $\sigma_{A,b}$ or $u = \sigma_{A,b}(v)$ and
$v = \sigma_{A,b}(u)$. -/
theorem affineSubspace_pair_mapsTo_sigmaAffine_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (A : F ≃ₗ[ZMod p] F) (b : F) {u v : F} (huv : u ≠ v) :
    ((∃ U : AffineSubspace (ZMod p) F, (U : Set F) = {u, v}) ∧
        Set.MapsTo (sigmaAffine A b) ({u, v} : Set F) ({u, v} : Set F)) ↔
      (p = 2 ∧
        ((sigmaAffine A b u = u ∧ sigmaAffine A b v = v) ∨
          (sigmaAffine A b u = v ∧ sigmaAffine A b v = u))) := by
  rw [pair_isAffineSubspace_iff_char_two p huv,
    mapsTo_pair_iff_of_injective (sigmaAffine_injective A b) huv]

end SmallCardinalityCriteria

end Papers.arxiv_2206_14980
