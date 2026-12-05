module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2206_09121.Basic

/-!
# Intersections of Linear Ideals (Section 2.1 and Theorem B)

This module formalizes Section 2.1 of `arXiv:2206.09121v1` together with Theorem B from Section 1,
bounding the quadratic homogeneous part and minimal quadratic generator count of an intersection of
linear ideals.

## Main declarations

* `Papers.arxiv_2206_09121.coordBasisEquiv`: linear isomorphism `LinearForms τ K ≃ₗ[K]
  LinearForms σ K` sending coordinate variables to any spanning family of matching cardinality.
* `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_iInf_le`: quadratic part bound
  `dim_K I_2 ≤ r^2` when `⋂_i P_i = 0` and `dim_K P_i ≤ r`.
* `Papers.arxiv_2206_09121.theorem_b`: bound `numHomogeneousGenerators (⨅ s, (P_s)) 2 ≤ r^2`
  for an arbitrary collection of subspaces `(P_s)` of dimension at most `r`.

## Source correspondence

* Section 1, Theorem B (`main.tex:219-220`, proof `main.tex:308-313`): `theorem_b`.
* Section 2.1 (`main.tex:242-304`):
  `finrank_homogeneousPart_two_iInf_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

/-! ### Finite-Dimensionality of Homogeneous Components and Coordinate Basis Construction -/

scoped instance instFiniteDimensionalHomogeneousSubmodule {σ K : Type*} [Field K] [Finite σ]
    (d : ℕ) : FiniteDimensional K ↥(MvPolynomial.homogeneousSubmodule σ K d) := by
  cases nonempty_fintype σ
  let gFun : (σ → Fin (d + 1)) → MvPolynomial σ K := fun g ↦
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).1) (1 : K)
  have hfin : FiniteDimensional K ↥(Submodule.span K (Set.range gFun)) :=
    Module.Finite.span_of_finite K (Set.finite_range gFun)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span K (Set.range gFun)) fun f hf ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [← f.support_sum_monomial_coeff]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hcm : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg : ∑ j ∈ m.support, m j = d := by
    have h1 := hf hcm
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  have hle : ∀ i : σ, m i < d + 1 := by
    intro i
    by_cases hi0 : m i = 0
    · omega
    · have him : i ∈ m.support := Finsupp.mem_support_iff.mpr hi0
      have hsingle : m i ≤ ∑ j ∈ m.support, m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) him
      omega
  let g : σ → Fin (d + 1) := fun i ↦ ⟨m i, hle i⟩
  have hg : gFun g = MvPolynomial.monomial m (1 : K) := by
    dsimp [gFun, g]
    congr 1
    ext i
    simp
  have hmon : MvPolynomial.monomial m (f.coeff m) = f.coeff m • gFun g := by
    rw [hg, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

scoped instance instFiniteDimensionalHomogeneousPart {σ K : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    FiniteDimensional K ↥(homogeneousPart I d) := by
  rw [homogeneousPart_def]
  infer_instance

/-- Build a coordinate linear equivalence `LinearForms τ K ≃ₗ[K] LinearForms σ K` sending each
`varLinearForm K t` to `v t` whenever `v : τ → LinearForms σ K` spans `⊤` and `|τ| = dim S_1`. -/
def coordBasisEquiv {σ τ K : Type*} [Field K] [Finite σ] [Fintype τ]
    (v : τ → ↥(LinearForms σ K))
    (hspan : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v))
    (hcard : Fintype.card τ = Module.finrank K ↥(LinearForms σ K)) :
    ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms σ K) := by
  let L : (τ → K) →ₗ[K] ↥(LinearForms σ K) :=
    { toFun := fun c ↦ ∑ t : τ, c t • v t
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hSurj : Function.Surjective L := by
    intro y
    have hy : y ∈ LinearMap.range L := by
      refine Submodule.span_le.mpr ?_ (hspan trivial)
      rintro _ ⟨t, rfl⟩
      classical
      refine ⟨Pi.single t 1, ?_⟩
      dsimp [L]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'; simp [Pi.single_eq_of_ne ht']
      · simp
    exact hy
  have hrank : Module.finrank K (τ → K) = Module.finrank K ↥(LinearForms σ K) := by
    rw [Module.finrank_pi, hcard]
  let e₀ : (τ → K) ≃ₗ[K] ↥(LinearForms σ K) := LinearEquiv.ofFinrankEq _ _ hrank
  have hInjEndo : Function.Injective (e₀.symm.toLinearMap.comp L) :=
    LinearMap.injective_iff_surjective.mpr (e₀.symm.surjective.comp hSurj)
  have hInj : Function.Injective L := fun x y hxy ↦
    hInjEndo (by simp [LinearMap.comp_apply, hxy])
  exact (coordLinearEquiv τ K).symm.trans (LinearEquiv.ofBijective L ⟨hInj, hSurj⟩)

@[simp]
lemma coordBasisEquiv_varLinearForm {σ τ K : Type*} [Field K] [Finite σ] [Fintype τ]
    (v : τ → ↥(LinearForms σ K))
    (hspan : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v))
    (hcard : Fintype.card τ = Module.finrank K ↥(LinearForms σ K)) (t : τ) :
    coordBasisEquiv v hspan hcard (varLinearForm K t) = v t := by
  classical
  have hcoord :
      (coordLinearEquiv τ K).symm (varLinearForm K t) =
        Pi.single (M := fun _ : τ ↦ K) t 1 := by
    have := (coordLinearEquiv τ K).symm_apply_apply (Pi.single (M := fun _ : τ ↦ K) t 1)
    convert this using 2
    ext1; simp [Pi.single_apply]
  dsimp only [coordBasisEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [hcoord]
  change ∑ s : τ, Pi.single (M := fun _ : τ ↦ K) t (1 : K) s • v s = v t
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · simp

/-- Extend a linearly independent family `w : τ₀ → LinearForms σ K` by a basis of a complementary
subspace `U` to obtain a full coordinate equivalence on `τ₀ ⊕ Fin (finrank U)`. -/
def extendLinearIndependentEquiv {σ τ₀ K : Type*} [Field K] [Finite σ] [Finite τ₀]
    (w : τ₀ → ↥(LinearForms σ K)) (hw : LinearIndependent K w)
    (U : Submodule K ↥(LinearForms σ K))
    (hWU : IsCompl (Submodule.span K (Set.range w)) U) :
    ↥(LinearForms (τ₀ ⊕ Fin (Module.finrank K U)) K) ≃ₗ[K] ↥(LinearForms σ K) := by
  let _ := Fintype.ofFinite τ₀
  let bU := Module.finBasis K U
  let v : τ₀ ⊕ Fin (Module.finrank K U) → ↥(LinearForms σ K) :=
    Sum.elim w fun j ↦ (bU j : ↥(LinearForms σ K))
  have hspan : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v) := by
    rw [← hWU.sup_eq_top]
    refine sup_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨t, rfl⟩; exact ⟨Sum.inl t, rfl⟩
    · intro u hu
      have hu_top : (⟨u, hu⟩ : U) ∈ Submodule.span K (Set.range bU) := by
        rw [bU.span_eq]; trivial
      have hu_map : u ∈ (Submodule.span K (Set.range bU)).map U.subtype := ⟨⟨u, hu⟩, hu_top, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hu_map
      refine Submodule.span_mono ?_ hu_map
      rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩
  have hcard :
      Fintype.card (τ₀ ⊕ Fin (Module.finrank K U)) = Module.finrank K ↥(LinearForms σ K) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range w)) U
    rw [hWU.sup_eq_top, hWU.inf_eq_bot, finrank_bot, add_zero, finrank_top,
      finrank_span_eq_card hw] at hsum
    simp [Fintype.card_sum, ← hsum]
  exact coordBasisEquiv v hspan hcard

@[simp]
lemma extendLinearIndependentEquiv_inl {σ τ₀ K : Type*} [Field K] [Finite σ] [Finite τ₀]
    (w : τ₀ → ↥(LinearForms σ K)) (hw : LinearIndependent K w)
    (U : Submodule K ↥(LinearForms σ K))
    (hWU : IsCompl (Submodule.span K (Set.range w)) U) (t : τ₀) :
    extendLinearIndependentEquiv w hw U hWU (varLinearForm K (Sum.inl t)) = w t := by
  let _ := Fintype.ofFinite τ₀
  dsimp only [extendLinearIndependentEquiv]
  exact coordBasisEquiv_varLinearForm _ _ _ (Sum.inl t)

/-- Cardinality of strictly ordered pairs `{p : Fin n × Fin n // p.1 < p.2}` equals `n.choose 2`. -/
lemma card_lt_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  induction n with
  | zero =>
    have hempty : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ n ih =>
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
        {q : Fin n × Fin n // q.1 < q.2} ⊕ Fin n :=
      { toFun := fun p ↦
          if h : p.1.2 = Fin.last n then
            Sum.inr ⟨p.1.1.1, by have := p.2; rw [h] at this; exact this⟩
          else
            Sum.inl
              ⟨(⟨p.1.1.1, by have := p.2; have := p.1.2.2; omega⟩,
                ⟨p.1.2.1, by
                  have hlt : p.1.2.1 ≠ n := fun hv ↦ h (Fin.ext hv)
                  have := p.1.2.2
                  omega⟩),
                p.2⟩
        invFun := fun s ↦
          match s with
          | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩
        left_inv := fun p ↦ by
          rcases p with ⟨⟨a, b⟩, hab⟩
          by_cases hb : b = Fin.last n
          · subst hb
            simp
          · simp only [hb, ↓reduceDIte]
            ext <;> rfl
        right_inv := fun s ↦ by
          cases s with
          | inl q =>
            have hne : q.1.2.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last q.1.2)
            simp only [hne, ↓reduceDIte]
            exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl rfl))
          | inr i =>
            simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-! ### Section 2.1: Bound on Quadratic Generators -/

lemma eq_single_add_single_of_degree_two_disjoint {τ : Type*}
    {S₁ S₂ : Set τ} (hdisj : Disjoint S₁ S₂) {d : τ →₀ ℕ} (hd : d.degree = 2)
    {x y : τ} (hxS : x ∈ S₁) (hyS : y ∈ S₂) (hdx : d x ≠ 0) (hdy : d y ≠ 0) :
    d = Finsupp.single x 1 + Finsupp.single y 1 := by
  classical
  have hxy : x ≠ y := fun hEq ↦ Set.disjoint_left.mp hdisj hxS (hEq ▸ hyS)
  have hsum : ∑ z ∈ d.support, d z = 2 := by simpa [Finsupp.degree_apply] using hd
  have hx_mem : x ∈ d.support := Finsupp.mem_support_iff.mpr hdx
  have hy_mem : y ∈ d.support := Finsupp.mem_support_iff.mpr hdy
  have hx_pos : 0 < d x := Nat.pos_of_ne_zero hdx
  have hy_pos : 0 < d y := Nat.pos_of_ne_zero hdy
  have hsub : ({x, y} : Finset τ) ⊆ d.support := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_mem
    · rw [Finset.mem_singleton.mp hz']; exact hy_mem
  have hpair : d x + d y ≤ ∑ z ∈ d.support, d z := by
    calc
      d x + d y = ∑ z ∈ ({x, y} : Finset τ), d z := (Finset.sum_pair hxy).symm
      _ ≤ ∑ z ∈ d.support, d z := Finset.sum_le_sum_of_subset hsub
  have hdx1 : d x = 1 := by omega
  have hdy1 : d y = 1 := by omega
  ext z
  by_cases hzx : z = x
  · subst hzx
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hxy, add_zero, hdx1]
  · by_cases hzy : z = y
    · subst hzy
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_same, zero_add,
        hdy1]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy, add_zero]
      by_contra hdz
      have hz_mem : z ∈ d.support := Finsupp.mem_support_iff.mpr hdz
      have hz_pos : 0 < d z := Nat.pos_of_ne_zero hdz
      have hsub3 : insert z ({x, y} : Finset τ) ⊆ d.support :=
        Finset.insert_subset hz_mem hsub
      have hz_not : z ∉ ({x, y} : Finset τ) := by simp [hzx, hzy]
      have htriple : d z + (d x + d y) ≤ ∑ w ∈ d.support, d w := by
        calc
          d z + (d x + d y) = ∑ w ∈ insert z ({x, y} : Finset τ), d w := by
            rw [Finset.sum_insert hz_not, Finset.sum_pair hxy]
          _ ≤ ∑ w ∈ d.support, d w := Finset.sum_le_sum_of_subset hsub3
      omega

private lemma killCoord_idem {τ K : Type*} [CommSemiring K] (S : Set τ)
    (g : MvPolynomial τ K) :
    killCoord S (killCoord S g) = killCoord S g := by
  classical
  have hcomp : (killCoord (K := K) S).comp (killCoord S) = killCoord S := by
    apply MvPolynomial.algHom_ext
    intro idx
    simp only [AlgHom.comp_apply, killCoord_X]
    split_ifs with h <;> simp [killCoord_X, h]
  exact AlgHom.congr_fun hcomp g

private lemma diff_mem_span_products_of_three_blocks {K : Type*} [CommRing K]
    {p nP nR : ℕ}
    {uA uR : MvPolynomial ((Fin p ⊕ Fin nP) ⊕ Fin nR) K}
    (huA2 : uA.IsHomogeneous 2)
    (hkillA : killCoord (Set.range (Sum.inl ∘ Sum.inl)) uA = 0)
    (hfixR :
      killCoord (Set.range (Sum.inl ∘ Sum.inl) ∪ Set.range (Sum.inl ∘ Sum.inr)) uR = uR)
    (hsumP : uA + uR ∈ linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr)))) :
    uA ∈ Submodule.span K
      (Set.range fun ik : Fin p × Fin nP ↦
        (MvPolynomial.X (Sum.inl (Sum.inl ik.1)) *
          MvPolynomial.X (Sum.inl (Sum.inr ik.2)) :
            MvPolynomial ((Fin p ⊕ Fin nP) ⊕ Fin nR) K)) := by
  classical
  let SA : Set ((Fin p ⊕ Fin nP) ⊕ Fin nR) := Set.range (Sum.inl ∘ Sum.inl)
  let SP : Set ((Fin p ⊕ Fin nP) ⊕ Fin nR) := Set.range (Sum.inl ∘ Sum.inr)
  rw [← uA.support_sum_monomial_coeff]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hcd : uA.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hd_deg : d.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]
    exact huA2 hcd
  have hk0 : (killCoord SA uA).coeff d = 0 := by rw [hkillA]; rfl
  rw [coeff_killCoord] at hk0
  obtain ⟨x, hxSA, hdx⟩ : ∃ x ∈ SA, d x ≠ 0 := by
    by_contra hall
    push Not at hall
    split_ifs at hk0
    exact hcd hk0
  have huR0 : uR.coeff d = 0 := by
    rw [← hfixR, coeff_killCoord]
    split_ifs with hall
    · exact (hdx (hall x (Or.inl hxSA))).elim
    · rfl
  have hd_sum : d ∈ (uA + uR).support := by
    rw [MvPolynomial.mem_support_iff]
    have hadd : (uA + uR).coeff d = uA.coeff d + uR.coeff d := rfl
    rw [hadd, huR0, add_zero]
    exact hcd
  obtain ⟨y, hySP, hdy⟩ :=
    (mem_linearIdeal_coordSubspace_iff SP (uA + uR)).mp hsumP d hd_sum
  have hdisj : Disjoint SA SP := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
    cases hk
  have hd_eq := eq_single_add_single_of_degree_two_disjoint hdisj hd_deg hxSA hySP hdx hdy
  rcases hxSA with ⟨i, rfl⟩
  rcases hySP with ⟨k, rfl⟩
  have hmon :
      MvPolynomial.monomial d (uA.coeff d) =
        uA.coeff d •
          (MvPolynomial.X (Sum.inl (Sum.inl i)) * MvPolynomial.X (Sum.inl (Sum.inr k))) := by
    dsimp only [Function.comp_apply] at hd_eq
    rw [hd_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)

private lemma three_block_span_sub {σ K : Type*} [Field K] [Finite σ]
    (A Plast Rest : Submodule K ↥(LinearForms σ K))
    (hAP_inf : A ⊓ Plast = ⊥)
    (hAPR : IsCompl (A ⊔ Plast) Rest)
    (hAH : IsCompl A (Plast ⊔ Rest))
    {q qC qC' : MvPolynomial σ K}
    (hq2 : q.IsHomogeneous 2)
    (hqC_def : qC = liftLinearMap ((Plast ⊔ Rest).projection A hAH.symm) q)
    (hqC'_Rest : qC' ∈ linearSubalgebra Rest)
    (hsumP : (q - qC) + qC' ∈ linearIdeal Plast) :
    q - qC ∈ Submodule.span K
      (Set.range fun ik : Fin (Module.finrank K A) × Fin (Module.finrank K Plast) ↦
        ((Module.finBasis K A ik.1 : ↥(LinearForms σ K)) : MvPolynomial σ K) *
          ((Module.finBasis K Plast ik.2 : ↥(LinearForms σ K)) : MvPolynomial σ K)) := by
  cases nonempty_fintype σ
  let p := Module.finrank K A
  let nP := Module.finrank K Plast
  let nR := Module.finrank K Rest
  let bA := Module.finBasis K A
  let bP := Module.finBasis K Plast
  let bR := Module.finBasis K Rest
  let τ3 := (Fin p ⊕ Fin nP) ⊕ Fin nR
  let v : τ3 → ↥(LinearForms σ K) := fun idx ↦
    match idx with
    | Sum.inl (Sum.inl i) => (bA i : ↥(LinearForms σ K))
    | Sum.inl (Sum.inr k) => (bP k : ↥(LinearForms σ K))
    | Sum.inr t => (bR t : ↥(LinearForms σ K))
  have hspan : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v) := by
    rw [← hAPR.sup_eq_top]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range bA)).map A.subtype := by
        rw [bA.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      refine Submodule.span_mono ?_ hx'
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl (Sum.inl i), rfl⟩
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range bP)).map Plast.subtype := by
        rw [bP.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      refine Submodule.span_mono ?_ hx'
      rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl (Sum.inr k), rfl⟩
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range bR)).map Rest.subtype := by
        rw [bR.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      refine Submodule.span_mono ?_ hx'
      rintro _ ⟨t, rfl⟩; exact ⟨Sum.inr t, rfl⟩
  have hcard : Fintype.card τ3 = Module.finrank K ↥(LinearForms σ K) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ Plast) Rest
    rw [hAPR.sup_eq_top, hAPR.inf_eq_bot, finrank_bot, add_zero, finrank_top] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq A Plast
    rw [hAP_inf, finrank_bot, add_zero] at h2
    simp [τ3, Fintype.card_sum, ← h1, ← h2, p, nP, nR]
  let e3 := coordBasisEquiv v hspan hcard
  let SA : Set τ3 := Set.range (Sum.inl ∘ Sum.inl)
  let SP : Set τ3 := Set.range (Sum.inl ∘ Sum.inr)
  let SR : Set τ3 := Set.range Sum.inr
  let πH := (Plast ⊔ Rest).projection A hAH.symm
  have hπ_kill :
      (liftLinearEquiv e3).symm.toAlgHom.comp
        ((liftLinearMap πH).comp (liftLinearEquiv e3).toAlgHom) = killCoord SA := by
    classical
    apply MvPolynomial.algHom_ext
    intro idx
    change (liftLinearEquiv e3).symm (liftLinearMap πH (liftLinearEquiv e3 (MvPolynomial.X idx))) =
      killCoord SA (MvPolynomial.X idx)
    rw [liftLinearEquiv_apply, liftLinearMap_X, killCoord_X, LinearEquiv.coe_coe]
    dsimp only [e3]
    rw [coordBasisEquiv_varLinearForm]
    cases idx with
    | inl s =>
      cases s with
      | inl i =>
        have hiSA : (Sum.inl (Sum.inl i) : τ3) ∈ SA := ⟨i, rfl⟩
        simp only [hiSA, ↓reduceIte]
        dsimp only [v]
        rw [liftLinearMap_coe_linearForm,
          (Plast ⊔ Rest).projection_apply_of_mem_right hAH.symm (bA i).2,
          Submodule.coe_zero, map_zero]
      | inr k =>
        have hkSA : (Sum.inl (Sum.inr k) : τ3) ∉ SA := by rintro ⟨i, hi⟩; cases hi
        simp only [hkSA, ↓reduceIte]
        dsimp only [v]
        rw [liftLinearMap_coe_linearForm,
          (Plast ⊔ Rest).projection_apply_of_mem_left hAH.symm
            (Submodule.mem_sup_left (bP k).2)]
        have hback :
            (bP k : ↥(LinearForms σ K)) = e3.toLinearMap (varLinearForm K (Sum.inl (Sum.inr k))) :=
          (coordBasisEquiv_varLinearForm v hspan hcard (Sum.inl (Sum.inr k))).symm
        rw [hback, ← liftLinearMap_X e3.toLinearMap, ← liftLinearEquiv_apply]
        exact (liftLinearEquiv e3).symm_apply_apply _
    | inr t =>
      have htSA : (Sum.inr t : τ3) ∉ SA := by rintro ⟨i, hi⟩; cases hi
      simp only [htSA, ↓reduceIte]
      dsimp only [v]
      rw [liftLinearMap_coe_linearForm,
        (Plast ⊔ Rest).projection_apply_of_mem_left hAH.symm
          (Submodule.mem_sup_right (bR t).2)]
      have hback : (bR t : ↥(LinearForms σ K)) = e3.toLinearMap (varLinearForm K (Sum.inr t)) :=
        (coordBasisEquiv_varLinearForm v hspan hcard (Sum.inr t)).symm
      rw [hback, ← liftLinearMap_X e3.toLinearMap, ← liftLinearEquiv_apply]
      exact (liftLinearEquiv e3).symm_apply_apply _
  let uA : MvPolynomial τ3 K := (liftLinearEquiv e3).symm (q - qC)
  let uR : MvPolynomial τ3 K := (liftLinearEquiv e3).symm qC'
  have huA2 : uA.IsHomogeneous 2 := by
    dsimp only [uA]
    rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap e3.symm.toLinearMap
      (hq2.sub (hqC_def ▸ isHomogeneous_liftLinearMap πH hq2))
  have hkillA : killCoord SA uA = 0 := by
    have hqC_symm : (liftLinearEquiv e3).symm qC = killCoord SA ((liftLinearEquiv e3).symm q) := by
      have h1 := AlgHom.congr_fun hπ_kill ((liftLinearEquiv e3).symm q)
      change (liftLinearEquiv e3).symm
        (liftLinearMap πH (liftLinearEquiv e3 ((liftLinearEquiv e3).symm q))) =
          killCoord SA ((liftLinearEquiv e3).symm q) at h1
      rwa [(liftLinearEquiv e3).apply_symm_apply, ← hqC_def] at h1
    dsimp only [uA]
    rw [map_sub, hqC_symm, map_sub, killCoord_idem, sub_self]
  have hRest_map : (coordSubspace K SR).map e3.toLinearMap = Rest := by
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    have hcomp : (e3.toLinearMap ∘ varLinearForm K) '' SR =
        Set.range (fun t : Fin nR ↦ (bR t : ↥(LinearForms σ K))) := by
      ext x
      simp only [SR, Set.mem_image, Set.mem_range, Function.comp_apply, exists_exists_eq_and]
      exact exists_congr fun t ↦ by
        rw [LinearEquiv.coe_coe]; dsimp only [e3]; rw [coordBasisEquiv_varLinearForm]
    rw [hcomp]
    calc
      Submodule.span K (Set.range fun t : Fin nR ↦ (bR t : ↥(LinearForms σ K))) =
          (Submodule.span K (Set.range bR)).map Rest.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = (⊤ : Submodule K Rest).map Rest.subtype := by rw [bR.span_eq]
      _ = Rest := Submodule.map_subtype_top Rest
  have hfixR : killCoord (SA ∪ SP) uR = uR := by
    classical
    have hm_SR : ∀ y ∈ coordSubspace K SR,
        killCoord (SA ∪ SP) (y : MvPolynomial τ3 K) = (y : MvPolynomial τ3 K) := by
      intro y hy
      rw [coordSubspace_def] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨_, ⟨t, rfl⟩, rfl⟩
        have hnot : (Sum.inr t : τ3) ∉ SA ∪ SP := by
          rintro (⟨i, hi⟩ | ⟨k, hk⟩) <;> cases ‹_›
        simp [killCoord_X, hnot]
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [Submodule.coe_add, map_add, hy₁, hy₂]
      | smul c y _ hy => rw [SetLike.val_smul, map_smul, hy]
    have hfix_all : ∀ g ∈ linearSubalgebra Rest,
        killCoord (SA ∪ SP) ((liftLinearEquiv e3).symm g) = (liftLinearEquiv e3).symm g := by
      intro g hg
      rw [linearSubalgebra_def] at hg
      induction hg using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨ℓ, hℓR, rfl⟩
        rw [← hRest_map] at hℓR
        rcases hℓR with ⟨m, hmSR, rfl⟩
        have hm_symm :
            (liftLinearEquiv e3).symm
              ((e3.toLinearMap m : ↥(LinearForms σ K)) : MvPolynomial σ K) =
              (m : MvPolynomial τ3 K) := by
          rw [← liftLinearMap_coe_linearForm e3.toLinearMap m,
            ← liftLinearEquiv_apply, AlgEquiv.symm_apply_apply]
        change killCoord (SA ∪ SP)
          ((liftLinearEquiv e3).symm ((e3.toLinearMap m : ↥(LinearForms σ K)) : MvPolynomial σ K)) =
          (liftLinearEquiv e3).symm ((e3.toLinearMap m : ↥(LinearForms σ K)) : MvPolynomial σ K)
        rw [hm_symm]
        exact hm_SR m hmSR
      | algebraMap c =>
        rw [AlgEquiv.commutes, AlgHom.commutes]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    exact hfix_all qC' hqC'_Rest
  have hPlast_map : (coordSubspace K SP).map e3.toLinearMap = Plast := by
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    have hcomp : (e3.toLinearMap ∘ varLinearForm K) '' SP =
        Set.range (fun k : Fin nP ↦ (bP k : ↥(LinearForms σ K))) := by
      ext x
      simp only [SP, Set.mem_image, Set.mem_range, Function.comp_apply, exists_exists_eq_and]
      exact exists_congr fun k ↦ by
        rw [LinearEquiv.coe_coe]; dsimp only [e3]; rw [coordBasisEquiv_varLinearForm]
    rw [hcomp]
    calc
      Submodule.span K (Set.range fun k : Fin nP ↦ (bP k : ↥(LinearForms σ K))) =
          (Submodule.span K (Set.range bP)).map Plast.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = (⊤ : Submodule K Plast).map Plast.subtype := by rw [bP.span_eq]
      _ = Plast := Submodule.map_subtype_top Plast
  have huAuR_P : uA + uR ∈ linearIdeal (coordSubspace K SP) := by
    rw [← mem_linearIdeal_map_liftLinearEquiv_iff e3, hPlast_map]
    have heq : liftLinearEquiv e3 (uA + uR) = (q - qC) + qC' := by
      rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rwa [heq]
  have huA_span := diff_mem_span_products_of_three_blocks huA2 hkillA hfixR huAuR_P
  have hmap_uA :
      liftLinearEquiv e3 uA ∈
        (Submodule.span K
          (Set.range fun ik : Fin p × Fin nP ↦
            (MvPolynomial.X (Sum.inl (Sum.inl ik.1)) *
              MvPolynomial.X (Sum.inl (Sum.inr ik.2)) : MvPolynomial τ3 K))).map
          (liftLinearEquiv e3).toLinearMap := ⟨uA, huA_span, rfl⟩
  rw [AlgEquiv.apply_symm_apply, Submodule.map_span, ← Set.range_comp] at hmap_uA
  convert hmap_uA using 2
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun ik ↦ ?_
  rw [AlgEquiv.toLinearMap_apply, liftLinearEquiv_apply, map_mul, liftLinearMap_X, liftLinearMap_X,
    LinearEquiv.coe_coe]
  dsimp only [e3]
  rw [coordBasisEquiv_varLinearForm, coordBasisEquiv_varLinearForm]

private lemma exists_adapted_complements_for_step {σ K : Type*} [Field K]
    (A Q Plast : Submodule K ↥(LinearForms σ K))
    (hAQ : A ≤ Q) (hA_Plast : A ⊓ Plast = ⊥) :
    ∃ C Rest K_compl : Submodule K ↥(LinearForms σ K),
      A ⊔ C = Q ∧ A ⊓ C = ⊥ ∧
      IsCompl (A ⊔ Plast) Rest ∧ IsCompl A (Plast ⊔ Rest) ∧
      C ≤ Plast ⊔ Rest ∧
      ∃ C' : Submodule K ↥(LinearForms σ K),
        C' ≤ Rest ∧ C = (Q ⊓ Plast) ⊔ C' ∧ IsCompl C' ((Q ⊓ Plast) ⊔ K_compl) := by
  let B₁ : Submodule K ↥(LinearForms σ K) := Q ⊓ Plast
  have hAB₁ : A ⊓ B₁ = ⊥ := by
    calc
      A ⊓ (Q ⊓ Plast) = (A ⊓ Q) ⊓ Plast := (inf_assoc A Q Plast).symm
      _ = A ⊓ Plast := by rw [inf_eq_left.mpr hAQ]
      _ = ⊥ := hA_Plast
  obtain ⟨C'_sub, hC'_sub⟩ := Submodule.exists_isCompl ((A ⊔ B₁).comap Q.subtype)
  let C' : Submodule K ↥(LinearForms σ K) := C'_sub.map Q.subtype
  have hC'_le_Q : C' ≤ Q := Submodule.map_subtype_le Q C'_sub
  have hAB₁_C'_disj : (A ⊔ B₁) ⊓ C' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxAB₁, ⟨y, hyC', rfl⟩⟩
    have hy0 : y ∈ (⊥ : Submodule K ↥Q) := hC'_sub.inf_eq_bot ▸ ⟨hxAB₁, hyC'⟩
    rw [Submodule.mem_bot] at hy0; simp [hy0]
  have hAB₁C'_eq_Q : (A ⊔ B₁) ⊔ C' = Q := by
    refine le_antisymm (sup_le (sup_le hAQ inf_le_left) hC'_le_Q) fun x hxQ ↦ ?_
    have htop : (⟨x, hxQ⟩ : Q) ∈ ((A ⊔ B₁).comap Q.subtype) ⊔ C'_sub := by
      rw [hC'_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    have hx_eq : x = (u : ↥(LinearForms σ K)) + (v : ↥(LinearForms σ K)) := by
      simpa using (congrArg Subtype.val huv).symm
    rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  let C : Submodule K ↥(LinearForms σ K) := B₁ ⊔ C'
  have hAC_eq_Q : A ⊔ C = Q := (sup_assoc A B₁ C').symm.trans hAB₁C'_eq_Q
  have hAC_inf : A ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxC⟩
    rcases Submodule.mem_sup.mp hxC with ⟨b₁, hb₁, c', hc', rfl⟩
    have hc'_AB₁ : c' ∈ A ⊔ B₁ := by
      simpa using sub_mem (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb₁)
    have hc'0 : c' ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hAB₁_C'_disj ▸ ⟨hc'_AB₁, hc'⟩
    rw [Submodule.mem_bot] at hc'0; subst hc'0; rw [add_zero] at hxA ⊢
    exact hAB₁ ▸ ⟨hxA, hb₁⟩
  obtain ⟨B₂_sub, hB₂_sub⟩ := Submodule.exists_isCompl (B₁.comap Plast.subtype)
  let B₂ : Submodule K ↥(LinearForms σ K) := B₂_sub.map Plast.subtype
  have hB₁B₂_sup : B₁ ⊔ B₂ = Plast := by
    refine le_antisymm (sup_le inf_le_right (Submodule.map_subtype_le Plast B₂_sub)) fun x hxP ↦ ?_
    have htop : (⟨x, hxP⟩ : Plast) ∈ (B₁.comap Plast.subtype) ⊔ B₂_sub := by
      rw [hB₂_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    have hx_eq : x = (u : ↥(LinearForms σ K)) + (v : ↥(LinearForms σ K)) := by
      simpa using (congrArg Subtype.val huv).symm
    rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  have hQ_B₂_inf : Q ⊓ B₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxQ, ⟨y, hyB₂, rfl⟩⟩
    have hy0 : y ∈ (⊥ : Submodule K ↥Plast) := hB₂_sub.inf_eq_bot ▸ ⟨⟨hxQ, y.2⟩, hyB₂⟩
    rw [Submodule.mem_bot] at hy0; simp [hy0]
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Q ⊔ B₂)
  let Rest : Submodule K ↥(LinearForms σ K) := C' ⊔ D
  have hAPR_inf : (A ⊔ Plast) ⊓ Rest = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxAP, hxR⟩
    rcases Submodule.mem_sup.mp hxAP with ⟨a, ha, pl, hpl, rfl⟩
    rw [← hB₁B₂_sup] at hpl
    rcases Submodule.mem_sup.mp hpl with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Submodule.mem_sup.mp hxR with ⟨c', hc', d, hd, hEq⟩
    have hd_in : d ∈ (Q ⊔ B₂) ⊓ D := by
      refine ⟨?_, hd⟩
      have hd_eq : d = ((a + b₁) - c') + b₂ := by
        calc
          d = (c' + d) - c' := by abel
          _ = (a + (b₁ + b₂)) - c' := by rw [hEq]
          _ = ((a + b₁) - c') + b₂ := by abel
      rw [hd_eq]
      exact Submodule.add_mem_sup
        (sub_mem (add_mem (hAQ ha) hb₁.1) (hC'_le_Q hc')) hb₂
    have hd0 : d ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hD.inf_eq_bot ▸ hd_in
    rw [Submodule.mem_bot] at hd0; subst hd0; rw [add_zero] at hEq
    have hb₂_in : b₂ ∈ Q ⊓ B₂ := by
      refine ⟨?_, hb₂⟩
      have hb₂_eq : b₂ = c' - (a + b₁) := by
        calc
          b₂ = (a + (b₁ + b₂)) - (a + b₁) := by abel
          _ = c' - (a + b₁) := by rw [← hEq]
      rw [hb₂_eq]; exact sub_mem (hC'_le_Q hc') (add_mem (hAQ ha) hb₁.1)
    have hb₂0 : b₂ ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hQ_B₂_inf ▸ hb₂_in
    rw [Submodule.mem_bot] at hb₂0; subst hb₂0; rw [add_zero] at hEq ⊢
    have hc'0 : c' ∈ (⊥ : Submodule K ↥(LinearForms σ K)) :=
      hAB₁_C'_disj ▸ ⟨hEq ▸ Submodule.add_mem_sup ha hb₁, hc'⟩
    rw [Submodule.mem_bot] at hc'0; rw [← hEq, hc'0]; exact Submodule.zero_mem _
  have hAPR_sup : (A ⊔ Plast) ⊔ Rest = ⊤ := by
    calc
      (A ⊔ Plast) ⊔ (C' ⊔ D) = (A ⊔ (B₁ ⊔ B₂)) ⊔ (C' ⊔ D) := by rw [hB₁B₂_sup]
      _ = (((A ⊔ B₁) ⊔ C') ⊔ B₂) ⊔ D := by ac_rfl
      _ = (Q ⊔ B₂) ⊔ D := by rw [hAB₁C'_eq_Q]
      _ = ⊤ := hD.sup_eq_top
  have hIsCompl_APR : IsCompl (A ⊔ Plast) Rest :=
    ⟨disjoint_iff.mpr hAPR_inf, codisjoint_iff.mpr hAPR_sup⟩
  have hAH_inf : A ⊓ (Plast ⊔ Rest) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxH⟩
    rcases Submodule.mem_sup.mp hxH with ⟨pl, hpl, rst, hrst, rfl⟩
    have hrst_in : rst ∈ (A ⊔ Plast) ⊓ Rest :=
      ⟨by simpa using sub_mem (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hpl), hrst⟩
    have hrst0 : rst ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hAPR_inf ▸ hrst_in
    rw [Submodule.mem_bot] at hrst0; subst hrst0; rw [add_zero] at hxA ⊢
    exact hA_Plast ▸ ⟨hxA, hpl⟩
  have hIsCompl_AH : IsCompl A (Plast ⊔ Rest) :=
    ⟨disjoint_iff.mpr hAH_inf, codisjoint_iff.mpr ((sup_assoc A Plast Rest).symm.trans hAPR_sup)⟩
  have hCH : C ≤ Plast ⊔ Rest :=
    sup_le (le_sup_of_le_left (by rw [← hB₁B₂_sup]; exact le_sup_left))
      (le_sup_of_le_right le_sup_left)
  have hB₁C'_inf : B₁ ⊓ C' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right C' le_sup_right).trans (eq_bot_iff.mp hAB₁_C'_disj))
  obtain ⟨K_compl, hK_compl⟩ := Submodule.exists_isCompl C
  have hC'_BK_inf : C' ⊓ (B₁ ⊔ K_compl) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxC', hxBK⟩
    rcases Submodule.mem_sup.mp hxBK with ⟨b₁, hb₁, k, hk, rfl⟩
    have hk_in : k ∈ C ⊓ K_compl :=
      ⟨by simpa using sub_mem (Submodule.mem_sup_right hxC') (Submodule.mem_sup_left hb₁), hk⟩
    have hk0 : k ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hK_compl.inf_eq_bot ▸ hk_in
    rw [Submodule.mem_bot] at hk0; subst hk0; rw [add_zero] at hxC' ⊢
    exact hB₁C'_inf ▸ ⟨hb₁, hxC'⟩
  have hIsCompl_C' : IsCompl C' (B₁ ⊔ K_compl) :=
    ⟨disjoint_iff.mpr hC'_BK_inf,
      codisjoint_iff.mpr (by
        calc
          C' ⊔ (B₁ ⊔ K_compl) = (B₁ ⊔ C') ⊔ K_compl := by ac_rfl
          _ = ⊤ := hK_compl.sup_eq_top)⟩
  exact ⟨C, Rest, K_compl, hAC_eq_Q, hAC_inf, hIsCompl_APR, hIsCompl_AH, hCH, C', le_sup_left,
    rfl, hIsCompl_C'⟩

/-- For any finite collection `P : ι → Submodule K ↥(LinearForms σ K)` with `dim_K (P i) ≤ r` and
`⨅ i, P i = ⊥`, the quadratic component `I_2` of `I = ⨅ i, (P_i)` has dimension at most `r^2`. -/
private lemma finrank_homogeneousPart_two_iInf_le_fin {σ K : Type*} [Field K] [Finite σ]
    (s : ℕ) (r : ℕ) (P' : Fin s → Submodule K ↥(LinearForms σ K))
    (hr : ∀ j, Module.finrank K (P' j) ≤ r) (hInf' : ⨅ j, P' j = ⊥) :
    Module.finrank K (homogeneousPart (⨅ j, linearIdeal (P' j)) 2) ≤ r ^ 2 := by
  induction s generalizing r with
  | zero =>
    cases nonempty_fintype σ
    have htop_bot : (⊤ : Submodule K ↥(LinearForms σ K)) = ⊥ := by simpa using hInf'
    have hcard0 : Fintype.card σ = 0 := by
      rw [← finrank_linearForms σ K, ← finrank_top, htop_bot, finrank_bot]
    have hempty : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard0
    have hbot2 : homogeneousPart (⨅ j : Fin 0, linearIdeal (P' j)) 2 = ⊥ := by
      ext f
      simp only [mem_homogeneousPart, Submodule.mem_bot]
      refine ⟨fun ⟨_, hf2⟩ ↦ ?_,
        fun hf ↦ hf.symm ▸ ⟨Ideal.zero_mem _, MvPolynomial.isHomogeneous_zero σ K 2⟩⟩
      ext d
      have hz : (0 : MvPolynomial σ K).coeff d = 0 := rfl
      rw [hz]
      refine hf2.coeff_eq_zero ?_
      have hd0 : d = 0 := Finsupp.ext fun i ↦ hempty.elim i
      simp [hd0]
    rw [hbot2, finrank_bot]
    exact Nat.zero_le _
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : P' 0 = ⊥ := by simpa using hInf'
      have hI_bot : (⨅ j : Fin 1, linearIdeal (P' j)) = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc
          (⨅ j : Fin 1, linearIdeal (P' j)) ≤ linearIdeal (P' 0) := iInf_le _ 0
          _ = ⊥ := by rw [h0, linearIdeal_bot]
      have hpart_bot : homogeneousPart (⨅ j : Fin 1, linearIdeal (P' j)) 2 = ⊥ := by
        rw [hI_bot]
        ext f
        simp only [mem_homogeneousPart, Ideal.mem_bot, Submodule.mem_bot]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ MvPolynomial.isHomogeneous_zero σ K 2⟩⟩
      rw [hpart_bot, finrank_bot]
      exact Nat.zero_le _
    · let j₀ : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
      have : Nonempty (Fin s) := ⟨j₀⟩
      cases nonempty_fintype σ
      let Ps : Fin s → Submodule K ↥(LinearForms σ K) := fun j ↦ P' j.castSucc
      let Plast : Submodule K ↥(LinearForms σ K) := P' (Fin.last s)
      let A : Submodule K ↥(LinearForms σ K) := ⨅ j : Fin s, Ps j
      let p : ℕ := Module.finrank K A
      have hp_le_r : p ≤ r := (Submodule.finrank_mono (iInf_le Ps j₀)).trans (hr j₀.castSucc)
      let Q : Submodule K ↥(LinearForms σ K) := ⨆ j : Fin s, Ps j
      have hAQ : A ≤ Q := (iInf_le Ps j₀).trans (le_iSup Ps j₀)
      have hA_Plast : A ⊓ Plast = ⊥ := by
        have hsplit_inf : (⨅ j : Fin s, P' j.castSucc) ⊓ P' (Fin.last s) =
            ⨅ j : Fin (s + 1), P' j := by
          ext x
          simp only [Submodule.mem_inf, Submodule.mem_iInf]
          exact ⟨fun ⟨h1, h2⟩ j ↦ Fin.lastCases h2 h1 j,
            fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last s)⟩⟩
        exact hsplit_inf.trans hInf'
      obtain ⟨C, Rest, K_compl, hAC_eq_Q, hAC_inf, hIsCompl_APR, hIsCompl_AH, hCH, C', hC'_Rest,
        hC_def, hIsCompl_C'⟩ := exists_adapted_complements_for_step A Q Plast hAQ hA_Plast
      let B₁ : Submodule K ↥(LinearForms σ K) := Q ⊓ Plast
      let Ps_C : Fin s → Submodule K ↥(LinearForms σ K) := fun j ↦ Ps j ⊓ C
      have hPs_sup : ∀ j : Fin s, A ⊔ Ps_C j = Ps j := by
        intro j
        refine le_antisymm (sup_le (iInf_le Ps j) inf_le_left) fun x hxj ↦ ?_
        have hxQ : x ∈ A ⊔ C := by rw [hAC_eq_Q]; exact le_iSup Ps j hxj
        rcases Submodule.mem_sup.mp hxQ with ⟨a, ha, c, hc, hac⟩
        rw [← hac]
        have hcj : c ∈ Ps j := by
          have hac_j : a + c ∈ Ps j := hac ▸ hxj
          simpa using sub_mem hac_j (iInf_le Ps j ha)
        exact Submodule.add_mem_sup ha ⟨hcj, hc⟩
      have hPs_C_dim : ∀ j : Fin s, Module.finrank K (Ps_C j) ≤ r - p := by
        intro j
        have hinf0 : A ⊓ Ps_C j = ⊥ := by
          calc
            A ⊓ (Ps j ⊓ C) = (A ⊓ C) ⊓ Ps j := by ac_rfl
            _ = ⊥ := by rw [hAC_inf, bot_inf_eq]
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Ps_C j)
        rw [hPs_sup j, hinf0, finrank_bot, add_zero] at hsum
        have hj_le := hr j.castSucc
        dsimp only [Ps, p] at *
        omega
      have hPs_C_inf : (⨅ j : Fin s, Ps_C j) = ⊥ := by
        calc
          (⨅ j : Fin s, Ps j ⊓ C) = (⨅ j : Fin s, Ps j) ⊓ C := by
            ext x
            simp only [Submodule.mem_iInf, Submodule.mem_inf]
            exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, (h j₀).2⟩, fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2⟩⟩
          _ = ⊥ := hAC_inf
      have hIH := ih (r - p) Ps_C hPs_C_dim hPs_C_inf
      let πH := (Plast ⊔ Rest).projection A hIsCompl_AH.symm
      let πC' := C'.projection (B₁ ⊔ K_compl) hIsCompl_C'
      have hdiff_C : ∀ g ∈ linearSubalgebra C, g - liftLinearMap πC' g ∈ linearIdeal B₁ := by
        intro g hg
        rw [linearSubalgebra_def] at hg
        induction hg using Algebra.adjoin_induction with
        | mem x hx =>
          rcases hx with ⟨ℓ, hℓC, rfl⟩
          rw [liftLinearMap_coe_linearForm, ← Submodule.coe_sub]
          refine mem_linearIdeal_of_mem ?_
          rw [hC_def] at hℓC
          rcases Submodule.mem_sup.mp hℓC with ⟨b₁, hb₁, c', hc', rfl⟩
          rw [map_add, C'.projection_apply_of_mem_right hIsCompl_C' (Submodule.mem_sup_left hb₁),
            C'.projection_apply_of_mem_left hIsCompl_C' hc', zero_add, add_sub_cancel_right]
          exact hb₁
        | algebraMap c =>
          rw [AlgHom.commutes, sub_self]
          exact zero_mem _
        | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
        | mul x y _ _ hx hy =>
          rw [map_mul]
          have hsp : x * y - liftLinearMap πC' x * liftLinearMap πC' y =
              (x - liftLinearMap πC' x) * y + liftLinearMap πC' x * (y - liftLinearMap πC' y) :=
            by ring
          rw [hsp]
          exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
      let fAP : Fin p × Fin (Module.finrank K Plast) → MvPolynomial σ K := fun ik ↦
        ((Module.finBasis K A ik.1 : ↥(LinearForms σ K)) : MvPolynomial σ K) *
          ((Module.finBasis K Plast ik.2 : ↥(LinearForms σ K)) : MvPolynomial σ K)
      let spanAP : Submodule K (MvPolynomial σ K) := Submodule.span K (Set.range fAP)
      have : Module.Finite K spanAP := Module.Finite.span_of_finite K (Set.finite_range fAP)
      let J_C : Ideal (MvPolynomial σ K) := ⨅ j : Fin s, linearIdeal (Ps_C j)
      have hsub_sup :
          homogeneousPart (⨅ j : Fin (s + 1), linearIdeal (P' j)) 2 ≤
            spanAP ⊔ homogeneousPart J_C 2 := by
        intro q hq
        rcases mem_homogeneousPart.mp hq with ⟨hqI, hq2⟩
        let qC := liftLinearMap πH q
        have hqC_JC : qC ∈ J_C := by
          rw [Ideal.mem_iInf]
          intro j
          have hqPs : q ∈ linearIdeal (Ps j) := Ideal.mem_iInf.mp hqI j.castSucc
          rw [← hPs_sup j] at hqPs
          have himg := Ideal.mem_map_of_mem (liftLinearMap πH).toRingHom hqPs
          rw [map_liftLinearMap_linearIdeal] at himg
          refine linearIdeal_mono ?_ himg
          rintro _ ⟨x, hx, rfl⟩
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, rfl⟩
          rw [map_add, (Plast ⊔ Rest).projection_apply_of_mem_right hIsCompl_AH.symm ha,
            (Plast ⊔ Rest).projection_apply_of_mem_left hIsCompl_AH.symm (hCH hc.2), zero_add]
          exact hc
        have hqC_part : qC ∈ homogeneousPart J_C 2 :=
          mem_homogeneousPart.mpr ⟨hqC_JC, isHomogeneous_liftLinearMap πH hq2⟩
        have hqC_subC : qC ∈ linearSubalgebra C :=
          linearSubalgebra_mono (iSup_le fun _ ↦ inf_le_right)
            (homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot Ps_C hPs_C_inf hqC_part)
        let qC' := liftLinearMap πC' qC
        have hqC'_Rest : qC' ∈ linearSubalgebra Rest :=
          linearSubalgebra_mono hC'_Rest
            (liftLinearMap_mem_linearSubalgebra
              (fun ℓ ↦ C'.projection_apply_mem hIsCompl_C' ℓ) qC)
        have hqC_diff_B₁ : qC - qC' ∈ linearIdeal B₁ := hdiff_C qC hqC_subC
        have hsumP : (q - qC) + qC' ∈ linearIdeal Plast := by
          have hEq' : (q - qC) + qC' = q - (qC - qC') := by ring
          rw [hEq']
          exact sub_mem (Ideal.mem_iInf.mp hqI (Fin.last s))
            (linearIdeal_mono inf_le_right hqC_diff_B₁)
        have hmem_AP := three_block_span_sub A Plast Rest hA_Plast hIsCompl_APR hIsCompl_AH
          hq2 rfl hqC'_Rest hsumP
        rw [show q = (q - qC) + qC by abel]
        exact Submodule.add_mem_sup hmem_AP hqC_part
      have hspanAP_dim : Module.finrank K spanAP ≤ p * r := by
        classical
        calc
          Module.finrank K spanAP ≤ (Set.range fAP).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin p × Fin (Module.finrank K Plast)) := by
            rw [Set.toFinset_range]; exact Finset.card_image_le
          _ = p * Module.finrank K Plast := by simp [Fintype.card_prod]
          _ ≤ p * r := Nat.mul_le_mul_left p (hr (Fin.last s))
      have hquad : p * r + (r - p) ^ 2 ≤ r ^ 2 := by
        zify [hp_le_r]
        nlinarith
      have hsup_le :
          Module.finrank K ↥(spanAP ⊔ homogeneousPart J_C 2) ≤
            Module.finrank K spanAP + Module.finrank K (homogeneousPart J_C 2) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq spanAP (homogeneousPart J_C 2)
        omega
      calc
        Module.finrank K (homogeneousPart (⨅ j : Fin (s + 1), linearIdeal (P' j)) 2) ≤
            Module.finrank K ↥(spanAP ⊔ homogeneousPart J_C 2) :=
          Submodule.finrank_mono hsub_sup
        _ ≤ Module.finrank K spanAP + Module.finrank K (homogeneousPart J_C 2) := hsup_le
        _ ≤ p * r + (r - p) ^ 2 := Nat.add_le_add hspanAP_dim hIH
        _ ≤ r ^ 2 := hquad

/-- For any finite collection `P : ι → Submodule K ↥(LinearForms σ K)` with `dim_K (P i) ≤ r` and
`⨅ i, P i = ⊥`, the quadratic component `I_2` of `I = ⨅ i, (P_i)` has dimension at most `r^2`. -/
theorem finrank_homogeneousPart_two_iInf_le {ι σ K : Type*} [Field K] [Finite σ] [Finite ι]
    (P : ι → Submodule K ↥(LinearForms σ K)) (r : ℕ)
    (hr : ∀ i, Module.finrank K (P i) ≤ r) (hP_inf : ⨅ i, P i = ⊥) :
    Module.finrank K (homogeneousPart (⨅ i, linearIdeal (P i)) 2) ≤ r ^ 2 := by
  cases nonempty_fintype ι
  let eι := (Fintype.equivFin ι).symm
  have hEq : (⨅ i : ι, linearIdeal (P i)) =
      ⨅ j : Fin (Fintype.card ι), linearIdeal (P (eι j)) :=
    (eι.iInf_comp (g := fun i ↦ linearIdeal (P i))).symm
  have hInf' : (⨅ j : Fin (Fintype.card ι), P (eι j)) = ⊥ := by
    rw [eι.iInf_comp (g := P)]; exact hP_inf
  rw [hEq]
  exact finrank_homogeneousPart_two_iInf_le_fin (Fintype.card ι) r (fun j ↦ P (eι j))
    (fun j ↦ hr (eι j)) hInf'

/-! ### Theorem B: Quadratic Generators of Arbitrary Intersections of Linear Ideals -/

private lemma homogeneousPart_succ_linearIdeal_le {σ K : Type*} [CommRing K]
    (Q : Submodule K ↥(LinearForms σ K)) (m : ℕ) :
    homogeneousPart (linearIdeal Q) (m + 1) ≤
      MvPolynomial.homogeneousSubmodule σ K m * Q.map (LinearForms σ K).subtype := by
  let M_Q : Submodule K (MvPolynomial σ K) := Q.map (LinearForms σ K).subtype
  let J_Q : Ideal (MvPolynomial σ K) :=
    { carrier := {g | MvPolynomial.homogeneousComponent 0 g = 0 ∧
        ∀ k : ℕ, MvPolynomial.homogeneousComponent (k + 1) g ∈
          MvPolynomial.homogeneousSubmodule σ K k * M_Q}
      add_mem' := fun {p q} hp hq ↦
        ⟨by rw [map_add, hp.1, hq.1, add_zero],
          fun k ↦ by rw [map_add]; exact add_mem (hp.2 k) (hq.2 k)⟩
      zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
      smul_mem' := fun r {g} hg ↦ by
        induction r using MvPolynomial.induction_on with
        | C c =>
          refine ⟨?_, fun k ↦ ?_⟩
          · change MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c * g) = 0
            rw [MvPolynomial.homogeneousComponent_C_mul, hg.1, mul_zero]
          · change MvPolynomial.homogeneousComponent (k + 1) (MvPolynomial.C c * g) ∈ _
            rw [MvPolynomial.homogeneousComponent_C_mul, ← MvPolynomial.smul_eq_C_mul]
            exact Submodule.smul_mem _ c (hg.2 k)
        | add r₁ r₂ hr₁ hr₂ =>
          have hr₁0 : MvPolynomial.homogeneousComponent 0 (r₁ * g) = 0 := hr₁.1
          have hr₂0 : MvPolynomial.homogeneousComponent 0 (r₂ * g) = 0 := hr₂.1
          refine ⟨?_, fun k ↦ ?_⟩
          · change MvPolynomial.homogeneousComponent 0 ((r₁ + r₂) * g) = 0
            rw [add_mul, map_add, hr₁0, hr₂0, add_zero]
          · change MvPolynomial.homogeneousComponent (k + 1) ((r₁ + r₂) * g) ∈ _
            rw [add_mul, map_add]
            exact add_mem (hr₁.2 k) (hr₂.2 k)
        | mul_X r' i hr' =>
          have hp : r' * g ∈
              ({h | MvPolynomial.homogeneousComponent 0 h = 0 ∧
                ∀ k : ℕ, MvPolynomial.homogeneousComponent (k + 1) h ∈
                  MvPolynomial.homogeneousSubmodule σ K k * M_Q} : Set (MvPolynomial σ K)) := hr'
          let p := r' * g
          have hcomm : (r' * MvPolynomial.X i) * g = MvPolynomial.X i * p := by ring
          refine ⟨?_, fun k ↦ ?_⟩
          · change MvPolynomial.homogeneousComponent 0 ((r' * MvPolynomial.X i) * g) = 0
            rw [hcomm, ← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hhom : (MvPolynomial.X i * MvPolynomial.homogeneousComponent j p).IsHomogeneous
                (1 + j) :=
              (MvPolynomial.isHomogeneous_X K i).mul
                (MvPolynomial.homogeneousComponent_isHomogeneous j p)
            rw [MvPolynomial.homogeneousComponent_of_mem hhom]
            split_ifs with h0
            · omega
            · rfl
          · change MvPolynomial.homogeneousComponent (k + 1) ((r' * MvPolynomial.X i) * g) ∈ _
            rw [hcomm, ← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum]
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            cases j with
            | zero =>
              rw [hp.1, mul_zero, map_zero]
              exact Submodule.zero_mem _
            | succ t =>
              have hhom :
                  (MvPolynomial.X i * MvPolynomial.homogeneousComponent (t + 1) p).IsHomogeneous
                    (1 + (t + 1)) :=
                (MvPolynomial.isHomogeneous_X K i).mul
                  (MvPolynomial.homogeneousComponent_isHomogeneous (t + 1) p)
              rw [MvPolynomial.homogeneousComponent_of_mem hhom]
              split_ifs with hkt
              · have hkeq : k = 1 + t := by omega
                rw [hkeq]
                have hmul_mem :
                    MvPolynomial.X i * MvPolynomial.homogeneousComponent (t + 1) p ∈
                      (MvPolynomial.homogeneousSubmodule σ K 1 *
                        MvPolynomial.homogeneousSubmodule σ K t) * M_Q := by
                  rw [mul_assoc]
                  exact Submodule.mul_mem_mul (MvPolynomial.isHomogeneous_X K i) (hp.2 t)
                exact Submodule.mul_induction_on hmul_mem
                  (fun u hu v hv ↦
                    Submodule.mul_mem_mul (MvPolynomial.homogeneousSubmodule_mul 1 t hu) hv)
                  fun _ _ ↦ add_mem
              · exact Submodule.zero_mem _ }
  have hspan_le : linearIdeal Q ≤ J_Q := by
    rw [linearIdeal_def, Ideal.span_le]
    rintro _ ⟨ℓ, hℓQ, rfl⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [MvPolynomial.homogeneousComponent_of_mem ℓ.2]
      simp
    · rw [MvPolynomial.homogeneousComponent_of_mem ℓ.2]
      split_ifs with hk
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [← one_mul (ℓ : MvPolynomial σ K)]
        exact Submodule.mul_mem_mul (MvPolynomial.isHomogeneous_one σ K) ⟨ℓ, hℓQ, rfl⟩
      · exact Submodule.zero_mem _
  intro f hf
  rcases mem_homogeneousPart.mp hf with ⟨hfQ, hf_hom⟩
  have hcomp := (hspan_le hfQ).2 m
  rwa [MvPolynomial.homogeneousComponent_eq_self hf_hom] at hcomp

lemma exists_finset_iInf_eq_bot {ι V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nonempty ι]
    (P : ι → Submodule K V) (hInf : ⨅ s : ι, P s = ⊥) :
    ∃ S₀ : Finset ι, S₀.Nonempty ∧ (⨅ s ∈ S₀, P s) = ⊥ := by
  classical
  have hstep : ∀ (k : ℕ) (S : Finset ι), S.Nonempty →
      Module.finrank K ↥(⨅ s ∈ S, P s) ≤ k →
      ∃ S₀ : Finset ι, S₀.Nonempty ∧ (⨅ s ∈ S₀, P s) = ⊥ := by
    intro k
    induction k with
    | zero =>
      intro S hS hk
      refine ⟨S, hS, ?_⟩
      exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    | succ k ih =>
      intro S hS hk
      let M : Submodule K V := ⨅ s ∈ S, P s
      by_cases hM : M = ⊥
      · exact ⟨S, hS, hM⟩
      · obtain ⟨x, hxM, hx0⟩ : ∃ x ∈ M, x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hM (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx)
        have hx_not_all : ¬ ∀ s : ι, x ∈ P s := by
          intro hall
          have hx_bot : x ∈ (⊥ : Submodule K V) :=
            hInf ▸ (Submodule.mem_iInf P).mpr hall
          rw [Submodule.mem_bot] at hx_bot
          exact hx0 hx_bot
        push Not at hx_not_all
        obtain ⟨s₁, hs₁⟩ := hx_not_all
        let S₁ : Finset ι := insert s₁ S
        have hS₁ : S₁.Nonempty := Finset.insert_nonempty s₁ S
        have hlt_sub : (⨅ s ∈ S₁, P s) < M := by
          have hle : (⨅ s ∈ S₁, P s) ≤ M := by
            simp only [S₁, Finset.iInf_insert]
            exact inf_le_right
          refine lt_of_le_of_ne hle fun hEq ↦ hs₁ ?_
          have hx_in : x ∈ ⨅ s ∈ S₁, P s := hEq.symm ▸ hxM
          simp only [S₁, Finset.iInf_insert, Submodule.mem_inf] at hx_in
          exact hx_in.1
        have hlt_dim : Module.finrank K ↥(⨅ s ∈ S₁, P s) < Module.finrank K M :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        change Module.finrank K M ≤ k + 1 at hk
        exact ih S₁ hS₁ (by omega)
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  exact hstep (Module.finrank K ↥(⨅ s ∈ ({s₀} : Finset ι), P s)) {s₀} (Finset.singleton_nonempty s₀)
    le_rfl

/-- For any collection `(P_s)` of subspaces of homogeneous linear forms with `dim_K P_s ≤ r`, the
intersection ideal `I = ⨅ s, (P_s)` has at most `r^2` minimal generators of degree `2`. -/
theorem theorem_b {ι σ K : Type*} [Field K] [Finite σ]
    (P : ι → Submodule K ↥(LinearForms σ K)) (r : ℕ)
    (hr : ∀ s, Module.finrank K (P s) ≤ r) :
    numHomogeneousGenerators (⨅ s, linearIdeal (P s)) 2 ≤ r ^ 2 := by
  cases nonempty_fintype σ
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    let I : Ideal (MvPolynomial σ K) := ⨅ s, linearIdeal (P s)
    let Q : Submodule K ↥(LinearForms σ K) := ⨅ s, P s
    obtain ⟨C, hQC⟩ := Submodule.exists_isCompl Q
    let P_C : ι → Submodule K ↥(LinearForms σ K) := fun s ↦ P s ⊓ C
    have hP_sup : ∀ s, Q ⊔ P_C s = P s := by
      intro s
      refine le_antisymm (sup_le (iInf_le P s) inf_le_left) fun x hxs ↦ ?_
      have hxtop : x ∈ Q ⊔ C := hQC.sup_eq_top.symm ▸ trivial
      rcases Submodule.mem_sup.mp hxtop with ⟨q, hq, c, hc, rfl⟩
      have hcs : c ∈ P s := by simpa using sub_mem hxs (iInf_le P s hq)
      exact Submodule.add_mem_sup hq ⟨hcs, hc⟩
    have hPC_dim : ∀ s, Module.finrank K (P_C s) ≤ r := fun s ↦
      (Submodule.finrank_mono inf_le_left).trans (hr s)
    have hPC_inf : (⨅ s, P_C s) = ⊥ := by
      calc
        (⨅ s, P s ⊓ C) = (⨅ s, P s) ⊓ C := by
          ext x
          simp only [Submodule.mem_iInf, Submodule.mem_inf]
          exact ⟨fun h ↦ ⟨fun s ↦ (h s).1, (h hι.some).2⟩, fun ⟨h1, h2⟩ s ↦ ⟨h1 s, h2⟩⟩
        _ = ⊥ := hQC.inf_eq_bot
    obtain ⟨S₀, _, hS₀_inf⟩ := exists_finset_iInf_eq_bot P_C hPC_inf
    let J₀ : Ideal (MvPolynomial σ K) := ⨅ s : S₀, linearIdeal (P_C s.1)
    have hJ₀_inf : (⨅ s : S₀, P_C s.1) = ⊥ := by simpa [iInf_subtype'] using hS₀_inf
    have hJ₀_dim : Module.finrank K (homogeneousPart J₀ 2) ≤ r ^ 2 :=
      finrank_homogeneousPart_two_iInf_le (fun s : S₀ ↦ P_C s.1) r (fun s ↦ hPC_dim s.1) hJ₀_inf
    let πC : ↥(LinearForms σ K) →ₗ[K] ↥(LinearForms σ K) := C.projection Q hQC.symm
    let Φ : ↥(homogeneousPart I 2) →ₗ[K] ↥(homogeneousPart J₀ 2) :=
      { toFun := fun x ↦
          ⟨liftLinearMap πC x.1,
            mem_homogeneousPart.mpr
              ⟨Ideal.mem_iInf.mpr fun s ↦ by
                have hxP : x.1 ∈ linearIdeal (Q ⊔ P_C s.1) :=
                  hP_sup s.1 ▸ Ideal.mem_iInf.mp (mem_homogeneousPart.mp x.2).1 s.1
                have himg := Ideal.mem_map_of_mem (liftLinearMap πC).toRingHom hxP
                rw [map_liftLinearMap_linearIdeal] at himg
                refine linearIdeal_mono ?_ himg
                rintro _ ⟨y, hy, rfl⟩
                rcases Submodule.mem_sup.mp hy with ⟨q, hq, c, hc, rfl⟩
                rw [map_add, C.projection_apply_of_mem_right hQC.symm hq,
                  C.projection_apply_of_mem_left hQC.symm hc.2, zero_add]
                exact hc,
              isHomogeneous_liftLinearMap πC (mem_homogeneousPart.mp x.2).2⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (liftLinearMap πC) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (liftLinearMap πC) c x.1) }
    let N : Submodule K ↥(homogeneousPart I 2) :=
      (MvPolynomial.homogeneousSubmodule σ K 1 * homogeneousPart I 1).submoduleOf
        (homogeneousPart I 2)
    have hN_ker : N ≤ LinearMap.ker Φ := by
      intro x hx
      rw [LinearMap.mem_ker]
      ext1
      change liftLinearMap πC x.1 = 0
      change x.1 ∈ MvPolynomial.homogeneousSubmodule σ K 1 * homogeneousPart I 1 at hx
      rw [homogeneousPart_one_iInf_linearIdeal] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro m hm u hu
        rcases hu with ⟨q, hqQ, rfl⟩
        dsimp only [Submodule.subtype_apply]
        rw [map_mul, liftLinearMap_coe_linearForm, C.projection_apply_of_mem_right hQC.symm hqQ,
          Submodule.coe_zero, mul_zero]
      · intro a b ha hb; rw [map_add, ha, hb, add_zero]
    have hker_N : LinearMap.ker Φ ≤ N := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx0 : liftLinearMap πC x.1 = 0 := congrArg Subtype.val hx
      have hdiff : ∀ ℓ : ↥(LinearForms σ K), ℓ - πC ℓ ∈ Q := by
        intro ℓ
        have htop : ℓ ∈ Q ⊔ C := hQC.sup_eq_top.symm ▸ trivial
        rcases Submodule.mem_sup.mp htop with ⟨q, hq, c, hc, rfl⟩
        rw [map_add, C.projection_apply_of_mem_right hQC.symm hq,
          C.projection_apply_of_mem_left hQC.symm hc, zero_add, add_sub_cancel_right]
        exact hq
      have hxQ : x.1 ∈ linearIdeal Q := by
        have hsub := sub_liftLinearMap_mem_linearIdeal hdiff x.1
        rwa [hx0, sub_zero] at hsub
      have hx_partQ : x.1 ∈ homogeneousPart (linearIdeal Q) 2 :=
        mem_homogeneousPart.mpr ⟨hxQ, (mem_homogeneousPart.mp x.2).2⟩
      change x.1 ∈ MvPolynomial.homogeneousSubmodule σ K 1 * homogeneousPart I 1
      rw [homogeneousPart_one_iInf_linearIdeal]
      exact homogeneousPart_succ_linearIdeal_le Q 1 hx_partQ
    let Ψ : (↥(homogeneousPart I 2) ⧸ N) →ₗ[K] ↥(homogeneousPart J₀ 2) :=
      Submodule.liftQ N Φ hN_ker
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, le_antisymm hker_N hN_ker,
        Submodule.mkQ_map_self]
    rw [numHomogeneousGenerators_succ]
    calc
      Module.finrank K (↥(homogeneousPart I 2) ⧸ N) =
          Module.finrank K (LinearMap.range Ψ) :=
        (LinearMap.finrank_range_of_inj hΨ_inj).symm
      _ ≤ Module.finrank K ↥(homogeneousPart J₀ 2) := Submodule.finrank_le _
      _ ≤ r ^ 2 := hJ₀_dim
  · rw [not_nonempty_iff] at hι
    have htopI : (⨅ s : ι, linearIdeal (P s)) = ⊤ := iInf_of_empty _
    rw [htopI, numHomogeneousGenerators_succ]
    have hpart_eq : ∀ d : ℕ, homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) d =
        MvPolynomial.homogeneousSubmodule σ K d := by
      intro d; ext f; simp [mem_homogeneousPart, MvPolynomial.mem_homogeneousSubmodule]
    have hmul_eq :
        MvPolynomial.homogeneousSubmodule σ K 1 *
          homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 1 =
          homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2 := by
      rw [hpart_eq 1, hpart_eq 2, ← pow_two, MvPolynomial.homogeneousSubmodule_one_pow]
    have hsub_top :
        (MvPolynomial.homogeneousSubmodule σ K 1 *
          homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 1).submoduleOf
          (homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2) = ⊤ := by
      rw [hmul_eq, eq_top_iff]
      intro x _
      exact x.2
    rw [hsub_top]
    have hq0 : Module.finrank K
        (↥(homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2) ⧸
          (⊤ : Submodule K ↥(homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2))) = 0 := by
      have : Subsingleton
          (↥(homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2) ⧸
            (⊤ : Submodule K ↥(homogeneousPart (⊤ : Ideal (MvPolynomial σ K)) 2))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    rw [hq0]
    exact Nat.zero_le _

end

end Papers.arxiv_2206_09121
