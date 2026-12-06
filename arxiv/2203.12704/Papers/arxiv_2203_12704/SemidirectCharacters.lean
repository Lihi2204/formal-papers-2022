module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.BasicInequalities
public import Papers.arxiv_2203_12704.NormalQuotientReduction

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Clifford.Correspondence
import TauCeti.RepresentationTheory.Induction.Clifford.LiesOver
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Characters of Semidirect Products via Orbit-Stabilizer Parameterization

This module formalizes the structural decomposition of a semidirect product $G = V \rtimes H$
with normal kernel $V$, the conjugation action of $H$ on linear characters $\mathrm{Irr}(V)$,
character orthogonality projections, and the bijective parameterization of $\mathrm{Irr}(G)$ by
pairs $(\mathcal{O}, \theta)$ where $\mathcal{O}$ is an $H$-orbit on $\mathrm{Irr}(V)$ and
$\theta \in \mathrm{Irr}(T)$ for the stabilizer $T = \mathrm{Stab}_H(\varphi)$ of a
representative $\varphi \in \mathcal{O}$.

## Main declarations

* `Papers.arxiv_2203_12704.semidirectV`, `Papers.arxiv_2203_12704.semidirectH`,
  `Papers.arxiv_2203_12704.semidirectProjH`, and
  `Papers.arxiv_2203_12704.quotientComplementMulEquiv`: unique decomposition $g = v h$ in
  $G = V \rtimes H$ and the canonical isomorphism $G / V \simeq^* H$.
* `Papers.arxiv_2203_12704.conjLinearChar` and
  `Papers.arxiv_2203_12704.conjLinearCharMulAction`: conjugation action $(h \cdot \varphi)(v) =
  \varphi(h^{-1} v h)$ on linear characters $\varphi : V \to^* \mathbb{C}^\times$.
* `Papers.arxiv_2203_12704.indSemidirectChar`,
  `Papers.arxiv_2203_12704.indSemidirectChar_mem_irrSet`,
  `Papers.arxiv_2203_12704.charDeg_indSemidirectChar`,
  `Papers.arxiv_2203_12704.indSemidirectChar_mem_irrSubfieldPPrime_iff`, and
  `Papers.arxiv_2203_12704.irrSet_eq_image_sigma_indSemidirectChar`: construction, degree,
  subfield/$p'$-degree membership, and complete orbit-stabilizer parameterization of
  $\mathrm{Irr}(G)$ for $G = V \rtimes H$.

## Source correspondence

* Section 3 (lines 182, 203): `quotientComplementMulEquiv`, `indSemidirectChar`,
  `irrSet_eq_image_sigma_indSemidirectChar`.
* Section 4 (lines 341–361): `indSemidirectChar_mem_irrSubfieldPPrime_iff`,
  `irrSet_eq_image_sigma_indSemidirectChar`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12704

open CategoryTheory

/-! ### Semidirect product decomposition and quotient isomorphism -/

section SemidirectSplit

variable {G : Type*} [Group G] (V H : Subgroup G)

/-- Every element of $G = V \rtimes H$ decomposes uniquely as $v \cdot h$ with $v \in V$ and
$h \in H$. -/
theorem existsUnique_mul_of_isComplement' (hVH : V.IsComplement' H) (g : G) :
    ∃! p : V × H, (p.1 : G) * (p.2 : G) = g := by
  obtain ⟨v, hv, h, hh, rfl⟩ :=
    Set.mem_mul.mp (Set.eq_univ_iff_forall.mp (Subgroup.isComplement'_def.mp hVH).mul_eq g)
  refine ⟨⟨⟨v, hv⟩, ⟨h, hh⟩⟩, rfl, ?_⟩
  rintro ⟨⟨v', hv'⟩, ⟨h', hh'⟩⟩ heq
  have hdisj : ∀ {x : G}, x ∈ V → x ∈ H → x = 1 := Subgroup.disjoint_def.mp hVH.disjoint
  have hvh : v⁻¹ * v' = h * h'⁻¹ := by
    calc
      v⁻¹ * v' = v⁻¹ * (v' * h') * h'⁻¹ := by group
      _ = v⁻¹ * (v * h) * h'⁻¹ := by rw [heq]
      _ = h * h'⁻¹ := by group
  have hv1 : v⁻¹ * v' = 1 :=
    hdisj (V.mul_mem (V.inv_mem hv) hv') (hvh ▸ H.mul_mem hh (H.inv_mem hh'))
  have hh1 : h'⁻¹ * h = 1 := by
    calc
      h'⁻¹ * h = h'⁻¹ * (h * h'⁻¹) * h' := by group
      _ = 1 := by rw [← hvh, hv1]; group
  ext
  · dsimp
    exact (inv_mul_eq_one.mp hv1).symm
  · dsimp
    exact inv_mul_eq_one.mp hh1

/-- The $V$-component of $g \in G = V \rtimes H$. -/
noncomputable def semidirectV (hVH : V.IsComplement' H) (g : G) : V :=
  (Classical.choose (existsUnique_mul_of_isComplement' V H hVH g)).1

/-- The $H$-component of $g \in G = V \rtimes H$. -/
noncomputable def semidirectH (hVH : V.IsComplement' H) (g : G) : H :=
  (Classical.choose (existsUnique_mul_of_isComplement' V H hVH g)).2

@[simp]
theorem semidirectV_mul_semidirectH (hVH : V.IsComplement' H) (g : G) :
    (semidirectV V H hVH g : G) * (semidirectH V H hVH g : G) = g :=
  (Classical.choose_spec (existsUnique_mul_of_isComplement' V H hVH g)).1

@[simp]
theorem semidirectV_mul (hVH : V.IsComplement' H) (v : V) (h : H) :
    semidirectV V H hVH ((v : G) * (h : G)) = v :=
  congrArg Prod.fst ((existsUnique_mul_of_isComplement' V H hVH ((v : G) * (h : G))).unique
    (Classical.choose_spec (existsUnique_mul_of_isComplement' V H hVH ((v : G) * (h : G)))).1
    (by rfl : ((⟨v, h⟩ : V × H).1 : G) * ((⟨v, h⟩ : V × H).2 : G) = (v : G) * (h : G)))

@[simp]
theorem semidirectH_mul (hVH : V.IsComplement' H) (v : V) (h : H) :
    semidirectH V H hVH ((v : G) * (h : G)) = h :=
  congrArg Prod.snd ((existsUnique_mul_of_isComplement' V H hVH ((v : G) * (h : G))).unique
    (Classical.choose_spec (existsUnique_mul_of_isComplement' V H hVH ((v : G) * (h : G)))).1
    (by rfl : ((⟨v, h⟩ : V × H).1 : G) * ((⟨v, h⟩ : V × H).2 : G) = (v : G) * (h : G)))

/-- The order of $G = V \rtimes H$ is $|V| \cdot |H|$. -/
theorem card_eq_mul_of_isComplement' (hVH : V.IsComplement' H) :
    Nat.card V * Nat.card H = Nat.card G := by
  have h1 := H.card_mul_index
  rw [hVH.index_eq_card, mul_comm] at h1
  exact h1

/-- Projection homomorphism $G = V \rtimes H \to^* H$. -/
noncomputable def semidirectProjH [V.Normal] (hVH : V.IsComplement' H) : G →* H where
  toFun := semidirectH V H hVH
  map_one' := by
    have h1 : ((1 : V) : G) * ((1 : H) : G) = 1 := by simp
    simpa [h1] using semidirectH_mul V H hVH 1 1
  map_mul' a b := by
    let va := semidirectV V H hVH a
    let ha := semidirectH V H hVH a
    let vb := semidirectV V H hVH b
    let hb := semidirectH V H hVH b
    have hconj : (ha : G) * (vb : G) * (ha : G)⁻¹ ∈ V := ‹V.Normal›.conj_mem _ vb.2 _
    let v' : V := va * ⟨(ha : G) * (vb : G) * (ha : G)⁻¹, hconj⟩
    have hab : a * b = (v' : G) * ((ha * hb : H) : G) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      dsimp [v']
      calc
        a * b = ((va : G) * (ha : G)) * ((vb : G) * (hb : G)) := by
          rw [semidirectV_mul_semidirectH, semidirectV_mul_semidirectH]
        _ = (va : G) * ((ha : G) * (vb : G) * (ha : G)⁻¹) * ((ha : G) * (hb : G)) := by group
    rw [hab, semidirectH_mul]

/-- The canonical isomorphism $G / V \simeq^* H$ when $V \trianglelefteq G$ has complement $H$. -/
noncomputable def quotientComplementMulEquiv [V.Normal] (hVH : V.IsComplement' H) :
    (G ⧸ V) ≃* H :=
  MulEquiv.ofBijective
    (QuotientGroup.lift V (semidirectProjH V H hVH) (by
      intro v hv
      change semidirectH V H hVH v = 1
      have hv1 : ((⟨v, hv⟩ : V) : G) * ((1 : H) : G) = v := by simp
      simpa [hv1] using semidirectH_mul V H hVH ⟨v, hv⟩ 1))
    ⟨by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := @QuotientGroup.mk_surjective G _ V q₁
      obtain ⟨g₂, rfl⟩ := @QuotientGroup.mk_surjective G _ V q₂
      have hp2 : semidirectH V H hVH g₁ = semidirectH V H hVH g₂ := hq
      rw [QuotientGroup.eq]
      let h₂ := semidirectH V H hVH g₂
      let v₁ := semidirectV V H hVH g₁
      let v₂ := semidirectV V H hVH g₂
      have h1 : g₁⁻¹ * g₂ = (h₂ : G)⁻¹ * ((v₁ : G)⁻¹ * (v₂ : G)) * ((h₂ : G)⁻¹)⁻¹ := by
        calc
          g₁⁻¹ * g₂ = ((v₁ : G) * (semidirectH V H hVH g₁ : G))⁻¹ * ((v₂ : G) * (h₂ : G)) := by
            rw [semidirectV_mul_semidirectH, semidirectV_mul_semidirectH]
          _ = ((v₁ : G) * (h₂ : G))⁻¹ * ((v₂ : G) * (h₂ : G)) := by rw [hp2]
          _ = (h₂ : G)⁻¹ * ((v₁ : G)⁻¹ * (v₂ : G)) * ((h₂ : G)⁻¹)⁻¹ := by group
      rw [h1]
      exact ‹V.Normal›.conj_mem _ (V.mul_mem (V.inv_mem v₁.2) v₂.2) (h₂ : G)⁻¹,
     by
      intro h
      refine ⟨QuotientGroup.mk (h : G), ?_⟩
      change semidirectH V H hVH (h : G) = h
      have hh1 : ((1 : V) : G) * (h : G) = (h : G) := by simp
      simpa [hh1] using semidirectH_mul V H hVH 1 h⟩

/-- Pulling back a subgroup $T \le H$ along `semidirectProjH` preserves index. -/
theorem index_comap_semidirectProjH [V.Normal] [Finite G] (hVH : V.IsComplement' H)
    (T : Subgroup H) :
    (T.comap (semidirectProjH V H hVH)).index = T.index := by
  let VT := T.comap (semidirectProjH V H hVH)
  let _ : Fintype (G ⧸ VT) := Fintype.ofFinite _
  let _ : Fintype (H ⧸ T) := Fintype.ofFinite _
  have hequiv : (G ⧸ VT) ≃ (H ⧸ T) :=
    { toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (semidirectProjH V H hVH g)) fun a b hab ↦ by
        rw [QuotientGroup.eq, ← map_inv, ← map_mul]
        exact QuotientGroup.leftRel_apply.mp hab
      invFun := Quotient.lift (fun h ↦ QuotientGroup.mk (h : G)) fun a b hab ↦ by
        rw [QuotientGroup.eq]
        change semidirectProjH V H hVH ((a : G)⁻¹ * (b : G)) ∈ T
        have hh : ((a⁻¹ * b : H) : G) = (a : G)⁻¹ * (b : G) := by simp
        have hproj : semidirectProjH V H hVH ((a⁻¹ * b : H) : G) = a⁻¹ * b := by
          change semidirectH V H hVH ((a⁻¹ * b : H) : G) = a⁻¹ * b
          have h1 : ((1 : V) : G) * ((a⁻¹ * b : H) : G) = ((a⁻¹ * b : H) : G) := by simp
          simpa [h1] using semidirectH_mul V H hVH 1 (a⁻¹ * b)
        rw [← hh, hproj]
        exact QuotientGroup.leftRel_apply.mp hab
      left_inv := fun q ↦ by
        obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ VT q
        dsimp
        rw [QuotientGroup.eq]
        change semidirectProjH V H hVH ((semidirectH V H hVH g : G)⁻¹ * g) ∈ T
        have hg : g = (semidirectV V H hVH g : G) * (semidirectH V H hVH g : G) :=
          (semidirectV_mul_semidirectH V H hVH g).symm
        have h1 : ((semidirectH V H hVH g : G)⁻¹ * g) =
            (semidirectH V H hVH g : G)⁻¹ * (semidirectV V H hVH g : G) *
              ((semidirectH V H hVH g : G)⁻¹)⁻¹ := by
          calc
            (semidirectH V H hVH g : G)⁻¹ * g =
                (semidirectH V H hVH g : G)⁻¹ *
                  ((semidirectV V H hVH g : G) * (semidirectH V H hVH g : G)) := congrArg _ hg
            _ = (semidirectH V H hVH g : G)⁻¹ * (semidirectV V H hVH g : G) *
                  ((semidirectH V H hVH g : G)⁻¹)⁻¹ := by group
        have hmemV : (semidirectH V H hVH g : G)⁻¹ * g ∈ V := by
          rw [h1]
          exact ‹V.Normal›.conj_mem _ (semidirectV V H hVH g).2 _
        have hproj1 : semidirectProjH V H hVH ((semidirectH V H hVH g : G)⁻¹ * g) = 1 := by
          change semidirectH V H hVH _ = 1
          have hv1 : ((⟨_, hmemV⟩ : V) : G) * ((1 : H) : G) =
              (semidirectH V H hVH g : G)⁻¹ * g := by simp
          simpa [hv1] using semidirectH_mul V H hVH ⟨_, hmemV⟩ 1
        rw [hproj1]
        exact T.one_mem
      right_inv := fun q ↦ by
        obtain ⟨h, rfl⟩ := @QuotientGroup.mk_surjective H _ T q
        dsimp
        have hproj : semidirectProjH V H hVH (h : G) = h := by
          change semidirectH V H hVH (h : G) = h
          have hh1 : ((1 : V) : G) * (h : G) = (h : G) := by simp
          simpa [hh1] using semidirectH_mul V H hVH 1 h
        rw [hproj] }
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_congr hequiv

end SemidirectSplit

/-! ### Conjugation action of $H$ on linear characters of $V$ and orthogonality -/

section LinearCharAction

variable {G : Type*} [Group G] (V H : Subgroup G)

/-- Conjugation action of $H$ on linear characters $\varphi : V \to^* \mathbb{C}^\times$:
$(h \cdot \varphi)(v) = \varphi(h^{-1} v h)$. -/
@[expose]
def conjLinearChar [V.Normal] (h : H) (φ : V →* ℂˣ) : V →* ℂˣ where
  toFun v := φ ⟨(h : G)⁻¹ * (v : G) * (h : G), by
    have hrw : (h : G)⁻¹ * (v : G) * (h : G) = (h : G)⁻¹ * (v : G) * ((h : G)⁻¹)⁻¹ := by group
    rw [hrw]
    exact ‹V.Normal›.conj_mem _ v.2 (h : G)⁻¹⟩
  map_one' := by
    have h1 : (⟨(h : G)⁻¹ * ((1 : V) : G) * (h : G), by
        have hrw : (h : G)⁻¹ * ((1 : V) : G) * (h : G) =
            (h : G)⁻¹ * ((1 : V) : G) * ((h : G)⁻¹)⁻¹ := by group
        rw [hrw]
        exact ‹V.Normal›.conj_mem _ (1 : V).2 (h : G)⁻¹⟩ : V) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one]
  map_mul' a b := by
    have heq : (⟨(h : G)⁻¹ * ((a * b : V) : G) * (h : G), by
        have hrw : (h : G)⁻¹ * ((a * b : V) : G) * (h : G) =
            (h : G)⁻¹ * ((a * b : V) : G) * ((h : G)⁻¹)⁻¹ := by group
        rw [hrw]
        exact ‹V.Normal›.conj_mem _ (a * b).2 (h : G)⁻¹⟩ : V) =
        ⟨(h : G)⁻¹ * (a : G) * (h : G), by
          have hrw : (h : G)⁻¹ * (a : G) * (h : G) = (h : G)⁻¹ * (a : G) * ((h : G)⁻¹)⁻¹ := by group
          rw [hrw]
          exact ‹V.Normal›.conj_mem _ a.2 (h : G)⁻¹⟩ *
        ⟨(h : G)⁻¹ * (b : G) * (h : G), by
          have hrw : (h : G)⁻¹ * (b : G) * (h : G) = (h : G)⁻¹ * (b : G) * ((h : G)⁻¹)⁻¹ := by group
          rw [hrw]
          exact ‹V.Normal›.conj_mem _ b.2 (h : G)⁻¹⟩ := by
      apply Subtype.ext
      simp [Subgroup.coe_mul, mul_assoc]
    rw [heq, map_mul]

/-- Multiplicative action structure for `conjLinearChar`. -/
@[expose, instance_reducible]
def conjLinearCharMulAction [V.Normal] : MulAction H (V →* ℂˣ) where
  smul := conjLinearChar V H
  one_smul φ := DFunLike.ext _ _ fun v ↦ congrArg φ (Subtype.ext (by simp))
  mul_smul h₁ h₂ φ :=
    DFunLike.ext _ _ fun v ↦ congrArg φ (Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]))

theorem conjLinearCharMulAction_smul_apply [V.Normal] (h : H) (φ : V →* ℂˣ) (v : V) :
    let _ := conjLinearCharMulAction V H
    (h • φ) v = φ ⟨(h : G)⁻¹ * (v : G) * (h : G), by
      have hrw : (h : G)⁻¹ * (v : G) * (h : G) = (h : G)⁻¹ * (v : G) * ((h : G)⁻¹)⁻¹ := by group
      rw [hrw]
      exact ‹V.Normal›.conj_mem _ v.2 (h : G)⁻¹⟩ :=
  rfl

/-- Character orthogonality for the trivial linear character on a finite group $V$. -/
theorem sum_mulHom_units_one [Finite V] :
    let _ : Fintype V := Fintype.ofFinite V
    (∑ v : V, ((1 : V →* ℂˣ) v : ℂ)) = Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  simp [Nat.card_eq_fintype_card]

/-- Character orthogonality for a nontrivial homomorphism $\eta : V \to^* \mathbb{C}^\times$ on a
finite group $V$: $\sum_{v \in V} \eta(v) = 0$. -/
theorem sum_mulHom_units_of_ne_one [Finite V] {η : V →* ℂˣ} (h1 : η ≠ 1) :
    let _ : Fintype V := Fintype.ofFinite V
    (∑ v : V, (η v : ℂ)) = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, η v₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact h1 (MonoidHom.ext hall)
  have hshift : (∑ v : V, (η (v₀ * v) : ℂ)) = ∑ v : V, (η v : ℂ) :=
    Fintype.sum_bijective (v₀ * ·) (Group.mulLeft_bijective v₀) _ _ fun _ ↦ rfl
  have hmul : (η v₀ : ℂ) * ∑ v : V, (η v : ℂ) = ∑ v : V, (η v : ℂ) := by
    rw [Finset.mul_sum, ← hshift]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, Units.val_mul]
  have hne : (η v₀ : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hv₀ (Units.ext h))
  have hzero : ((η v₀ : ℂ) - 1) * ∑ v : V, (η v : ℂ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- If $V$ has exponent $p$ ($p$ prime) and $k \le \mathbb{C}$ contains a primitive $p$-th root
of unity, then every linear character $\varphi : V \to^* \mathbb{C}^\times$ takes values in $k$. -/
theorem mulHom_units_val_mem_subfield_of_exp {p : ℕ} (hp : p.Prime)
    (hV_exp : ∀ v : V, v ^ p = 1) (k : Subfield ℂ)
    (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) (φ : V →* ℂˣ) (v : V) :
    (φ v : ℂ) ∈ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ_prim, hζ_k⟩ := hk
  have hpow : (φ v : ℂ) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hV_exp v, map_one, Units.val_one]
  obtain ⟨m, -, hm⟩ := hζ_prim.eq_pow_of_pow_eq_one hpow
  rw [← hm]
  exact k.pow_mem hζ_k m

/-- For a finite commutative group $V$, `(V →* ℂˣ)` has cardinality `Nat.card V`. -/
theorem card_mulHom_units_eq_card [Finite V] [IsMulCommutative V] :
    Nat.card (V →* ℂˣ) = Nat.card V := by
  classical
  let toIrr : (V →* ℂˣ) → irrSet V := fun φ ↦
    ⟨fun v ↦ (φ v : ℂ), by
      rw [mem_irrSet_iff]
      have hchar : (Representation.ofLinearCharacter φ).character = fun v ↦ (φ v : ℂ) :=
        funext fun v ↦ Representation.char_ofLinearCharacter φ v
      exact hchar ▸ TauCeti.character_mem_irreducibleCharacters _⟩
  have hbij : Function.Bijective toIrr := by
    refine ⟨fun φ₁ φ₂ h ↦ MonoidHom.ext fun v ↦ Units.ext (congrFun (congrArg Subtype.val h) v),
      fun ⟨χ, hχ⟩ ↦ ?_⟩
    have hdeg1 := charDeg_eq_one_of_isMulCommutative hχ
    obtain ⟨φ, hφ⟩ := (charDeg_eq_one_iff_exists_mulHom (mem_irrSet_iff.mp hχ)).mp hdeg1
    exact ⟨φ, Subtype.ext (funext fun v ↦ (hφ v).symm)⟩
  have hconj : Nat.card (ConjClasses V) = Nat.card V := by
    have hinj : Function.Injective (ConjClasses.mk : V → ConjClasses V) := by
      intro a b hab
      rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
      rcases hab with ⟨c, hc⟩
      have hc' : (c : V) * a = b * (c : V) := hc
      rw [mul_comm' (c : V) a] at hc'
      exact mul_right_cancel hc'
    exact le_antisymm (Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective)
      (Nat.card_le_card_of_injective _ hinj)
  rw [Nat.card_congr (Equiv.ofBijective toIrr hbij), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_irrSet_eq_card_conjClasses, hconj]

end LinearCharAction

/-! ### Induced characters $(\varphi \times \theta)^G$ via inertia subgroups -/

section InducedSemidirect

variable {G : Type*} [Group G] [Finite G] (V H : Subgroup G) [V.Normal]

/-- Given $\varphi : V \to^* \mathbb{C}^\times$ with stabilizer $T \le H$ and $\theta \in
\mathrm{Irr}(T)$, the induced character $(\varphi \times \theta)^G$ of $G$. -/
noncomputable def indSemidirectChar (hVH : V.IsComplement' H) (φ : V →* ℂˣ)
    (θ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) → ℂ) : G → ℂ := by
  classical
  let _ := conjLinearCharMulAction V H
  let T := MulAction.stabilizer H φ
  let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
  exact fun g ↦
    ∑ q : H ⧸ T,
      let x := (q.out : G)⁻¹ * g * (q.out : G)
      if hp : semidirectH V H hVH x ∈ T then
        (φ (semidirectV V H hVH x) : ℂ) * θ ⟨semidirectH V H hVH x, hp⟩
      else 0

private structure CarrierG (n : ℕ) where
  val : Fin n

private lemma isIrreducible_conj_equiv {G₁ G₂ V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (me : G₁ ≃* G₂) (be : V₁ ≃ₗ[ℂ] V₂) (ρ₂ : Representation ℂ G₂ V₂)
    (hirr : ρ₂.IsIrreducible) :
    Representation.IsIrreducible
      ({ toFun := fun g ↦ be.symm.toLinearMap ∘ₗ ρ₂ (me g) ∘ₗ be.toLinearMap
         map_one' := by ext v; simp
         map_mul' := fun g₁ g₂ ↦ by ext v; simp [map_mul] } : Representation ℂ G₁ V₁) := by
  let ρ₁ : Representation ℂ G₁ V₁ :=
    { toFun := fun g ↦ be.symm.toLinearMap ∘ₗ ρ₂ (me g) ∘ₗ be.toLinearMap
      map_one' := by ext v; simp
      map_mul' := fun g₁ g₂ ↦ by ext v; simp [map_mul] }
  have hnt : Nontrivial (Subrepresentation ρ₁) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have hsub : (⊥ : Submodule ℂ V₁) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hbot_top : (⊥ : Subrepresentation ρ₂) = ⊤ := by
      apply Subrepresentation.ext
      have hmap := congrArg (Submodule.map be.toLinearMap) hsub
      simpa using hmap
    obtain ⟨W₁, W₂, hne⟩ := (inferInstance : Nontrivial (Subrepresentation ρ₂)).exists_pair_ne
    rcases hirr.eq_bot_or_eq_top W₁ with rfl | rfl <;>
      rcases hirr.eq_bot_or_eq_top W₂ with rfl | rfl <;>
      simp_all
  exact @IsSimpleOrder.mk (Subrepresentation ρ₁) _ _ hnt fun W ↦ by
    let W₀ : Subrepresentation ρ₂ :=
      { toSubmodule := W.toSubmodule.map be.toLinearMap
        apply_mem_toSubmodule := fun x₂ v hv ↦ by
          obtain ⟨g, rfl⟩ := me.surjective x₂
          rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
          refine Submodule.mem_map.mpr ⟨ρ₁ g w, W.apply_mem_toSubmodule g hw, ?_⟩
          simp [ρ₁] }
    rcases hirr.eq_bot_or_eq_top W₀ with hbot | htop
    · left
      apply Subrepresentation.ext
      have h1 : W.toSubmodule.map be.toLinearMap = ⊥ := Subrepresentation.ext_iff.mp hbot
      ext w
      change w ∈ W.toSubmodule ↔ w ∈ (⊥ : Submodule ℂ V₁)
      rw [Submodule.mem_bot]
      constructor
      · intro hw
        have hmem : be w ∈ (⊥ : Submodule ℂ V₂) := by
          rw [← h1]
          exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
        rw [Submodule.mem_bot] at hmem
        exact be.injective (hmem.trans (map_zero _).symm)
      · rintro rfl
        exact W.toSubmodule.zero_mem
    · right
      apply Subrepresentation.ext
      have h1 : W.toSubmodule.map be.toLinearMap = ⊤ := Subrepresentation.ext_iff.mp htop
      ext w
      change w ∈ W.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ V₁)
      refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
      have hmem : be w ∈ W.toSubmodule.map be.toLinearMap := by
        rw [h1]
        exact Submodule.mem_top
      rcases Submodule.mem_map.mp hmem with ⟨w', hw', hw'_eq⟩
      exact be.injective hw'_eq ▸ hw'

/-- `indSemidirectChar` belongs to `irrSet G` whenever $\theta \in \mathrm{irrSet}\,T$. -/
theorem indSemidirectChar_mem_irrSet (hVH : V.IsComplement' H) (φ : V →* ℂˣ)
    {θ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) → ℂ}
    (hθ : θ ∈ irrSet _) :
    indSemidirectChar V H hVH φ θ ∈ irrSet G := by
  let _ := conjLinearCharMulAction V H
  let T := MulAction.stabilizer H φ
  let _ : Fintype G := Fintype.ofFinite G
  let G₀ := CarrierG (Fintype.card G)
  let e : G ≃ G₀ := (Fintype.equivFin G).trans ⟨CarrierG.mk, CarrierG.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : Group G₀ := Equiv.group e.symm
  let : Fintype G₀ := Fintype.ofEquiv G e
  let : DecidableEq G₀ := @Equiv.decidableEq G₀ G e.symm (Classical.decEq G)
  let me : G ≃* G₀ := (Equiv.mulEquiv e.symm).symm
  let V₀ : Subgroup G₀ := V.map me.toMonoidHom
  have hV₀_norm : V₀.Normal :=
    Subgroup.Normal.map ‹V.Normal› me.toMonoidHom me.surjective
  let subV : V ≃* V₀ :=
    { toFun := fun v ↦ ⟨me (v : G), Subgroup.mem_map.mpr ⟨v, v.2, rfl⟩⟩
      invFun := fun v₀ ↦ ⟨me.symm (v₀ : G₀), by
        obtain ⟨v, hv, hveq⟩ := Subgroup.mem_map.mp v₀.2
        have hvv : me.symm (v₀ : G₀) = v := me.symm_apply_eq.mpr hveq.symm
        rwa [hvv]⟩
      left_inv := fun v ↦ Subtype.ext (me.symm_apply_apply (v : G))
      right_inv := fun v₀ ↦ Subtype.ext (me.apply_symm_apply (v₀ : G₀))
      map_mul' := fun v₁ v₂ ↦ Subtype.ext (map_mul me (v₁ : G) (v₂ : G)) }
  let φ₀ : V₀ →* ℂˣ := φ.comp subV.symm.toMonoidHom
  let A₀ : FDRep ℂ V₀ := FDRep.of (Representation.ofLinearCharacter φ₀)
  have hA₀_apply : ∀ (v₀ : V₀) (x : ℂ), A₀.ρ v₀ x = (φ (subV.symm v₀) : ℂ) * x :=
    fun v₀ x ↦ by simp [A₀, φ₀, Representation.ofLinearCharacter_apply]
  have hirr_A₀ : Representation.IsIrreducible A₀.ρ :=
    Representation.isIrreducible_ofLinearCharacter φ₀
  let VT : Subgroup G := T.comap (semidirectProjH V H hVH)
  let VT₀ : Subgroup G₀ := VT.map me.toMonoidHom
  have hInertia : TauCeti.inertia A₀ = VT₀ := by
    ext x₀
    obtain ⟨g, rfl⟩ := me.surjective x₀
    have hg_split : g = (semidirectV V H hVH g : G) * (semidirectH V H hVH g : G) :=
      (semidirectV_mul_semidirectH V H hVH g).symm
    have hV_mem : me (semidirectV V H hVH g : G) ∈ TauCeti.inertia A₀ :=
      TauCeti.le_inertia A₀ (Subgroup.mem_map.mpr ⟨_, (semidirectV V H hVH g).2, rfl⟩)
    have hVT_mem : g ∈ VT ↔ semidirectH V H hVH g ∈ T := Iff.rfl
    have hVT₀_mem : me g ∈ VT₀ ↔ g ∈ VT :=
      ⟨fun h ↦ by rcases Subgroup.mem_map.mp h with ⟨y, hy, hy_eq⟩; exact me.injective hy_eq ▸ hy,
       fun h ↦ Subgroup.mem_map.mpr ⟨g, h, rfl⟩⟩
    rw [hVT₀_mem, hVT_mem]
    have hmul_inertia : me g ∈ TauCeti.inertia A₀ ↔
        me (semidirectH V H hVH g : G) ∈ TauCeti.inertia A₀ := by
      conv_lhs => rw [hg_split, map_mul]
      exact (TauCeti.inertia A₀).mul_mem_cancel_left hV_mem
    rw [hmul_inertia, TauCeti.mem_inertia_iff_exists_linearEquiv]
    let h := semidirectH V H hVH g
    change (∃ a : ℂ ≃ₗ[ℂ] ℂ,
        ∀ (v₀ : V₀) (x : ℂ),
          a (A₀.ρ v₀ x) = A₀.ρ (@MulAut.conjNormal G₀ _ _ hV₀_norm (me (h : G)) v₀) (a x)) ↔
      h • φ = φ
    constructor
    · rintro ⟨a, ha⟩
      ext w
      have hw_conj_mem : (h : G)⁻¹ * (w : G) * (h : G) ∈ V := by
        have hrw : (h : G)⁻¹ * (w : G) * (h : G) = (h : G)⁻¹ * (w : G) * ((h : G)⁻¹)⁻¹ := by group
        rw [hrw]
        exact ‹V.Normal›.conj_mem _ w.2 (h : G)⁻¹
      let v : V := ⟨(h : G)⁻¹ * (w : G) * (h : G), hw_conj_mem⟩
      have hconj_v : @MulAut.conjNormal G₀ _ _ hV₀_norm (me (h : G)) (subV v) = subV w := by
        apply Subtype.ext
        change me (h : G) * me (v : G) * (me (h : G))⁻¹ = me (w : G)
        have hvv : (h : G) * (v : G) * (h : G)⁻¹ = (w : G) := by
          dsimp [v]
          group
        rw [← map_mul, ← map_inv, ← map_mul, hvv]
      have ha_app := ha (subV v) 1
      rw [hconj_v] at ha_app
      have ha_unit : a 1 ≠ 0 := by
        intro hz
        have hback := congrArg a.symm hz
        rw [a.symm_apply_apply, map_zero] at hback
        exact one_ne_zero hback
      have hlhs : a (A₀.ρ (subV v) 1) = (φ v : ℂ) * a 1 := by
        rw [hA₀_apply, subV.symm_apply_apply, mul_one]
        simpa [smul_eq_mul] using a.map_smul (φ v : ℂ) (1 : ℂ)
      have hrhs : A₀.ρ (subV w) (a 1) = (φ w : ℂ) * a 1 := by
        rw [hA₀_apply, subV.symm_apply_apply]
      rw [hlhs, hrhs] at ha_app
      exact congrArg Units.val (Units.ext (mul_right_cancel₀ ha_unit ha_app))
    · intro hstab
      refine ⟨LinearEquiv.refl ℂ ℂ, fun v₀ x ↦ ?_⟩
      obtain ⟨v, hv_mem, hv_eq⟩ := Subgroup.mem_map.mp v₀.2
      let vV : V := ⟨v, hv_mem⟩
      have hv₀_eq : v₀ = subV vV := Subtype.ext hv_eq.symm
      rw [hv₀_eq]
      let w : V := ⟨(h : G) * (vV : G) * (h : G)⁻¹, ‹V.Normal›.conj_mem _ vV.2 (h : G)⟩
      have hconj_v :
          @MulAut.conjNormal G₀ _ _ hV₀_norm (me (h : G)) (subV vV) = subV w := by
        apply Subtype.ext
        change me (h : G) * me (vV : G) * (me (h : G))⁻¹ = me (w : G)
        simp [w, map_mul, map_inv]
      rw [hconj_v]
      have hstab_w := congrFun (congrArg DFunLike.coe hstab) w
      rw [hA₀_apply, hA₀_apply, subV.symm_apply_apply, subV.symm_apply_apply]
      have hval_eq : (φ w : ℂ) = (φ vV : ℂ) := by
        have hw_back : (⟨(h : G)⁻¹ * (w : G) * (h : G), by
            have hrw : (h : G)⁻¹ * (w : G) * (h : G) =
                (h : G)⁻¹ * (w : G) * ((h : G)⁻¹)⁻¹ := by group
            rw [hrw]
            exact ‹V.Normal›.conj_mem _ w.2 (h : G)⁻¹⟩ : V) = vV := by
          apply Subtype.ext
          dsimp [w]
          group
        change φ ⟨(h : G)⁻¹ * (w : G) * (h : G), _⟩ = φ w at hstab_w
        rw [hw_back] at hstab_w
        exact congrArg Units.val hstab_w.symm
      simp [hval_eq]
  rcases TauCeti.mem_irreducibleCharacters_iff.mp (mem_irrSet_iff.mp hθ) with ⟨d, σ, hσ_irr, rfl⟩
  let ρVT : Representation ℂ VT (Fin d → ℂ) :=
    { toFun := fun x ↦ (φ (semidirectV V H hVH x.1) : ℂ) • σ ⟨semidirectH V H hVH x.1, x.2⟩
      map_one' := by
        have hv1 : semidirectV V H hVH 1 = 1 := by
          have h1 : ((1 : V) : G) * ((1 : H) : G) = 1 := by simp
          simpa [h1] using semidirectV_mul V H hVH 1 1
        have hh1 : semidirectH V H hVH 1 = 1 := by
          have h1 : ((1 : V) : G) * ((1 : H) : G) = 1 := by simp
          simpa [h1] using semidirectH_mul V H hVH 1 1
        have h1_elt : (⟨semidirectH V H hVH 1, (1 : VT).2⟩ : T) = 1 := Subtype.ext hh1
        change (φ (semidirectV V H hVH 1) : ℂ) • σ ⟨semidirectH V H hVH 1, (1 : VT).2⟩ = 1
        rw [hv1, h1_elt, map_one, Units.val_one, one_smul, map_one]
      map_mul' := fun x y ↦ by
        let vx := semidirectV V H hVH x.1
        let hx : T := ⟨semidirectH V H hVH x.1, x.2⟩
        let vy := semidirectV V H hVH y.1
        let hy : T := ⟨semidirectH V H hVH y.1, y.2⟩
        have hconj : (hx.1 : G) * (vy : G) * (hx.1 : G)⁻¹ ∈ V := ‹V.Normal›.conj_mem _ vy.2 _
        let vy' : V := ⟨(hx.1 : G) * (vy : G) * (hx.1 : G)⁻¹, hconj⟩
        have hprod : (x * y : VT).1 = ((vx * vy' : V) : G) * (((hx * hy : T) : H) : G) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
          dsimp [vy', hx, hy]
          calc
            (x : G) * (y : G) = ((vx : G) * (semidirectH V H hVH x.1 : G)) *
                ((vy : G) * (semidirectH V H hVH y.1 : G)) := by
              rw [semidirectV_mul_semidirectH, semidirectV_mul_semidirectH]
            _ = (vx : G) * ((semidirectH V H hVH x.1 : G) * (vy : G) *
                (semidirectH V H hVH x.1 : G)⁻¹) *
                ((semidirectH V H hVH x.1 : G) * (semidirectH V H hVH y.1 : G)) := by group
        have hv_xy : semidirectV V H hVH (x * y : VT).1 = vx * vy' := by
          rw [hprod, semidirectV_mul]
        have hh_xy : (⟨semidirectH V H hVH (x * y : VT).1, (x * y).2⟩ : T) = hx * hy := by
          apply Subtype.ext
          change semidirectH V H hVH (x * y : VT).1 = (hx * hy).1
          rw [hprod, semidirectH_mul]
        have hφ_vy' : φ vy' = φ vy := by
          have hstab := congrFun (congrArg DFunLike.coe hx.2) vy'
          have hconj_inv : (⟨(hx.1 : G)⁻¹ * (vy' : G) * (hx.1 : G), by
              have hrw : (hx.1 : G)⁻¹ * (vy' : G) * (hx.1 : G) =
                  (hx.1 : G)⁻¹ * (vy' : G) * ((hx.1 : G)⁻¹)⁻¹ := by group
              rw [hrw]
              exact ‹V.Normal›.conj_mem _ vy'.2 (hx.1 : G)⁻¹⟩ : V) = vy := by
            apply Subtype.ext
            dsimp [vy']
            group
          change φ ⟨(hx.1 : G)⁻¹ * (vy' : G) * (hx.1 : G), _⟩ = φ vy' at hstab
          rw [hconj_inv] at hstab
          exact hstab.symm
        rw [hv_xy, hh_xy, map_mul, hφ_vy', Units.val_mul, map_mul, smul_mul_smul_comm] }
  have hρVT_apply : ∀ (x : VT), ρVT x =
      (φ (semidirectV V H hVH x.1) : ℂ) • σ ⟨semidirectH V H hVH x.1, x.2⟩ := fun _ ↦ rfl
  have hρVT_irr : ρVT.IsIrreducible := by
    have hnt : Nontrivial (Subrepresentation ρVT) := by
      refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
      have hsub : (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have hbot_top : (⊥ : Subrepresentation σ) = ⊤ := Subrepresentation.ext hsub
      obtain ⟨W₁, W₂, hne⟩ := (inferInstance : Nontrivial (Subrepresentation σ)).exists_pair_ne
      rcases hσ_irr.eq_bot_or_eq_top W₁ with rfl | rfl <;>
        rcases hσ_irr.eq_bot_or_eq_top W₂ with rfl | rfl <;>
        simp_all
    exact @IsSimpleOrder.mk (Subrepresentation ρVT) _ _ hnt fun W ↦ by
      let W₀ : Subrepresentation σ :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun t v hv ↦ by
            have ht_mem : (t.1 : G) ∈ VT := by
              change semidirectH V H hVH (t.1 : G) ∈ T
              have hh1 : ((1 : V) : G) * (t.1 : G) = (t.1 : G) := by simp
              have hproj : semidirectH V H hVH (((1 : V) : G) * (t.1 : G)) = t.1 :=
                semidirectH_mul V H hVH 1 t.1
              rw [hh1] at hproj
              rw [hproj]
              exact t.2
            have hv1 : semidirectV V H hVH (t.1 : G) = 1 := by
              have hh1 : ((1 : V) : G) * (t.1 : G) = (t.1 : G) := by simp
              simpa [hh1] using semidirectV_mul V H hVH 1 t.1
            have hh_eq : (⟨semidirectH V H hVH (t.1 : G), ht_mem⟩ : T) = t := by
              apply Subtype.ext
              have hh1 : ((1 : V) : G) * (t.1 : G) = (t.1 : G) := by simp
              simpa [hh1] using semidirectH_mul V H hVH 1 t.1
            have hmem := W.apply_mem_toSubmodule ⟨t.1, ht_mem⟩ hv
            rw [hρVT_apply] at hmem
            rw [hv1, hh_eq, map_one, Units.val_one, one_smul] at hmem
            exact hmem }
      rcases hσ_irr.eq_bot_or_eq_top W₀ with hbot | htop
      · left
        have hsub : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        exact Subrepresentation.ext hsub
      · right
        have hsub : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
        exact Subrepresentation.ext hsub
  let meInertia : TauCeti.inertia A₀ ≃* VT :=
    (MulEquiv.subgroupCongr hInertia).trans (MulEquiv.subgroupMap me VT).symm
  let U₀ : FDRep ℂ (TauCeti.inertia A₀) := FDRep.of (ρVT.comp meInertia.toMonoidHom)
  have hU₀_apply : ∀ (y : TauCeti.inertia A₀), U₀.ρ y = ρVT (meInertia y) := fun _ ↦ rfl
  have hU₀_irr : Representation.IsIrreducible U₀.ρ := by
    have hnt : Nontrivial (Subrepresentation U₀.ρ) := by
      refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
      have hsub : (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have hbot_top : (⊥ : Subrepresentation ρVT) = ⊤ := Subrepresentation.ext hsub
      obtain ⟨W₁, W₂, hne⟩ := (inferInstance : Nontrivial (Subrepresentation ρVT)).exists_pair_ne
      rcases hρVT_irr.eq_bot_or_eq_top W₁ with rfl | rfl <;>
        rcases hρVT_irr.eq_bot_or_eq_top W₂ with rfl | rfl <;>
        simp_all
    exact @IsSimpleOrder.mk (Subrepresentation U₀.ρ) _ _ hnt fun W ↦ by
      let W₀ : Subrepresentation ρVT :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun x v hv ↦ by
            have hmem := W.apply_mem_toSubmodule (meInertia.symm x) hv
            rw [hU₀_apply, meInertia.apply_symm_apply] at hmem
            exact hmem }
      rcases hρVT_irr.eq_bot_or_eq_top W₀ with hbot | htop
      · left
        have hsub : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        exact Subrepresentation.ext hsub
      · right
        have hsub : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
        exact Subrepresentation.ext hsub
  have hd_pos : 0 < d := by
    have hp := Representation.IsIrreducible.finrank_pos hσ_irr
    simpa using hp
  have hLies : U₀.LiesOver (Subgroup.inclusion (TauCeti.le_inertia A₀)) A₀ := by
    rw [FDRep.liesOver_iff]
    let f : ℂ →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun c _ ↦ c
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨{ hom := FGModuleCat.ofHom f, comm := fun v₀ ↦ ?_ }, fun hzero ↦ ?_⟩
    · ext
      obtain ⟨v, hv_mem, hv_eq⟩ := Subgroup.mem_map.mp v₀.2
      let vV : V := ⟨v, hv_mem⟩
      change me (vV : G) = (v₀ : G₀) at hv_eq
      have hme_v : meInertia (Subgroup.inclusion (TauCeti.le_inertia A₀) v₀) =
          ⟨(vV : G), by
            change semidirectH V H hVH (vV : G) ∈ T
            have hv1 : ((vV : G) * ((1 : H) : G)) = (vV : G) := by simp
            have hproj := semidirectH_mul V H hVH vV 1
            rw [hv1] at hproj
            rw [hproj]
            exact T.one_mem⟩ := by
        apply Subtype.ext
        change me.symm (v₀ : G₀) = (vV : G)
        rw [← hv_eq]
        exact me.symm_apply_apply (vV : G)
      have hv_V : semidirectV V H hVH (vV : G) = vV := by
        have hv1 : ((vV : G) * ((1 : H) : G)) = (vV : G) := by simp
        have hproj := semidirectV_mul V H hVH vV 1
        rwa [hv1] at hproj
      have hh_H : semidirectH V H hVH (vV : G) = 1 := by
        have hv1 : ((vV : G) * ((1 : H) : G)) = (vV : G) := by simp
        have hproj := semidirectH_mul V H hVH vV 1
        rwa [hv1] at hproj
      have hsub_v : subV.symm v₀ = vV := by
        apply Subtype.ext
        change me.symm (v₀ : G₀) = (vV : G)
        rw [← hv_eq]
        exact me.symm_apply_apply (vV : G)
      change f (A₀.ρ v₀ 1) = U₀.ρ (Subgroup.inclusion (TauCeti.le_inertia A₀) v₀) (f 1)
      rw [hA₀_apply, hU₀_apply, hme_v, hρVT_apply, hsub_v]
      simp only [hv_V, hh_H]
      have h1T : (⟨1, T.one_mem⟩ : T) = 1 := rfl
      rw [h1T, map_one]
      ext i
      simp [f]
    · have h1 := congrFun (congrArg (fun m ↦ m.hom.hom (1 : ℂ)) hzero) ⟨0, hd_pos⟩
      exact one_ne_zero h1
  have hInd_simple : Simple (TauCeti.indFDRep U₀) :=
    FDRep.simple_indFDRep_of_inertia A₀ U₀ hLies
  have hInd_irr : Representation.IsIrreducible (TauCeti.indFDRep U₀).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.indFDRep U₀)
  have hchar_eq : indSemidirectChar V H hVH φ σ.character =
      fun g ↦ (TauCeti.indFDRep U₀).character (me g) := by
    classical
    ext g
    rw [TauCeti.character_indFDRep_sum_quotient U₀ (me g)]
    let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
    let _ : Fintype (G₀ ⧸ TauCeti.inertia A₀) := Fintype.ofFinite _
    let qEquiv : (H ⧸ T) ≃ (G₀ ⧸ TauCeti.inertia A₀) :=
      { toFun := Quotient.lift (fun h ↦ QuotientGroup.mk (me (h : G))) fun a b hab ↦ by
          have hab' : a⁻¹ * b ∈ T := QuotientGroup.leftRel_apply.mp hab
          rw [QuotientGroup.eq, hInertia]
          refine Subgroup.mem_map.mpr ⟨(a : G)⁻¹ * (b : G), ?_, by simp [map_mul, map_inv]⟩
          change semidirectProjH V H hVH ((a : G)⁻¹ * (b : G)) ∈ T
          have hh : ((a⁻¹ * b : H) : G) = (a : G)⁻¹ * (b : G) := by simp
          have hproj : semidirectProjH V H hVH ((a⁻¹ * b : H) : G) = a⁻¹ * b := by
            change semidirectH V H hVH ((a⁻¹ * b : H) : G) = a⁻¹ * b
            have h1 : ((1 : V) : G) * ((a⁻¹ * b : H) : G) = ((a⁻¹ * b : H) : G) := by simp
            have h2 := semidirectH_mul V H hVH 1 (a⁻¹ * b)
            rwa [h1] at h2
          rw [← hh, hproj]
          exact hab'
        invFun := Quotient.lift (fun x₀ ↦ QuotientGroup.mk (semidirectH V H hVH (me.symm x₀)))
          fun a₀ b₀ hab ↦ by
            have hab' : a₀⁻¹ * b₀ ∈ TauCeti.inertia A₀ := QuotientGroup.leftRel_apply.mp hab
            rw [hInertia] at hab'
            rcases Subgroup.mem_map.mp hab' with ⟨y, hy, hy_eq⟩
            have hy' : me.symm (a₀⁻¹ * b₀) = y := me.symm_apply_eq.mpr hy_eq.symm
            have hmul_a : me.symm (a₀⁻¹ * b₀) = (me.symm a₀)⁻¹ * me.symm b₀ := by
              simp [map_mul, map_inv]
            have hmap : semidirectH V H hVH ((me.symm a₀)⁻¹ * me.symm b₀) =
                (semidirectH V H hVH (me.symm a₀))⁻¹ * semidirectH V H hVH (me.symm b₀) := by
              change semidirectProjH V H hVH ((me.symm a₀)⁻¹ * me.symm b₀) = _
              rw [map_mul, map_inv]
              rfl
            rw [QuotientGroup.eq]
            change (semidirectH V H hVH (me.symm a₀))⁻¹ * semidirectH V H hVH (me.symm b₀) ∈ T
            rw [← hmap, ← hmul_a, hy']
            exact hy
        left_inv := fun q ↦ by
          obtain ⟨h, rfl⟩ := @QuotientGroup.mk_surjective H _ T q
          dsimp
          rw [me.symm_apply_apply]
          have hproj : semidirectH V H hVH (h : G) = h := by
            have hh1 : ((1 : V) : G) * (h : G) = (h : G) := by simp
            simpa [hh1] using semidirectH_mul V H hVH 1 h
          rw [hproj]
        right_inv := fun q ↦ by
          obtain ⟨x₀, rfl⟩ := @QuotientGroup.mk_surjective _ _ (TauCeti.inertia A₀) q
          dsimp
          rw [QuotientGroup.eq, hInertia]
          refine Subgroup.mem_map.mpr
            ⟨(semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀, ?_, ?_⟩
          · change semidirectProjH V H hVH _ ∈ T
            have hmx : me.symm x₀ =
                (semidirectV V H hVH (me.symm x₀) : G) * (semidirectH V H hVH (me.symm x₀) : G) :=
              (semidirectV_mul_semidirectH V H hVH (me.symm x₀)).symm
            have h1 : (semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀ =
                (semidirectH V H hVH (me.symm x₀) : G)⁻¹ * (semidirectV V H hVH (me.symm x₀) : G) *
                  ((semidirectH V H hVH (me.symm x₀) : G)⁻¹)⁻¹ := by
              calc
                (semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀ =
                    (semidirectH V H hVH (me.symm x₀) : G)⁻¹ *
                      ((semidirectV V H hVH (me.symm x₀) : G) *
                        (semidirectH V H hVH (me.symm x₀) : G)) := congrArg _ hmx
                _ = (semidirectH V H hVH (me.symm x₀) : G)⁻¹ *
                      (semidirectV V H hVH (me.symm x₀) : G) *
                      ((semidirectH V H hVH (me.symm x₀) : G)⁻¹)⁻¹ := by group
            have hmemV : (semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀ ∈ V := by
              rw [h1]
              exact ‹V.Normal›.conj_mem _ (semidirectV V H hVH (me.symm x₀)).2 _
            have hproj1 : semidirectProjH V H hVH
                ((semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀) = 1 := by
              change semidirectH V H hVH _ = 1
              have hv1 : ((⟨_, hmemV⟩ : V) : G) * ((1 : H) : G) =
                  (semidirectH V H hVH (me.symm x₀) : G)⁻¹ * me.symm x₀ := by simp
              simpa [hv1] using semidirectH_mul V H hVH ⟨_, hmemV⟩ 1
            rw [hproj1]
            exact T.one_mem
          · simp [map_mul, map_inv] }
    rw [← Equiv.sum_comp qEquiv]
    dsimp [indSemidirectChar]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hrel : ((qEquiv q).out)⁻¹ * me (q.out : G) ∈ TauCeti.inertia A₀ := by
      have hq_mk : (QuotientGroup.mk (qEquiv q).out : G₀ ⧸ TauCeti.inertia A₀) =
          QuotientGroup.mk (me (q.out : G)) := by
        have h_out := Quotient.out_eq' (qEquiv q)
        have h_q : qEquiv q = QuotientGroup.mk (me (q.out : G)) := by
          conv_lhs => rw [← Quotient.out_eq' q]
          rfl
        exact h_out.trans h_q
      rwa [@QuotientGroup.eq G₀ _ (TauCeti.inertia A₀)] at hq_mk
    have hcoset : (qEquiv q).out⁻¹ * me g * (qEquiv q).out ∈ TauCeti.inertia A₀ ↔
        semidirectH V H hVH ((q.out : G)⁻¹ * g * (q.out : G)) ∈ T := by
      have hconj_diff :
          ((qEquiv q).out⁻¹ * me g * (qEquiv q).out) =
            (((qEquiv q).out)⁻¹ * me (q.out : G)) *
              ((me (q.out : G))⁻¹ * me g * me (q.out : G)) *
              (((qEquiv q).out)⁻¹ * me (q.out : G))⁻¹ := by group
      rw [hconj_diff]
      have hnorm_in : (((qEquiv q).out)⁻¹ * me (q.out : G)) *
          ((me (q.out : G))⁻¹ * me g * me (q.out : G)) *
          (((qEquiv q).out)⁻¹ * me (q.out : G))⁻¹ ∈ TauCeti.inertia A₀ ↔
          (me (q.out : G))⁻¹ * me g * me (q.out : G) ∈ TauCeti.inertia A₀ := by
        constructor
        · intro h
          have h' := (TauCeti.inertia A₀).mul_mem
            ((TauCeti.inertia A₀).mul_mem ((TauCeti.inertia A₀).inv_mem hrel) h) hrel
          simpa [mul_assoc] using h'
        · intro h
          exact (TauCeti.inertia A₀).mul_mem ((TauCeti.inertia A₀).mul_mem hrel h)
            ((TauCeti.inertia A₀).inv_mem hrel)
      rw [hnorm_in, hInertia]
      have hme_conj : (me (q.out : G))⁻¹ * me g * me (q.out : G) =
          me ((q.out : G)⁻¹ * g * (q.out : G)) := by simp [map_mul, map_inv]
      rw [hme_conj]
      exact ⟨fun h ↦ by
          rcases Subgroup.mem_map.mp h with ⟨y, hy, hy_eq⟩
          exact me.injective hy_eq ▸ hy,
        fun h ↦ Subgroup.mem_map.mpr ⟨_, h, rfl⟩⟩
    by_cases h1 : (qEquiv q).out⁻¹ * me g * (qEquiv q).out ∈ TauCeti.inertia A₀
    · have h2 : semidirectH V H hVH ((q.out : G)⁻¹ * g * (q.out : G)) ∈ T := hcoset.mp h1
      have h2_VT : (q.out : G)⁻¹ * g * (q.out : G) ∈ VT := h2
      rw [dite_eq_left h1, dite_eq_left h2]
      let c : TauCeti.inertia A₀ := ⟨((qEquiv q).out)⁻¹ * me (q.out : G), hrel⟩
      have hconj_elt : (⟨(qEquiv q).out⁻¹ * me g * (qEquiv q).out, h1⟩ : TauCeti.inertia A₀) =
          c * ⟨(me (q.out : G))⁻¹ * me g * me (q.out : G), by
            rw [hInertia]
            refine Subgroup.mem_map.mpr ⟨(q.out : G)⁻¹ * g * (q.out : G), h2_VT, ?_⟩
            simp [map_mul, map_inv]⟩ * c⁻¹ := by
        apply Subtype.ext
        dsimp [c]
        group
      rw [hconj_elt]
      change _ = Representation.character U₀.ρ
        (c * ⟨(me (q.out : G))⁻¹ * me g * me (q.out : G), _⟩ * c⁻¹)
      rw [Representation.char_conj]
      have hme_elt : meInertia ⟨(me (q.out : G))⁻¹ * me g * me (q.out : G), by
          rw [hInertia]
          refine Subgroup.mem_map.mpr ⟨(q.out : G)⁻¹ * g * (q.out : G), h2_VT, ?_⟩
          simp [map_mul, map_inv]⟩ = ⟨(q.out : G)⁻¹ * g * (q.out : G), h2_VT⟩ := by
        apply Subtype.ext
        change me.symm ((me (q.out : G))⁻¹ * me g * me (q.out : G)) =
          (q.out : G)⁻¹ * g * (q.out : G)
        simp [map_mul, map_inv]
      dsimp [U₀, ρVT, Representation.character]
      rw [hme_elt]
      simp [map_smul, smul_eq_mul]
    · have h2 : ¬ semidirectH V H hVH ((q.out : G)⁻¹ * g * (q.out : G)) ∈ T := mt hcoset.mpr h1
      rw [dite_eq_right h1, dite_eq_right h2]
  let b : Module.Basis (Fin (Module.finrank ℂ (TauCeti.indFDRep U₀))) ℂ (TauCeti.indFDRep U₀) :=
    Module.finBasis ℂ (TauCeti.indFDRep U₀)
  let ρG' : Representation ℂ G
      (Fin (Module.finrank ℂ (TauCeti.indFDRep U₀)) → ℂ) :=
    { toFun := fun g ↦ b.equivFun.toLinearMap ∘ₗ ((TauCeti.indFDRep U₀).ρ (me g)) ∘ₗ
        b.equivFun.symm.toLinearMap
      map_one' := by
        ext v i
        simp [Pi.single_apply, eq_comm]
      map_mul' := fun g₁ g₂ ↦ by
        ext v i
        simp [map_mul] }
  have hρG'_irr : ρG'.IsIrreducible :=
    isIrreducible_conj_equiv me b.equivFun.symm (TauCeti.indFDRep U₀).ρ hInd_irr
  rw [mem_irrSet_iff]
  refine TauCeti.mem_irreducibleCharacters_iff.mpr ⟨_, ρG', hρG'_irr, ?_⟩
  rw [hchar_eq]
  ext g
  dsimp [ρG', Representation.character]
  exact LinearMap.trace_conj' ((TauCeti.indFDRep U₀).ρ (me g)) b.equivFun

/-- The degree of `indSemidirectChar V H hVH φ θ` is `|H : Stab_H(φ)| * charDeg θ`. -/
theorem charDeg_indSemidirectChar (hVH : V.IsComplement' H) (φ : V →* ℂˣ)
    {θ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) → ℂ}
    (hθ : θ ∈ irrSet _) :
    charDeg (indSemidirectChar V H hVH φ θ) =
      (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ).index * charDeg θ := by
  classical
  let _ := conjLinearCharMulAction V H
  let T := MulAction.stabilizer H φ
  let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
  have hirr := indSemidirectChar_mem_irrSet V H hVH φ hθ
  have h1 : indSemidirectChar V H hVH φ θ 1 = (T.index : ℂ) * θ 1 := by
    have hterm : ∀ q : H ⧸ T,
        (if hp : semidirectH V H hVH ((q.out : G)⁻¹ * 1 * (q.out : G)) ∈ T then
          (φ (semidirectV V H hVH ((q.out : G)⁻¹ * 1 * (q.out : G))) : ℂ) *
            θ ⟨semidirectH V H hVH ((q.out : G)⁻¹ * 1 * (q.out : G)), hp⟩
        else 0) = θ 1 := fun q ↦ by
      have hx1 : (q.out : G)⁻¹ * 1 * (q.out : G) = 1 := by group
      have hv1 : semidirectV V H hVH 1 = 1 := by
        have h0 : ((1 : V) : G) * ((1 : H) : G) = 1 := by simp
        simpa [h0] using semidirectV_mul V H hVH 1 1
      have hh1 : semidirectH V H hVH 1 = 1 := by
        have h0 : ((1 : V) : G) * ((1 : H) : G) = 1 := by simp
        simpa [h0] using semidirectH_mul V H hVH 1 1
      simp only [hx1, hv1, hh1, T.one_mem, ↓reduceDIte, map_one, Units.val_one, one_mul]
      rfl
    change (∑ q : H ⧸ T, _) = _
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
    simp [Finset.sum_const, nsmul_eq_mul, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hcast : (charDeg (indSemidirectChar V H hVH φ θ) : ℂ) =
      ((T.index * charDeg θ : ℕ) : ℂ) := by
    rw [natCast_charDeg (mem_irrSet_iff.mp hirr), h1,
      ← natCast_charDeg (mem_irrSet_iff.mp hθ), Nat.cast_mul]
  exact Nat.cast_injective hcast

/-- Orthogonality projection of `indSemidirectChar V H hVH φ θ` against `φ : V →* ℂˣ`:
for `t : Stab_H(φ)`, `∑ v : V, (φ v)⁻¹ * indSemidirectChar ... φ θ (v * t) = |V| * θ t`. -/
theorem sum_inv_mul_indSemidirectChar_eq_of_eq (hVH : V.IsComplement' H) (φ : V →* ℂˣ)
    {θ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) → ℂ}
    (hθ : θ ∈ irrSet _)
    (t : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ)) :
    let _ := conjLinearCharMulAction V H
    let _ : Fintype V := Fintype.ofFinite V
    (∑ v : V, ((φ v)⁻¹ : ℂ) * indSemidirectChar V H hVH φ θ ((v : G) * ((t.1 : H) : G))) =
      (Nat.card V : ℂ) * θ t := by
  classical
  let _ := conjLinearCharMulAction V H
  let T := MulAction.stabilizer H φ
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
  change (∑ v : V, ((φ v)⁻¹ : ℂ) * ∑ q : H ⧸ T, _) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoset_term : ∀ q : H ⧸ T,
      (∑ v : V, ((φ v)⁻¹ : ℂ) *
        if hp : semidirectH V H hVH ((q.out : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (q.out : G)) ∈ T
        then
          (φ (semidirectV V H hVH ((q.out : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (q.out : G))) :
            ℂ) *
            θ ⟨semidirectH V H hVH ((q.out : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (q.out : G)), hp⟩
        else 0) =
      if q = QuotientGroup.mk 1 then (Nat.card V : ℂ) * θ t else 0 := by
    intro q
    let h : H := q.out
    let hconjT : H := h⁻¹ * t.1 * h
    have hx_split : ∀ v : V,
        (h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G) =
          ((⟨(h : G)⁻¹ * (v : G) * (h : G), by
              have hrw : (h : G)⁻¹ * (v : G) * (h : G) =
                  (h : G)⁻¹ * (v : G) * ((h : G)⁻¹)⁻¹ := by group
              rw [hrw]
              exact ‹V.Normal›.conj_mem _ v.2 (h : G)⁻¹⟩ : V) : G) * (hconjT : G) := fun v ↦ by
      dsimp [hconjT]
      group
    have hH_val : ∀ v : V,
        semidirectH V H hVH ((h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G)) = hconjT :=
      fun v ↦ by
        rw [hx_split v, semidirectH_mul]
    have hV_val : ∀ v : V,
        (φ (semidirectV V H hVH ((h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G))) : ℂ) =
          ((h • φ) v : ℂ) := fun v ↦ by
      rw [hx_split v, semidirectV_mul]
      rfl
    change (∑ v : V, ((φ v)⁻¹ : ℂ) *
      if hp : semidirectH V H hVH ((h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G)) ∈ T then
        (φ (semidirectV V H hVH ((h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G))) : ℂ) *
          θ ⟨semidirectH V H hVH ((h : G)⁻¹ * ((v : G) * ((t.1 : H) : G)) * (h : G)), hp⟩
      else 0) = _
    by_cases hmemT : hconjT ∈ T
    · simp only [hH_val, hmemT, ↓reduceDIte, hV_val]
      have hfactor : (∑ v : V, ((φ v)⁻¹ : ℂ) * (((h • φ) v : ℂ) * θ ⟨hconjT, hmemT⟩)) =
          (∑ v : V, ((φ⁻¹ * (h • φ)) v : ℂ)) * θ ⟨hconjT, hmemT⟩ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
          Units.val_inv_eq_inv_val]
        ring
      rw [hfactor]
      split_ifs with hq1
      · have hh_in_T : h ∈ T := by
          have hq_out : (QuotientGroup.mk h : H ⧸ T) = QuotientGroup.mk 1 :=
            (Quotient.out_eq' q).trans hq1
          rw [@QuotientGroup.eq H _ T] at hq_out
          rw [mul_one] at hq_out
          exact T.inv_mem_iff.mp hq_out
        have hstab : φ⁻¹ * (h • φ) = 1 :=
          inv_mul_eq_one.mpr (MulAction.mem_stabilizer_iff.mp hh_in_T).symm
        rw [hstab, sum_mulHom_units_one]
        congr 1
        rcases TauCeti.mem_irreducibleCharacters_iff.mp (mem_irrSet_iff.mp hθ) with ⟨d, σ, -, rfl⟩
        let c : T := ⟨h, hh_in_T⟩
        have ht_conj : (⟨hconjT, hmemT⟩ : T) = c⁻¹ * t * c := by
          apply Subtype.ext
          rfl
        rw [ht_conj]
        have hconj_id : c⁻¹ * t * c = c⁻¹ * t * (c⁻¹)⁻¹ := by group
        rw [hconj_id, σ.char_conj]
      · have hh_not_T : h ∉ T := by
          intro hhT
          apply hq1
          rw [← Quotient.out_eq' q]
          change (QuotientGroup.mk h : H ⧸ T) = QuotientGroup.mk 1
          rw [@QuotientGroup.eq H _ T]
          simpa using T.inv_mem hhT
        have hne1 : φ⁻¹ * (h • φ) ≠ 1 := fun h1 ↦
          hh_not_T (MulAction.mem_stabilizer_iff.mpr
            (mul_left_cancel (a := φ⁻¹) (h1.trans (inv_mul_cancel φ).symm)))
        rw [sum_mulHom_units_of_ne_one V hne1, zero_mul]
    · simp only [hH_val, hmemT, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      symm
      rw [ite_eq_right_iff]
      intro hq1
      exfalso
      have hq_out : (QuotientGroup.mk h : H ⧸ T) = QuotientGroup.mk 1 :=
        (Quotient.out_eq' q).trans hq1
      rw [@QuotientGroup.eq H _ T] at hq_out
      rw [mul_one] at hq_out
      have hh_in_T : h ∈ T := T.inv_mem_iff.mp hq_out
      have hconj_in : hconjT ∈ T :=
        T.mul_mem (T.mul_mem (T.inv_mem hh_in_T) t.2) hh_in_T
      exact hmemT hconj_in
  rw [Finset.sum_congr rfl fun q _ ↦ hcoset_term q]
  simp [Finset.sum_ite_eq']

/-- Orthogonality projection vanishes when `φ₁` and `φ₂` lie in distinct `H`-orbits. -/
theorem sum_inv_mul_indSemidirectChar_eq_zero_of_orbit_ne (hVH : V.IsComplement' H)
    {φ₁ φ₂ : V →* ℂˣ}
    (horb : (let _ := conjLinearCharMulAction V H; MulAction.orbit H φ₁ ≠ MulAction.orbit H φ₂))
    (θ₂ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ₂) → ℂ) :
    let _ := conjLinearCharMulAction V H
    let _ : Fintype V := Fintype.ofFinite V
    (∑ v : V, ((φ₁ v)⁻¹ : ℂ) * indSemidirectChar V H hVH φ₂ θ₂ (v : G)) = 0 := by
  classical
  let _ := conjLinearCharMulAction V H
  let T₂ := MulAction.stabilizer H φ₂
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (H ⧸ T₂) := Fintype.ofFinite (H ⧸ T₂)
  change (∑ v : V, ((φ₁ v)⁻¹ : ℂ) * ∑ q : H ⧸ T₂, _) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  let h : H := q.out
  have hx_split : ∀ v : V,
      (h : G)⁻¹ * (v : G) * (h : G) =
        ((⟨(h : G)⁻¹ * (v : G) * (h : G), by
            have hrw : (h : G)⁻¹ * (v : G) * (h : G) =
                (h : G)⁻¹ * (v : G) * ((h : G)⁻¹)⁻¹ := by group
            rw [hrw]
            exact ‹V.Normal›.conj_mem _ v.2 (h : G)⁻¹⟩ : V) : G) * ((1 : H) : G) := fun v ↦ by
    simp
  have hH_val : ∀ v : V,
      semidirectH V H hVH ((h : G)⁻¹ * (v : G) * (h : G)) = 1 := fun v ↦ by
    rw [hx_split v, semidirectH_mul]
  have hV_val : ∀ v : V,
      (φ₂ (semidirectV V H hVH ((h : G)⁻¹ * (v : G) * (h : G))) : ℂ) =
        ((h • φ₂) v : ℂ) := fun v ↦ by
    rw [hx_split v, semidirectV_mul]
    rfl
  change (∑ v : V, ((φ₁ v)⁻¹ : ℂ) *
    if hp : semidirectH V H hVH ((h : G)⁻¹ * (v : G) * (h : G)) ∈ T₂ then
      (φ₂ (semidirectV V H hVH ((h : G)⁻¹ * (v : G) * (h : G))) : ℂ) *
        θ₂ ⟨semidirectH V H hVH ((h : G)⁻¹ * (v : G) * (h : G)), hp⟩
    else 0) = 0
  simp only [hH_val, T₂.one_mem, ↓reduceDIte, hV_val]
  have hθ1 : θ₂ ⟨1, T₂.one_mem⟩ = θ₂ 1 := rfl
  simp only [hθ1]
  have hfactor : (∑ v : V, ((φ₁ v)⁻¹ : ℂ) * (((h • φ₂) v : ℂ) * θ₂ 1)) =
      (∑ v : V, ((φ₁⁻¹ * (h • φ₂)) v : ℂ)) * θ₂ 1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    ring
  rw [hfactor]
  have hne1 : φ₁⁻¹ * (h • φ₂) ≠ 1 := by
    intro h1
    have heq : h • φ₂ = φ₁ :=
      mul_left_cancel (a := φ₁⁻¹) (h1.trans (inv_mul_cancel φ₁).symm)
    exact horb (MulAction.orbit_eq_iff.mpr ⟨h, heq⟩)
  rw [sum_mulHom_units_of_ne_one V hne1, zero_mul]

/-- Membership of `indSemidirectChar V H hVH φ θ` in `irrSubfieldPPrime k p G` when `V` has
exponent `p` and `k` contains a primitive `p`-th root of unity. -/
theorem indSemidirectChar_mem_irrSubfieldPPrime_iff (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV_exp : ∀ v : V, v ^ p = 1)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k)
    (φ : V →* ℂˣ)
    {θ : (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) → ℂ}
    (hθ : θ ∈ irrSet _) :
    indSemidirectChar V H hVH φ θ ∈ irrSubfieldPPrime k p G ↔
      θ ∈ irrSubfieldPPrime k p (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ) ∧
        ¬ p ∣ (let _ := conjLinearCharMulAction V H; MulAction.stabilizer H φ).index := by
  classical
  let _ := conjLinearCharMulAction V H
  let T := MulAction.stabilizer H φ
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
  have hirr_ind := indSemidirectChar_mem_irrSet V H hVH φ hθ
  have hdeg_ind := charDeg_indSemidirectChar V H hVH φ hθ
  rw [mem_irrSubfieldPPrime_iff, mem_irrSubfieldPPrime_iff, hdeg_ind, hp.dvd_mul, not_or]
  constructor
  · rintro ⟨_, hk_ind, hp_idx, hp_θ⟩
    refine ⟨⟨mem_irrSet_iff.mp hθ, fun t ↦ ?_, hp_θ⟩, hp_idx⟩
    have horth := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH φ hθ t
    have hsum_k : (∑ v : V, ((φ v)⁻¹ : ℂ) *
        indSemidirectChar V H hVH φ θ ((v : G) * ((t.1 : H) : G))) ∈ k := by
      refine k.sum_mem fun v _ ↦ k.mul_mem ?_ (hk_ind _)
      have hφv : (φ v : ℂ) ∈ k := mulHom_units_val_mem_subfield_of_exp V hp hV_exp k hk φ v
      simp [k.inv_mem hφv]
    rw [horth] at hsum_k
    have hcard_k : (Nat.card V : ℂ) ∈ k := by
      simp
    have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hdiv : ((Nat.card V : ℂ) * θ t) / (Nat.card V : ℂ) ∈ k := k.div_mem hsum_k hcard_k
    rwa [mul_div_cancel_left₀ _ hcard_ne] at hdiv
  · rintro ⟨⟨_, hk_θ, hp_θ⟩, hp_idx⟩
    refine ⟨mem_irrSet_iff.mp hirr_ind, fun g ↦ ?_, hp_idx, hp_θ⟩
    simp only [indSemidirectChar]
    refine k.sum_mem fun q _ ↦ ?_
    split_ifs with hpT
    · exact k.mul_mem (mulHom_units_val_mem_subfield_of_exp V hp hV_exp k hk φ _) (hk_θ _)
    · exact k.zero_mem

/-- Bijective parameterization of `irrSet G` by pairs `(ω, θ)` where `ω` ranges over the
`H`-orbits on `V →* ℂˣ` and `θ ∈ irrSet (Stab_H(Quotient.out ω))`. -/
theorem irrSet_eq_image_sigma_indSemidirectChar [IsMulCommutative V] (hVH : V.IsComplement' H) :
    let _ := conjLinearCharMulAction V H
    let _ : Fintype (Quotient (MulAction.orbitRel H (V →* ℂˣ))) :=
      @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
    irrSet G =
      by classical
      exact Finset.univ.image (fun p : (ω : Quotient (MulAction.orbitRel H (V →* ℂˣ))) ×
          irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
        indSemidirectChar V H hVH (Quotient.out p.1) p.2.1) := by
  classical
  let _ := conjLinearCharMulAction V H
  let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
  have hfin_hom : Finite (V →* ℂˣ) := by
    have hcard : Nat.card (V →* ℂˣ) = Nat.card V := card_mulHom_units_eq_card V
    exact Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype V := Fintype.ofFinite V
  let f : (p : (ω : Ω) × irrSet (MulAction.stabilizer H (Quotient.out ω))) → (G → ℂ) :=
    fun p ↦ indSemidirectChar V H hVH (Quotient.out p.1) p.2.1
  have hf_mem : ∀ p, f p ∈ irrSet G := fun p ↦
    indSemidirectChar_mem_irrSet V H hVH (Quotient.out p.1) p.2.2
  have hf_inj : Function.Injective f := by
    rintro ⟨ω₁, θ₁, hθ₁⟩ ⟨ω₂, θ₂, hθ₂⟩ heq
    have hω : ω₁ = ω₂ := by
      by_contra hne
      have horb : MulAction.orbit H (Quotient.out ω₁) ≠ MulAction.orbit H (Quotient.out ω₂) := by
        intro horb_eq
        obtain ⟨h, hh⟩ := MulAction.orbit_eq_iff.mp horb_eq
        apply hne
        rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂]
        exact Quotient.sound' ⟨h, hh⟩
      have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ 1
      have horth2 := sum_inv_mul_indSemidirectChar_eq_zero_of_orbit_ne V H hVH horb θ₂
      have hsum_eq :
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₁) θ₁
              ((v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G))) =
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₂) θ₂ (v : G)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hv1 : (v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G) =
            (v : G) := by simp
        have heq' := congrFun heq (v : G)
        dsimp [f] at heq'
        rw [hv1, heq']
      rw [horth1, horth2] at hsum_eq
      have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hθ1_one : θ₁ 1 = 0 := (mul_eq_zero.mp hsum_eq).resolve_left hcard_ne
      have hdeg_pos : 0 < charDeg θ₁ := charDeg_pos (mem_irrSet_iff.mp hθ₁)
      have hdeg_zero : (charDeg θ₁ : ℂ) = 0 := by
        rw [natCast_charDeg (mem_irrSet_iff.mp hθ₁), hθ1_one]
      exact hdeg_pos.ne' (Nat.cast_injective (hdeg_zero.trans Nat.cast_zero.symm))
    subst hω
    suffices hθ_eq : θ₁ = θ₂ by
      subst hθ_eq
      rfl
    ext t
    have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ t
    have horth2 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₂ t
    have hsum_eq :
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₁ ((v : G) * ((t.1 : H) : G))) =
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₂ ((v : G) * ((t.1 : H) : G))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq' := congrFun heq ((v : G) * ((t.1 : H) : G))
      dsimp [f] at heq'
      rw [heq']
    rw [horth1, horth2] at hsum_eq
    have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact mul_left_cancel₀ hcard_ne hsum_eq
  let img := Finset.univ.image f
  have hsub : img ⊆ irrSet G := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨p, _, rfl⟩
    exact hf_mem p
  have hsum_img : ∑ χ ∈ img, charDeg χ ^ 2 = Nat.card G := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab), Fintype.sum_sigma]
    have horb_sum : ∀ ω : Ω,
        (∑ θ : irrSet (MulAction.stabilizer H (Quotient.out ω)),
          charDeg (f ⟨ω, θ⟩) ^ 2) =
        Nat.card (MulAction.orbit H (Quotient.out ω)) * Nat.card H := fun ω ↦ by
      let T := MulAction.stabilizer H (Quotient.out ω)
      have hterm : ∀ θ : irrSet T,
          charDeg (f ⟨ω, θ⟩) ^ 2 = T.index ^ 2 * charDeg θ.1 ^ 2 := fun θ ↦ by
        dsimp [f]
        rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω) θ.2]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_T : ∑ θ : irrSet T, charDeg θ.1 ^ 2 = Nat.card T := by
        rw [Finset.sum_coe_sort (irrSet T) (fun χ ↦ charDeg χ ^ 2)]
        exact sum_charDeg_sq_eq_card T
      rw [hsum_T]
      have horb_card : Nat.card (MulAction.orbit H (Quotient.out ω)) = T.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Quotient.out ω))
      rw [horb_card]
      calc
        T.index ^ 2 * Nat.card T = T.index * (Nat.card T * T.index) := by ring
        _ = T.index * Nat.card H := by rw [T.card_mul_index]
    simp_rw [horb_sum, ← Finset.sum_mul]
    have horb_total : ∑ ω : Ω, Nat.card (MulAction.orbit H (Quotient.out ω)) =
        Nat.card (V →* ℂˣ) := by
      let _ : Fintype (V →* ℂˣ) := Fintype.ofFinite (V →* ℂˣ)
      have hbij : (Σ ω : Ω, MulAction.orbit H (Quotient.out ω)) ≃ (V →* ℂˣ) :=
        { toFun p := p.2.1
          invFun φ := ⟨Quotient.mk'' φ, ⟨φ, by
            obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' φ : Ω))
            refine ⟨h⁻¹, ?_⟩
            dsimp only
            rw [← hh, inv_smul_smul]⟩⟩
          left_inv := by
            rintro ⟨ω, φ, hφ⟩
            have hq : (Quotient.mk'' φ : Ω) = ω :=
              (Quotient.sound' hφ).trans (Quotient.out_eq' ω)
            subst hq
            rfl
          right_inv _ := rfl }
      have hcard_sigma := Nat.card_congr hbij
      rw [Nat.card_sigma] at hcard_sigma
      exact hcard_sigma
    rw [horb_total, card_mulHom_units_eq_card V, card_eq_mul_of_isComplement' V H hVH]
  have hsum_all := sum_charDeg_sq_eq_card G
  have hsdiff : irrSet G \ img = ∅ := by
    by_contra hne
    obtain ⟨χ₀, hχ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hsplit : ∑ χ ∈ irrSet G, charDeg χ ^ 2 =
        (∑ χ ∈ img, charDeg χ ^ 2) + ∑ χ ∈ irrSet G \ img, charDeg χ ^ 2 := by
      rw [add_comm, Finset.sum_sdiff hsub]
    have hpos_χ₀ : 1 ≤ charDeg χ₀ ^ 2 := by
      have hp := charDeg_pos (mem_irrSet_iff.mp (Finset.mem_sdiff.mp hχ₀).1)
      nlinarith
    have hpos_rem : 1 ≤ ∑ χ ∈ irrSet G \ img, charDeg χ ^ 2 :=
      le_trans hpos_χ₀
        (Finset.single_le_sum (f := fun χ ↦ charDeg χ ^ 2) (fun _ _ ↦ Nat.zero_le _) hχ₀)
    omega
  exact (Finset.sdiff_eq_empty_iff_subset.mp hsdiff).antisymm hsub

end InducedSemidirect

end Papers.arxiv_2203_12704

end
