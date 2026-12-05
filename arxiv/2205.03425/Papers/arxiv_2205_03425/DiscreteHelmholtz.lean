module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.AntisymmetricBasis
public import Papers.arxiv_2205_03425.ScarBasisActions
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Translation Action and Discrete Helmholtz / Laplacian Reduction on Scar Subspaces

Formalization of lattice translation on `scarBasisKet`, translation invariance of
`scarSubspace colors`, the discrete Laplacian `scarLaplacian` on `SiteConfig L n`, the exact
Helmholtz equivalence `\eqref{eq:eig}` $\leftrightarrow$ `\eqref{eq:reccur}`, and the
non-adjacent (`\eqref{eq:nonadjhm}`) and contiguous-string (`\eqref{eq:adjdelt}`) Laplacian
formulas under standard Lean axioms.

## Main declarations

- **Translation action on `scarBasisKet`**: `translateSiteConfig`,
  `mem_range_translateSiteConfig_iff`, `translationOp_scarBasisKet`,
  `translationOp_mapsTo_scarSubspace`.
- **Discrete Helmholtz and Laplacian reductions**: `bondPhase`, `scarBondLaplacian`,
  `scarLaplacian`, `hamiltonian_scarState`, `hamiltonian_scarState_eq_smul_iff`,
  `scarLaplacian_eq_endpoint_sum`, `scarLaplacian_of_nonAdjacent`,
  `scarLaplacian_contiguousStrings`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`),
  Section III.A (`\eqref{eq:eig}`–`\eqref{eq:adjdelt}`, lines 159–190).

## Formalization notes

None in this module beyond the boundary-phase note recorded in `ScarBasisActions.lean`.
-/

public section

namespace Papers.arxiv_2205_03425

private def finCastOrderIsoH {a b : ℕ} (h : a = b) : Fin a ≃o Fin b where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

/-! ### 1. Translation action on `scarBasisKet` and `scarSubspace` -/

/-- Cyclic lattice shift $i \mapsto i + 1$ on ordered $n$-site configurations. -/
def translateSiteConfig {L n : ℕ} [NeZero L] (I : SiteConfig L n) : SiteConfig L n :=
  ((Finset.univ.image I).image (Equiv.addRight (1 : Fin L))).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (Equiv.addRight (1 : Fin L)).injective,
      Finset.card_image_of_injective _ I.injective, Finset.card_fin])

/-- Characterization of the occupied site range of `translateSiteConfig I`. -/
theorem mem_range_translateSiteConfig_iff {L n : ℕ} [NeZero L] (I : SiteConfig L n) (x : Fin L) :
    x ∈ Set.range (translateSiteConfig I) ↔ x - 1 ∈ Set.range I := by
  rw [translateSiteConfig, Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Set.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by
      have : y + 1 = x := hxy
      simpa [← this] using hy,
    fun hx ↦ ⟨x - 1, hx, sub_add_cancel x 1⟩⟩

/-- Exact action of the periodic translation operator `translationOp L N` on `scarBasisKet`:
shifts `I` to `translateSiteConfig I` with sign $(-1)^{L-1}$ when $L - 1 \notin \mathrm{range}\, I$
and $(-1)^{L-1} (-1)^{n-1}$ when $L - 1 \in \mathrm{range}\, I$. -/
theorem translationOp_scarBasisKet {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) :
    translationOp L N (scarBasisKet colors I) =
      (if (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I then
        (-1 : ℂ) ^ (L - 1) * (-1 : ℂ) ^ (n - 1)
      else
        (-1 : ℂ) ^ (L - 1)) • scarBasisKet colors (translateSiteConfig I) := by
  classical
  have hpos : 0 < L := NeZero.pos L
  set jLast : Fin L := ⟨L - 1, Nat.sub_lt hpos Nat.one_pos⟩
  set J := translateSiteConfig I
  have hπ : ∀ c : Fin L → Fin N,
      translationOp L N (basisKet c) = basisKet (c ∘ Equiv.subRight (1 : Fin L)) :=
    fun c ↦ translationOp_basisKet L N c
  conv_lhs => rw [scarBasisKet_def]
  rw [map_sum]
  simp_rw [map_smul, hπ]
  by_cases hlast : jLast ∈ Set.range I
  · simp only [hlast, ↓reduceIte]
    rcases hlast with ⟨aMax, haMax⟩
    cases n with
    | zero => exact Fin.elim0 aMax
    | succ m =>
      have haLast : aMax = Fin.last m := by
        by_contra hne
        have hval := I.strictMono (lt_of_le_of_ne (Fin.le_last aMax) hne)
        have hb : (I (Fin.last m) : ℕ) < L := (I (Fin.last m)).2
        rw [haMax] at hval; change L - 1 < (I (Fin.last m) : ℕ) at hval; omega
      subst haLast
      have hJ_eq : (Fin.cons (0 : Fin L) (fun c : Fin m ↦ I c.castSucc + 1) :
          Fin (m + 1) → Fin L) = J := by
        refine Finset.orderEmbOfFin_unique
          (f := Fin.cons (0 : Fin L) (fun c : Fin m ↦ I c.castSucc + 1))
          _ (fun b ↦ ?_) (fun b₁ b₂ hb ↦ ?_)
        · simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine Fin.cases ?_ (fun c ↦ ?_) b
          · exact ⟨I (Fin.last m), ⟨Fin.last m, rfl⟩, by
              rw [Fin.cons_zero, haMax]; change jLast + 1 = 0; exact fin_last_add_one_eq_zero L⟩
          · exact ⟨I c.castSucc, ⟨c.castSucc, rfl⟩, by simp⟩
        · have hlt_last : ∀ c : Fin m, (I c.castSucc : ℕ) + 1 < L := fun c ↦ by
            have := I.strictMono (Fin.castSucc_lt_last c)
            rw [haMax] at this; change (I c.castSucc : ℕ) < L - 1 at this; omega
          refine Fin.cases (fun b₂ h ↦ ?_) (fun c₁ b₂ h ↦ ?_) b₁ b₂ hb
          · refine Fin.cases (fun h' ↦ False.elim (lt_irrefl _ h')) (fun c₂ _ ↦ ?_) b₂ h
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.lt_def, Fin.val_zero,
              Fin.val_add_one_of_lt' (hlt_last c₂)]
            omega
          · refine Fin.cases (fun h' ↦ False.elim (Nat.not_lt_zero _ h')) (fun c₂ hlt ↦ ?_) b₂ h
            simp only [Fin.cons_succ, Fin.lt_def, Fin.val_add_one_of_lt' (hlt_last c₁),
              Fin.val_add_one_of_lt' (hlt_last c₂)]
            have := I.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hlt))
            omega
      rw [sum_scarConfig_comp_perm colors I J (Equiv.subRight (1 : Fin L)) 1]
      · have hsumI : (∑ b : Fin (m + 1), ((I b : ℕ) + 1)) =
            (∑ c : Fin m, ((I c.castSucc : ℕ) + 1)) + L := by
          rw [Fin.sum_univ_castSucc, haMax]
          have : (jLast : ℕ) + 1 = L := by change (L - 1) + 1 = L; omega
          rw [this]
        have hsumJ : (∑ b : Fin (m + 1), ((J b : ℕ) + 1)) =
            1 + ((∑ c : Fin m, ((I c.castSucc : ℕ) + 1)) + m) := by
          rw [Fin.sum_univ_succ, ← hJ_eq]
          simp only [Fin.cons_zero, Fin.val_zero, zero_add, Fin.cons_succ]
          congr 1
          have hstep : ∀ c : Fin m, ((I c.castSucc + 1 : Fin L) : ℕ) + 1 =
              ((I c.castSucc : ℕ) + 1) + 1 := fun c ↦ by
            have := I.strictMono (Fin.castSucc_lt_last c)
            rw [haMax] at this; change (I c.castSucc : ℕ) < L - 1 at this
            rw [Fin.val_add_one_of_lt' (by omega)]
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            mul_one]
        simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, scarSign_def, hsumI,
          hsumJ, Nat.add_sub_cancel]
        congr 1
        set S := ∑ c : Fin m, ((I c.castSucc : ℕ) + 1)
        rw [← pow_add, ← pow_add]
        have hexp : (S + L) + (1 + (S + m)) + ((L - 1) + m) = 2 * (S + L + m) := by omega
        calc (-1 : ℂ) ^ ((S + L) + (1 + (S + m)))
            = (-1 : ℂ) ^ ((S + L) + (1 + (S + m))) *
                ((-1 : ℂ) ^ ((L - 1) + m) * (-1 : ℂ) ^ ((L - 1) + m)) := by
                  rw [← pow_add, ← two_mul, pow_mul]; norm_num
          _ = (-1 : ℂ) ^ (((S + L) + (1 + (S + m))) + ((L - 1) + m)) *
                (-1 : ℂ) ^ ((L - 1) + m) := by rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℂ) ^ ((L - 1) + m) := by rw [hexp, pow_mul]; norm_num
      · intro x
        simp only [mem_complSites_iff, Equiv.subRight_apply]
        change x - 1 ∉ Set.range I ↔ x ∉ Set.range (translateSiteConfig I)
        rw [mem_range_translateSiteConfig_iff]
      · have h0_memJ : (0 : Fin L) ∈ Set.range J := by
          change (0 : Fin L) ∈ Set.range (translateSiteConfig I)
          rw [mem_range_translateSiteConfig_iff]
          have : (0 : Fin L) - 1 = jLast := (eq_sub_of_add_eq (fin_last_add_one_eq_zero L)).symm
          rw [this]; exact ⟨Fin.last m, haMax⟩
        have hiso : (fun k : Fin (L - (m + 1)) ↦ (complSiteIso J k : Fin L) - 1) =
            (fun k : Fin (L - (m + 1)) ↦ (complSiteIso I k : Fin L)) := by
          have hcoeI : (fun k : Fin (L - (m + 1)) ↦ (complSiteIso I k : Fin L)) =
              (complSites I).orderEmbOfFin (card_complSites I) :=
            funext fun k ↦ coe_complSiteIso_apply I k
          rw [hcoeI]
          refine Finset.orderEmbOfFin_unique
            (f := fun k : Fin (L - (m + 1)) ↦ (complSiteIso J k : Fin L) - 1)
            (card_complSites I) (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
          · have hkJ : (complSiteIso J k : Fin L) ∉ Set.range J :=
              mem_complSites_iff.mp (complSiteIso J k).2
            rw [mem_complSites_iff]
            change (complSiteIso J k : Fin L) ∉ Set.range (translateSiteConfig I) at hkJ
            rwa [mem_range_translateSiteConfig_iff] at hkJ
          · have hne1 : (complSiteIso J k₁ : Fin L) ≠ 0 := fun h ↦
              mem_complSites_iff.mp (complSiteIso J k₁).2 (h ▸ h0_memJ)
            have hne2 : (complSiteIso J k₂ : Fin L) ≠ 0 := fun h ↦
              mem_complSites_iff.mp (complSiteIso J k₂).2 (h ▸ h0_memJ)
            have hv1 : (((complSiteIso J k₁ : Fin L) - 1 : Fin L) : ℕ) =
                ((complSiteIso J k₁ : Fin L) : ℕ) - 1 := by
              have : (complSiteIso J k₁ : Fin L) =
                  ((complSiteIso J k₁ : Fin L) - 1) + 1 := (sub_add_cancel _ 1).symm
              have hlt' : (((complSiteIso J k₁ : Fin L) - 1 : Fin L) : ℕ) + 1 < L := by
                by_contra hge
                have heq : ((complSiteIso J k₁ : Fin L) - 1 : Fin L) = jLast :=
                  Fin.ext (by have := ((complSiteIso J k₁ : Fin L) - 1).2; change _ = L - 1; omega)
                rw [heq, fin_last_add_one_eq_zero L] at this
                exact hne1 this
              have hv := congrArg Fin.val this
              rw [Fin.val_add_one_of_lt' hlt'] at hv; omega
            have hv2 : (((complSiteIso J k₂ : Fin L) - 1 : Fin L) : ℕ) =
                ((complSiteIso J k₂ : Fin L) : ℕ) - 1 := by
              have : (complSiteIso J k₂ : Fin L) =
                  ((complSiteIso J k₂ : Fin L) - 1) + 1 := (sub_add_cancel _ 1).symm
              have hlt' : (((complSiteIso J k₂ : Fin L) - 1 : Fin L) : ℕ) + 1 < L := by
                by_contra hge
                have heq : ((complSiteIso J k₂ : Fin L) - 1 : Fin L) = jLast :=
                  Fin.ext (by have := ((complSiteIso J k₂ : Fin L) - 1).2; change _ = L - 1; omega)
                rw [heq, fin_last_add_one_eq_zero L] at this
                exact hne2 this
              have hv := congrArg Fin.val this
              rw [Fin.val_add_one_of_lt' hlt'] at hv; omega
            have hlt : ((complSiteIso J k₁ : Fin L) : ℕ) < ((complSiteIso J k₂ : Fin L) : ℕ) :=
              (complSiteIso J).strictMono hk
            have hpos1 : 0 < ((complSiteIso J k₁ : Fin L) : ℕ) :=
              Nat.pos_of_ne_zero fun h ↦ hne1 (Fin.ext h)
            have hpos2 : 0 < ((complSiteIso J k₂ : Fin L) : ℕ) :=
              Nat.pos_of_ne_zero fun h ↦ hne2 (Fin.ext h)
            simp only [Fin.lt_def, hv1, hv2]; omega
        intro k
        simpa using congrFun hiso k
  · simp only [hlast, ↓reduceIte]
    have hlt_all : ∀ a : Fin n, (I a : ℕ) + 1 < L := fun a ↦ by
      have hne : I a ≠ jLast := fun h ↦ hlast ⟨a, h⟩
      have hb := (I a).2
      have hnv : (I a : ℕ) ≠ L - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hJ_eq : (fun a : Fin n ↦ I a + 1) = J := by
      refine Finset.orderEmbOfFin_unique
        (f := fun a : Fin n ↦ I a + 1) _ (fun a ↦ ?_) (fun a₁ a₂ ha ↦ ?_)
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨I a, ⟨a, rfl⟩, rfl⟩
      · simp only [Fin.lt_def, Fin.val_add_one_of_lt' (hlt_all a₁),
          Fin.val_add_one_of_lt' (hlt_all a₂)]
        exact Nat.add_lt_add_right (I.strictMono ha) 1
    have hcLast : jLast ∈ complSites I := mem_complSites_iff.mpr hlast
    have hcm_pos : 0 < L - n := by
      rw [← card_complSites I]; exact Finset.card_pos.mpr ⟨jLast, hcLast⟩
    obtain ⟨k, hk⟩ : ∃ k, L - n = k + 1 := ⟨L - n - 1, by omega⟩
    let eCast : Fin (L - n) ≃ Fin (k + 1) := finCongr hk
    let τ : Equiv.Perm (Fin (L - n)) := (eCast.trans (finRotate (k + 1)).symm).trans eCast.symm
    rw [sum_scarConfig_comp_perm colors I J (Equiv.subRight (1 : Fin L)) τ]
    · have hsign_τ : Equiv.Perm.sign τ = (-1) ^ k := by
        have hτ : τ = Equiv.permCongr eCast.symm (finRotate (k + 1)).symm := by
          ext x; simp [τ]
        rw [hτ, Equiv.Perm.sign_permCongr]
        change Equiv.Perm.sign ((finRotate (k + 1))⁻¹) = (-1) ^ k
        rw [Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel]
      have hsumJ : (∑ a : Fin n, ((J a : ℕ) + 1)) = (∑ a : Fin n, ((I a : ℕ) + 1)) + n := by
        have hstep : ∀ a : Fin n, ((J a : ℕ) + 1) = ((I a : ℕ) + 1) + 1 := fun a ↦ by
          rw [← congrFun hJ_eq a, Fin.val_add_one_of_lt' (hlt_all a)]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          mul_one]
      congr 1
      rw [hsign_τ, scarSign_def, scarSign_def, hsumJ, cast_units_neg_one_pow, ← pow_add,
        ← pow_add]
      have hn_le : n ≤ L := le_of_siteConfig I
      set S := ∑ a : Fin n, ((I a : ℕ) + 1)
      have hexp : k + S + (S + n) + (L - 1) = 2 * (S + (L - 1)) := by omega
      calc (-1 : ℂ) ^ (k + S + (S + n))
          = (-1 : ℂ) ^ (k + S + (S + n)) * ((-1 : ℂ) ^ (L - 1) * (-1 : ℂ) ^ (L - 1)) := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
        _ = (-1 : ℂ) ^ (k + S + (S + n) + (L - 1)) * (-1 : ℂ) ^ (L - 1) := by
              rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℂ) ^ (L - 1) := by rw [hexp, pow_mul]; norm_num
    · intro x
      simp only [mem_complSites_iff, Equiv.subRight_apply]
      change x - 1 ∉ Set.range I ↔ x ∉ Set.range (translateSiteConfig I)
      rw [mem_range_translateSiteConfig_iff]
    · have h0_sub : (0 : Fin L) - 1 = jLast :=
        (eq_sub_of_add_eq (fin_last_add_one_eq_zero L)).symm
      have h0_memJ : (0 : Fin L) ∈ complSites J := by
        rw [mem_complSites_iff]; change (0 : Fin L) ∉ Set.range (translateSiteConfig I)
        rw [mem_range_translateSiteConfig_iff, h0_sub]; exact hlast
      let isoI : Fin (k + 1) ≃o complSites I :=
        (finCastOrderIsoH hk).symm.trans (complSiteIso I)
      let isoJ : Fin (k + 1) ≃o complSites J :=
        (finCastOrderIsoH hk).symm.trans (complSiteIso J)
      have hJ_zero : (isoJ 0 : Fin L) = 0 := by
        obtain ⟨r, hr⟩ := isoJ.surjective ⟨0, h0_memJ⟩
        have hr0 : r = 0 := by
          by_contra hne
          have hlt := isoJ.strictMono (Fin.pos_iff_ne_zero.mpr hne)
          have h1 : (isoJ r : Fin L) = 0 := congrArg Subtype.val hr
          rw [Subtype.mk_lt_mk, h1] at hlt
          exact Nat.not_lt_zero _ hlt
        subst hr0; exact congrArg Subtype.val hr
      have hval_sub : ∀ c : Fin k, (((isoJ c.succ : Fin L) - 1 : Fin L) : ℕ) =
          ((isoJ c.succ : Fin L) : ℕ) - 1 := fun c ↦ by
        have hne0 : (isoJ c.succ : Fin L) ≠ 0 := fun h ↦
          (Fin.succ_ne_zero c) (isoJ.injective (Subtype.ext (h.trans hJ_zero.symm)))
        have hid : (isoJ c.succ : Fin L) = ((isoJ c.succ : Fin L) - 1) + 1 :=
          (sub_add_cancel _ 1).symm
        have hlt' : (((isoJ c.succ : Fin L) - 1 : Fin L) : ℕ) + 1 < L := by
          by_contra hge
          have heq : ((isoJ c.succ : Fin L) - 1 : Fin L) = jLast :=
            Fin.ext (by have := ((isoJ c.succ : Fin L) - 1).2; change _ = L - 1; omega)
          rw [heq, fin_last_add_one_eq_zero L] at hid
          exact hne0 hid
        have hv := congrArg Fin.val hid
        rw [Fin.val_add_one_of_lt' hlt'] at hv; omega
      have hg_eq : (Fin.snoc (fun c : Fin k ↦ (isoJ c.succ : Fin L) - 1) jLast :
          Fin (k + 1) → Fin L) = fun r ↦ (isoI r : Fin L) := by
        have hisoI : (fun r : Fin (k + 1) ↦ (isoI r : Fin L)) =
            (complSites I).orderEmbOfFin ((card_complSites I).trans hk) :=
          Finset.orderEmbOfFin_unique (f := fun r : Fin (k + 1) ↦ (isoI r : Fin L)) _
            (fun r ↦ (isoI r).2) (fun r₁ r₂ hr ↦ isoI.strictMono hr)
        rw [hisoI]
        refine Finset.orderEmbOfFin_unique
          (f := Fin.snoc (fun c : Fin k ↦ (isoJ c.succ : Fin L) - 1) jLast)
          _ (fun r ↦ ?_) (fun r₁ r₂ hr ↦ ?_)
        · refine Fin.lastCases (by simp [hcLast]) (fun c ↦ ?_) r
          simp only [Fin.snoc_castSucc, mem_complSites_iff]
          have hcJ := mem_complSites_iff.mp (isoJ c.succ).2
          change (isoJ c.succ : Fin L) ∉ Set.range (translateSiteConfig I) at hcJ
          rwa [mem_range_translateSiteConfig_iff] at hcJ
        · refine Fin.lastCases (fun b₂ h ↦ False.elim (Nat.not_lt.mpr (Fin.le_last b₂) h))
            (fun c₁ b₂ h ↦ ?_) r₁ r₂ hr
          refine Fin.lastCases (fun _ ↦ ?_) (fun c₂ hlt ↦ ?_) b₂ h
          · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def, hval_sub c₁]
            have hb := (isoJ c₁.succ : Fin L).2
            have hgt0 : 0 < ((isoJ c₁.succ : Fin L) : ℕ) := by
              have := isoJ.strictMono (Fin.succ_pos c₁)
              rwa [Subtype.mk_lt_mk, hJ_zero] at this
            change ((isoJ c₁.succ : Fin L) : ℕ) - 1 < L - 1; omega
          · simp only [Fin.snoc_castSucc, Fin.lt_def, hval_sub c₁, hval_sub c₂]
            have hlt' := isoJ.strictMono
              (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hlt))
            have hgt0 : 0 < ((isoJ c₁.succ : Fin L) : ℕ) := by
              have := isoJ.strictMono (Fin.succ_pos c₁)
              rwa [Subtype.mk_lt_mk, hJ_zero] at this
            rw [Subtype.mk_lt_mk, Fin.lt_def] at hlt'; omega
      intro r
      let r' : Fin (k + 1) := eCast r
      have hrJ : (complSiteIso J r : Fin L) = (isoJ r' : Fin L) := rfl
      have hrI : (complSiteIso I (τ r) : Fin L) =
          (isoI ((finRotate (k + 1)).symm r') : Fin L) := rfl
      simp only [Equiv.subRight_apply]
      rw [hrJ, hrI, ← congrFun hg_eq ((finRotate (k + 1)).symm r')]
      refine Fin.cases ?_ (fun c ↦ ?_) r'
      · have hrot0 : (finRotate (k + 1)).symm 0 = Fin.last k :=
          (finRotate (k + 1)).symm_apply_eq.mpr (by rw [finRotate_last])
        rw [hJ_zero, h0_sub, hrot0, Fin.snoc_last]
      · have hrotS : (finRotate (k + 1)).symm c.succ = c.castSucc :=
          (finRotate (k + 1)).symm_apply_eq.mpr
            (Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_lt_last c).ne).symm)
        rw [hrotS, Fin.snoc_castSucc]

/-- Periodic lattice translation leaves `scarSubspace colors` invariant. -/
theorem translationOp_mapsTo_scarSubspace {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Set.MapsTo (translationOp L N) (scarSubspace colors) (scarSubspace colors) := by
  intro ψ hψ
  rw [SetLike.mem_coe, scarSubspace_def] at hψ
  change translationOp L N ψ ∈ scarSubspace colors
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨I, rfl⟩
    rw [translationOp_scarBasisKet]
    exact Submodule.smul_mem _ _
      (scarSubspace_def colors ▸ Submodule.subset_span ⟨translateSiteConfig I, rfl⟩)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-! ### 2. Discrete Helmholtz / Laplacian reduction -/

/-- Bond hopping phase: $+1$ on interior bonds $(j : \mathbb{N}) + 1 < L$ and $(-1)^{n-1}$ on the
periodic wrap-around bond $j = L - 1$. -/
def bondPhase {L : ℕ} (hL : 2 ≤ L) (n : ℕ) (j : Fin L) : ℂ :=
  if j = ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ then (-1 : ℂ) ^ (n - 1) else 1

/-- Unfolded formula for `bondPhase`. -/
theorem bondPhase_def {L : ℕ} (hL : 2 ≤ L) (n : ℕ) (j : Fin L) :
    bondPhase hL n j =
      if j = ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ then (-1 : ℂ) ^ (n - 1)
      else 1 := by
  rfl

/-- Single-bond contribution to the discrete Laplacian `scarLaplacian` on bond $(j, j + 1)$. -/
noncomputable def scarBondLaplacian {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) (j : Fin L) : ℂ :=
  if j ∈ Finset.univ.image I then
    if j + 1 ∈ Finset.univ.image I then
      -(2 + 2 * (Δ : ℂ)) * w I
    else
      bondPhase hL n j * w (bondSwapConfig j I) - w I
  else
    if j + 1 ∈ Finset.univ.image I then
      bondPhase hL n j * w (bondSwapConfig j I) - w I
    else
      0

/-- Unfolded formula for `scarBondLaplacian`. -/
theorem scarBondLaplacian_def {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) (j : Fin L) :
    scarBondLaplacian hL Δ w I j =
      if j ∈ Finset.univ.image I then
        if j + 1 ∈ Finset.univ.image I then
          -(2 + 2 * (Δ : ℂ)) * w I
        else
          bondPhase hL n j * w (bondSwapConfig j I) - w I
      else
        if j + 1 ∈ Finset.univ.image I then
          bondPhase hL n j * w (bondSwapConfig j I) - w I
        else
          0 := by
  rfl

/-- Discrete Laplacian $\nabla^2 w_I$ on `SiteConfig L n`
(`\eqref{eq:reccur}`–`\eqref{eq:adjdelt}`), defined as the sum of nearest-neighbor bond
contributions around the chain. -/
noncomputable def scarLaplacian {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) : ℂ :=
  ∑ j : Fin L, scarBondLaplacian hL Δ w I j

/-- Unfolded sum formula for `scarLaplacian`. -/
theorem scarLaplacian_def {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) :
    scarLaplacian hL Δ w I = ∑ j : Fin L, scarBondLaplacian hL Δ w I j := by
  rfl

private lemma mem_image_iff_mem_range {L n : ℕ} (I : SiteConfig L n) (j : Fin L) :
    j ∈ Finset.univ.image I ↔ j ∈ Set.range I := by
  simp

private lemma bondOp_scarState_eq {L N n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (w : SiteConfig L n → ℂ) (j : Fin L) :
    (transpositionOp L N j + (2 * (Δ : ℂ)) • anisotropyOp L N j) (scarState colors w) =
      ∑ I : SiteConfig L n, (-scarBondLaplacian hL Δ w I j - w I) • scarBasisKet colors I := by
  classical
  rw [scarState_def, map_sum]
  let e : SiteConfig L n ≃ SiteConfig L n :=
    { toFun := bondSwapConfig j
      invFun := bondSwapConfig j
      left_inv := bondSwapConfig_bondSwapConfig j
      right_inv := bondSwapConfig_bondSwapConfig j }
  have hjLast_iff : ¬ ((j : ℕ) + 1 < L) ↔
      j = ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ := by
    constructor
    · intro h; ext; change (j : ℕ) = L - 1; have := j.2; omega
    · rintro rfl; change ¬ (L - 1 + 1 < L); omega
  have hsingle_phase : 1 ≤ n →
      (if (j : ℕ) + 1 < L then (-1 : ℂ) else (-1 : ℂ) ^ n) = -bondPhase hL n j := fun hn ↦ by
    by_cases hlt : (j : ℕ) + 1 < L
    · have hne : j ≠ ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ := by
        intro h; rw [h] at hlt; change L - 1 + 1 < L at hlt; omega
      simp [hlt, bondPhase, hne]
    · have heq : j = ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ :=
        hjLast_iff.mp hlt
      have hn' : n = (n - 1) + 1 := by omega
      have hb : bondPhase hL n j = (-1 : ℂ) ^ (n - 1) := by simp [bondPhase_def, heq]
      simp only [hlt, ↓reduceIte, hb]
      conv_lhs => rw [hn', pow_succ]
      ring
  have hterm : ∀ I : SiteConfig L n,
      (transpositionOp L N j + (2 * (Δ : ℂ)) • anisotropyOp L N j)
        (w I • scarBasisKet colors I) =
        if (j ∈ Set.range I ↔ j + 1 ∈ Set.range I) then
          (-scarBondLaplacian hL Δ w I j - w I) • scarBasisKet colors I
        else
          (-bondPhase hL n j * w I) • scarBasisKet colors (e I) := by
    intro I
    rw [map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      transpositionOp_scarBasisKet hL colors I j]
    by_cases hj : j ∈ Set.range I
    · by_cases hj1 : j + 1 ∈ Set.range I
      · simp only [hj, hj1, ↓reduceIte, scarBondLaplacian, mem_image_iff_mem_range,
          anisotropyOp_scarBasisKet_of_mem_of_mem colors I hj hj1]
        module
      · rcases hj with ⟨a, ha⟩
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 a
        have hph := hsingle_phase hn
        have hj' : j ∈ Set.range I := ⟨a, ha⟩
        rw [anisotropyOp_scarBasisKet_of_notMem_right hL colors I hj1, smul_zero, add_zero]
        simp only [hj', hj1, ↓reduceIte]
        by_cases hlt : (j : ℕ) + 1 < L
        · simp only [hlt, ↓reduceIte] at hph ⊢
          rw [smul_neg, ← neg_smul, ← hph]; simp [e, mul_comm]
        · simp only [hlt, ↓reduceIte] at hph ⊢
          rw [smul_smul, mul_comm (w I), hph, neg_mul]; rfl
    · by_cases hj1 : j + 1 ∈ Set.range I
      · rcases hj1 with ⟨a, ha⟩
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 a
        have hph := hsingle_phase hn
        have hj1' : j + 1 ∈ Set.range I := ⟨a, ha⟩
        rw [anisotropyOp_scarBasisKet_of_notMem_left hL colors I hj, smul_zero, add_zero]
        simp only [hj, hj1', ↓reduceIte]
        by_cases hlt : (j : ℕ) + 1 < L
        · simp only [hlt, ↓reduceIte] at hph ⊢
          rw [smul_neg, ← neg_smul, ← hph]; simp [e, mul_comm]
        · simp only [hlt, ↓reduceIte] at hph ⊢
          rw [smul_smul, mul_comm (w I), hph, neg_mul]; rfl
      · simp only [hj, hj1, ↓reduceIte, scarBondLaplacian, mem_image_iff_mem_range,
          anisotropyOp_scarBasisKet_of_notMem_left hL colors I hj, smul_zero, add_zero]
        module
  simp_rw [hterm, Finset.sum_ite]
  have hswap_sum :
      (∑ I ∈ Finset.univ.filter
          (fun I : SiteConfig L n ↦ ¬(j ∈ Set.range I ↔ j + 1 ∈ Set.range I)),
        (-bondPhase hL n j * w I) • scarBasisKet colors (e I)) =
      (∑ I ∈ Finset.univ.filter
          (fun I : SiteConfig L n ↦ ¬(j ∈ Set.range I ↔ j + 1 ∈ Set.range I)),
        (-scarBondLaplacian hL Δ w I j - w I) • scarBasisKet colors I) := by
    refine Finset.sum_bij (fun I _ ↦ e I) (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ e.injective h)
      (fun I hI ↦ ⟨e I, ?_, e.apply_symm_apply I⟩) (fun I hI ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      change ¬ (j ∈ Set.range (bondSwapConfig j I) ↔ j + 1 ∈ Set.range (bondSwapConfig j I))
      rw [mem_range_bondSwapConfig_iff, mem_range_bondSwapConfig_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact fun h ↦ hI h.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      change ¬ (j ∈ Set.range (bondSwapConfig j I) ↔ j + 1 ∈ Set.range (bondSwapConfig j I))
      rw [mem_range_bondSwapConfig_iff, mem_range_bondSwapConfig_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact fun h ↦ hI h.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      have heI : bondSwapConfig j (e I) = I := bondSwapConfig_bondSwapConfig j I
      have hj_eI : j ∈ Set.range (e I) ↔ j + 1 ∈ Set.range I := by
        change j ∈ Set.range (bondSwapConfig j I) ↔ j + 1 ∈ Set.range I
        rw [mem_range_bondSwapConfig_iff, Equiv.swap_apply_left]
      have hj1_eI : j + 1 ∈ Set.range (e I) ↔ j ∈ Set.range I := by
        change j + 1 ∈ Set.range (bondSwapConfig j I) ↔ j ∈ Set.range I
        rw [mem_range_bondSwapConfig_iff, Equiv.swap_apply_right]
      by_cases hj : j ∈ Set.range I
      · have hj1 : j + 1 ∉ Set.range I := fun h ↦ hI (iff_of_true hj h)
        have hA : j ∉ Set.range (e I) := fun h ↦ hj1 (hj_eI.mp h)
        have hB : j + 1 ∈ Set.range (e I) := hj1_eI.mpr hj
        simp only [scarBondLaplacian, mem_image_iff_mem_range, hA, hB, ↓reduceIte, heI]; module
      · have hj1 : j + 1 ∈ Set.range I := by tauto
        have hA : j ∈ Set.range (e I) := hj_eI.mpr hj1
        have hB : j + 1 ∉ Set.range (e I) := fun h ↦ hj (hj1_eI.mp h)
        simp only [scarBondLaplacian, mem_image_iff_mem_range, hA, hB, ↓reduceIte, heI]; module
  rw [hswap_sum, ← Finset.sum_ite]
  simp only [ite_self]

/-- Action of the spin-chain Hamiltonian on `scarState colors w`
(`\eqref{eq:eig}`–`\eqref{eq:reccur}`):
$H(\Delta) \sum_I w_I |I\rangle = \sum_I (-\nabla^2 w_I - L w_I) |I\rangle$. -/
theorem hamiltonian_scarState (L N n : ℕ) [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (w : SiteConfig L n → ℂ) :
    hamiltonian L N Δ (scarState colors w) =
      ∑ I : SiteConfig L n, (-scarLaplacian hL Δ w I - (L : ℂ) * w I) • scarBasisKet colors I := by
  rw [hamiltonian_def, LinearMap.sum_apply]
  simp_rw [bondOp_scarState_eq hL Δ colors w]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← scarLaplacian, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Fundamental Helmholtz equivalence (`\eqref{eq:eig}` $\leftrightarrow$ `\eqref{eq:reccur}`):
`scarState colors w` is an eigenstate of `hamiltonian L N Δ` with eigenvalue $E$ if and only if
the weights satisfy $\nabla^2 w_I = -(E + L) w_I$ for every $I \in \mathrm{SiteConfig}\, L\, n$. -/
theorem hamiltonian_scarState_eq_smul_iff {L N n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (w : SiteConfig L n → ℂ) (E : ℂ) :
    hamiltonian L N Δ (scarState colors w) = E • scarState colors w ↔
      ∀ I : SiteConfig L n, scarLaplacian hL Δ w I = -(E + (L : ℂ)) * w I := by
  rw [hamiltonian_scarState L N n hL Δ colors w, scarState_def, Finset.smul_sum]
  simp_rw [smul_smul]
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_scarBasisKet colors)
  constructor
  · intro h I
    have hdiff : (∑ J : SiteConfig L n,
        ((-scarLaplacian hL Δ w J - (L : ℂ) * w J) - E * w J) • scarBasisKet colors J) = 0 := by
      have h1 : ∀ J : SiteConfig L n,
          ((-scarLaplacian hL Δ w J - (L : ℂ) * w J) - E * w J) • scarBasisKet colors J =
          (-scarLaplacian hL Δ w J - (L : ℂ) * w J) • scarBasisKet colors J -
            (E * w J) • scarBasisKet colors J := fun J ↦ sub_smul _ _ _
      simp_rw [h1, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    have hI := hlin _ hdiff I
    linear_combination -hI
  · intro h
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    congr 1
    have hI := h I
    linear_combination -hI

/-- General endpoint and occupied-bond decomposition of `scarLaplacian` valid for every
$I \in \mathrm{SiteConfig}\, L\, n$. -/
theorem scarLaplacian_eq_endpoint_sum {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) :
    scarLaplacian hL Δ w I =
      (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j - 1 ∉ Set.range I),
        (bondPhase hL n (j - 1) * w (bondSwapConfig (j - 1) I) - w I)) +
      (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I),
        (bondPhase hL n j * w (bondSwapConfig j I) - w I)) -
      (((Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card : ℂ) *
        (2 + 2 * (Δ : ℂ)) * w I := by
  classical
  rw [scarLaplacian, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image I)),
    ← complSites_def]
  have hcomp :
      (∑ j ∈ complSites I, scarBondLaplacian hL Δ w I j) =
      ∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j - 1 ∉ Set.range I),
        (bondPhase hL n (j - 1) * w (bondSwapConfig (j - 1) I) - w I) := by
    have h1 : (∑ j ∈ complSites I, scarBondLaplacian hL Δ w I j) =
        ∑ j ∈ (complSites I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I),
          (bondPhase hL n j * w (bondSwapConfig j I) - w I) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot : j ∉ Set.range I := mem_complSites_iff.mp hj
      simp only [scarBondLaplacian_def, Finset.mem_image, Finset.mem_univ, true_and,
        ← Set.mem_range, hnot, ↓reduceIte]
    rw [h1]
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ add_right_cancel h) (fun k hk ↦ ⟨k - 1, ?_, sub_add_cancel k 1⟩)
      (fun j _ ↦ by simp)
    · simp only [Finset.mem_filter, mem_complSites_iff, Finset.mem_image, Finset.mem_univ,
        true_and, ← Set.mem_range, add_sub_cancel_right] at hj ⊢
      exact ⟨hj.2, hj.1⟩
    · simp only [Finset.mem_filter, mem_complSites_iff, Finset.mem_image, Finset.mem_univ,
        true_and, ← Set.mem_range, sub_add_cancel] at hk ⊢
      exact ⟨hk.2, hk.1⟩
  have himg :
      (∑ j ∈ Finset.univ.image I, scarBondLaplacian hL Δ w I j) =
      (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I),
        (bondPhase hL n j * w (bondSwapConfig j I) - w I)) -
      (((Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card : ℂ) *
        (2 + 2 * (Δ : ℂ)) * w I := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.image I)
      (fun j : Fin L ↦ j + 1 ∈ Set.range I) (fun j ↦ scarBondLaplacian hL Δ w I j)
    rw [← hsplit]
    have ha : (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I),
        scarBondLaplacian hL Δ w I j) =
        -((((Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card : ℂ) *
          (2 + 2 * (Δ : ℂ)) * w I) := by
      have hcongr : ∀ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I),
          scarBondLaplacian hL Δ w I j = -(2 + 2 * (Δ : ℂ)) * w I := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨⟨a, rfl⟩, hj1⟩
        have ha_mem : I a ∈ Set.range I := ⟨a, rfl⟩
        simp only [scarBondLaplacian_def, Finset.mem_image, Finset.mem_univ, true_and,
          ← Set.mem_range, ha_mem, hj1, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      ring
    have hb : (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I),
        scarBondLaplacian hL Δ w I j) =
        ∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I),
          (bondPhase hL n j * w (bondSwapConfig j I) - w I) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨⟨a, rfl⟩, hj1⟩
      have ha_mem : I a ∈ Set.range I := ⟨a, rfl⟩
      simp only [scarBondLaplacian_def, Finset.mem_image, Finset.mem_univ, true_and,
        ← Set.mem_range, ha_mem, hj1, ↓reduceIte]
    rw [ha, hb]
    ring
  rw [hcomp, himg]
  ring

/-- Non-adjacent discrete Laplacian formula (`\eqref{eq:nonadjhm}`, independent of $\Delta$):
when no two occupied sites of `I` are adjacent along the periodic chain, `scarLaplacian` reduces
to the free lattice difference operator summing left and right hops over `a : Fin n`. -/
theorem scarLaplacian_of_nonAdjacent {L n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n)
    (hnonadj : ∀ j : Fin L, ¬ (j ∈ Set.range I ∧ j + 1 ∈ Set.range I)) :
    scarLaplacian hL Δ w I =
      ∑ a : Fin n,
        (bondPhase hL n (I a - 1) * w (bondSwapConfig (I a - 1) I) +
          bondPhase hL n (I a) * w (bondSwapConfig (I a) I) - 2 * w I) := by
  classical
  rw [scarLaplacian_eq_endpoint_sum]
  have hleft : (Finset.univ.image I).filter (fun j : Fin L ↦ j - 1 ∉ Set.range I) =
      Finset.univ.image I := by
    rw [Finset.filter_true_of_mem]
    intro j hj hm
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
    exact hnonadj (j - 1) ⟨hm, by simpa [sub_add_cancel] using hj⟩
  have hright : (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I) =
      Finset.univ.image I := by
    rw [Finset.filter_true_of_mem]
    intro j hj hm
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
    exact hnonadj j ⟨hj, hm⟩
  have hocc : (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj hm
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
    exact hnonadj j ⟨hj, hm⟩
  rw [hleft, hright, hocc, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, sub_zero,
    Finset.sum_image (fun _ _ _ _ h ↦ I.injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ I.injective h), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Contiguous-string discrete Laplacian formula (`\eqref{eq:adjdelt}`): when `Set.range I`
decomposes into $s$ separated contiguous strings $[l_\alpha, r_\alpha]$ (not merging across the
periodic boundary), only string endpoints hop while the $r_\alpha - l_\alpha$ internal occupied
bonds of the $\alpha$-th string contribute $-(r_\alpha - l_\alpha)(2 + 2\Delta) w_I$. -/
theorem scarLaplacian_contiguousStrings {L n s : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L n → ℂ) (I : SiteConfig L n) (l r : Fin s → Fin L)
    (hlr : ∀ α : Fin s, (l α : ℕ) ≤ (r α : ℕ))
    (hsep : ∀ α₁ α₂ : Fin s, α₁ < α₂ → (r α₁ : ℕ) + 1 < (l α₂ : ℕ))
    (hwrap : ¬ ((0 : Fin L) ∈ Set.range I ∧
      (⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩ : Fin L) ∈ Set.range I))
    (hrange : ∀ j : Fin L, j ∈ Set.range I ↔
      ∃ α : Fin s, (l α : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (r α : ℕ)) :
    scarLaplacian hL Δ w I =
      ∑ α : Fin s,
        (bondPhase hL n (l α - 1) * w (bondSwapConfig (l α - 1) I) +
          bondPhase hL n (r α) * w (bondSwapConfig (r α) I) -
          ((((r α : ℕ) - (l α : ℕ) : ℕ) : ℂ) * (2 + 2 * (Δ : ℂ)) + 2) * w I) := by
  classical
  set jLast : Fin L := ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) Nat.one_pos⟩
  have hl_inj : Function.Injective l := StrictMono.injective fun α₁ α₂ hlt ↦ by
    have h1 := hlr α₁; have h2 := hsep α₁ α₂ hlt; rw [Fin.lt_def]; omega
  have hr_inj : Function.Injective r := StrictMono.injective fun α₁ α₂ hlt ↦ by
    have h1 := hlr α₂; have h2 := hsep α₁ α₂ hlt; rw [Fin.lt_def]; omega
  have hleft_set : (Finset.univ.image I).filter (fun j : Fin L ↦ j - 1 ∉ Set.range I) =
      Finset.univ.image l := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range]
    constructor
    · rintro ⟨hj, hj_prev⟩
      obtain ⟨α, hlα, hrα⟩ := (hrange j).mp hj
      by_cases heq : (j : ℕ) = (l α : ℕ)
      · exact ⟨α, Fin.ext heq.symm⟩
      · exfalso; apply hj_prev; rw [hrange]
        have hpos : 0 < (j : ℕ) := by omega
        have hv : ((j - 1 : Fin L) : ℕ) = (j : ℕ) - 1 := by
          have hid : j = (j - 1) + 1 := (sub_add_cancel j 1).symm
          have hlt' : ((j - 1 : Fin L) : ℕ) + 1 < L := by
            by_contra hge
            have hjl : j - 1 = jLast :=
              Fin.ext (by have := (j - 1).2; change _ = L - 1; omega)
            rw [hjl, fin_last_add_one_eq_zero L] at hid
            exact Nat.ne_of_gt hpos (congrArg Fin.val hid)
          have hvc := congrArg Fin.val hid
          rw [Fin.val_add_one_of_lt' hlt'] at hvc; omega
        exact ⟨α, by omega, by omega⟩
    · rintro ⟨α, rfl⟩
      refine ⟨(hrange (l α)).mpr ⟨α, le_rfl, hlr α⟩, fun hm ↦ ?_⟩
      by_cases hl0 : (l α : ℕ) = 0
      · have h0 : l α = 0 := Fin.ext hl0
        have h0_sub : (0 : Fin L) - 1 = jLast :=
          (eq_sub_of_add_eq (fin_last_add_one_eq_zero L)).symm
        exact hwrap ⟨h0 ▸ (hrange (l α)).mpr ⟨α, le_rfl, hlr α⟩, by rwa [h0, h0_sub] at hm⟩
      · have hv : ((l α - 1 : Fin L) : ℕ) = (l α : ℕ) - 1 := by
          have hid : l α = (l α - 1) + 1 := (sub_add_cancel (l α) 1).symm
          have hlt' : ((l α - 1 : Fin L) : ℕ) + 1 < L := by
            by_contra hge
            have hjl : l α - 1 = jLast :=
              Fin.ext (by have := (l α - 1).2; change _ = L - 1; omega)
            rw [hjl, fin_last_add_one_eq_zero L] at hid
            exact hl0 (congrArg Fin.val hid)
          have hvc := congrArg Fin.val hid
          rw [Fin.val_add_one_of_lt' hlt'] at hvc; omega
        obtain ⟨β, hlβ, hrβ⟩ := (hrange (l α - 1)).mp hm
        rcases lt_trichotomy β α with hlt | rfl | hgt
        · have := hsep β α hlt; have := hlr β; have := hlr α; omega
        · omega
        · have := hsep α β hgt; have := hlr α; omega
  have hright_set : (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I) =
      Finset.univ.image r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range]
    constructor
    · rintro ⟨hj, hj_next⟩
      obtain ⟨α, hlα, hrα⟩ := (hrange j).mp hj
      by_cases heq : (j : ℕ) = (r α : ℕ)
      · exact ⟨α, Fin.ext heq.symm⟩
      · exfalso; apply hj_next; rw [hrange]
        have hltL : (j : ℕ) + 1 < L := by have := (r α).2; omega
        rw [Fin.val_add_one_of_lt' hltL]
        exact ⟨α, by omega, by omega⟩
    · rintro ⟨α, rfl⟩
      refine ⟨(hrange (r α)).mpr ⟨α, hlr α, le_rfl⟩, fun hm ↦ ?_⟩
      by_cases hrL : (r α : ℕ) + 1 < L
      · rw [hrange, Fin.val_add_one_of_lt' hrL] at hm
        obtain ⟨β, hlβ, hrβ⟩ := hm
        rcases lt_trichotomy β α with hlt | rfl | hgt
        · have := hsep β α hlt; have := hlr β; have := hlr α; omega
        · omega
        · have := hsep α β hgt; have := hlr α; omega
      · have hr_last : r α = jLast := Fin.ext (by have := (r α).2; change _ = L - 1; omega)
        rw [hr_last, fin_last_add_one_eq_zero L] at hm
        exact hwrap ⟨hm, hr_last ▸ (hrange (r α)).mpr ⟨α, hlr α, le_rfl⟩⟩
  have hocc_card :
      ((Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card =
        ∑ α : Fin s, ((r α : ℕ) - (l α : ℕ)) := by
    let block : Fin s → Finset (Fin L) := fun α ↦
      Finset.univ.filter fun j : Fin L ↦ (l α : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (r α : ℕ)
    have hbi : (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I) =
        Finset.univ.biUnion block := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
        Finset.mem_biUnion, block]
      constructor
      · rintro ⟨hj, hj1⟩
        have hnot_r : j ∉ Finset.univ.image r := by
          rw [← hright_set, Finset.mem_filter, Finset.mem_image]
          rintro ⟨⟨a, _, ha⟩, hj1'⟩
          exact hj1' hj1
        obtain ⟨α, hlα, hrα⟩ := (hrange j).mp hj
        have hne : (j : ℕ) ≠ (r α : ℕ) := fun heq ↦
          hnot_r (Finset.mem_image.mpr ⟨α, Finset.mem_univ α, Fin.ext heq.symm⟩)
        exact ⟨α, hlα, by omega⟩
      · rintro ⟨α, hlα, hltα⟩
        have hltL : (j : ℕ) + 1 < L := by have := (r α).2; omega
        refine ⟨(hrange j).mpr ⟨α, hlα, le_of_lt hltα⟩, (hrange (j + 1)).mpr ?_⟩
        rw [Fin.val_add_one_of_lt' hltL]
        exact ⟨α, by omega, by omega⟩
    have hdisj : (Set.univ : Set (Fin s)).PairwiseDisjoint block := by
      intro α₁ _ α₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj1 hj2
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsep α₁ α₂ hlt; omega
      · have := hsep α₂ α₁ hgt; omega
    rw [hbi, Finset.card_biUnion (fun α₁ _ α₂ _ hne ↦ hdisj trivial trivial hne)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcard_block : (block α).card = (Finset.Ico (l α : ℕ) (r α : ℕ)).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢
        exact hj
      · simp only [Finset.mem_Ico] at hm
        have hmL : m < L := lt_trans hm.2 (r α).2
        refine ⟨⟨m, hmL⟩, ?_, rfl⟩
        simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm.1, hm.2⟩
    rw [hcard_block, Nat.card_Ico]
  rw [scarLaplacian_eq_endpoint_sum, hleft_set, hright_set, hocc_card,
    Finset.sum_image (fun _ _ _ _ h ↦ hl_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hr_inj h), Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

end Papers.arxiv_2205_03425

end
