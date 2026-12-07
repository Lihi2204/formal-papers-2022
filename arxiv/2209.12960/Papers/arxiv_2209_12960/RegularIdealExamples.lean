module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmelo A. Finocchiaro, Amartya Goswami,
   Dario Spirito, "Distinguished classes of ideal spaces and their topological properties",
   arXiv:2209.12960, https://arxiv.org/abs/2209.12960, DOI:
   https://doi.org/10.1080/00927872.2022.2141767. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.NoetherianSpace
public import Papers.arxiv_2209_12960.CompactnessNoetherian

import PaperLib.RingTheory.KrullDimension.Valuation
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Regular Ideal Space Examples and Counterexamples (Section 4.4)

Formalization of Section 4.4 (`ideal_spectral_spaces.tex`,
`arXiv:2209.12960v2`, lines 334–348) on quasi-compactness of `Papers.arxiv_2209_12960.regSet R`:
1. Canonical direct-sum unitization `Unitization D (ℕ →₀ (D ⧸ m)) ≃+* regNonCompactRing D m`
   realizing `R = D × (D ⧸ m)^{(ℕ)}` with multiplication `(a, k)(b, l) = (ab, al + bk + kl)`, and
   failure of quasi-compactness of `regSet (Unitization D (ℕ →₀ (D ⧸ m)))`.
2. Explicit one-dimensional non-Noetherian domain `nonNoetherianOneDimDomain = lim_n ℚ[X]` along
   `f ↦ f(X ^ 2 - X)`, its maximal ideal `nonNoetherianOneDimDomainMaximal = ker(eval 0)`, and
   non-vacuity witnesses `exists_not_compactSpace_regSet` and `exists_example2_hypotheses`.
3. Case-2 refutation of `D[X] ⧸ (X m)`: every maximal ideal of `D[X] ⧸ (X m)` is regular
   (`maxSet R ⊆ regSet R`), so `regSet (D[X] ⧸ (X m))` is always quasi-compact and
   `⋂₀ example2ClosedFamily D m ≠ ∅` when `ringKrullDim D = 1`.
-/

public section

namespace Papers.arxiv_2209_12960

open Set TopologicalSpace Topology
open scoped Papers.arxiv_2209_12960

/-! ### Section 1: Direct-Sum Unitization Carrier `Unitization D (ℕ →₀ (D ⧸ m))` -/

section UnitizationDirectSumSection

scoped instance instIsScalarTowerFinsuppQuotient (D : Type*) [CommRing D] (m : Ideal D) :
    IsScalarTower D (ℕ →₀ (D ⧸ m)) (ℕ →₀ (D ⧸ m)) where
  smul_assoc r x y := by
    ext k
    simp [Finsupp.smul_apply, Finsupp.mul_apply, Algebra.smul_def, mul_assoc]

scoped instance instSMulCommClassFinsuppQuotient (D : Type*) [CommRing D] (m : Ideal D) :
    SMulCommClass D (ℕ →₀ (D ⧸ m)) (ℕ →₀ (D ⧸ m)) where
  smul_comm r x y := by
    ext k
    simp [Finsupp.smul_apply, Finsupp.mul_apply, Algebra.smul_def]
    ring

/-- Canonical ring isomorphism between `Unitization D (ℕ →₀ (D ⧸ m))` (the direct-sum ring
`D × (D ⧸ m)^{(ℕ)}` with `(a, k)(b, l) = (ab, al + bk + kl)`) and `regNonCompactRing D m`. -/
@[expose] noncomputable def unitizationDirectSumEquivRegNonCompactRing
    (D : Type*) [CommRing D] (m : Ideal D) :
    Unitization D (ℕ →₀ (D ⧸ m)) ≃+* regNonCompactRing D m where
  toFun x := ⟨(x.fst, fun k ↦ Ideal.Quotient.mk m x.fst + x.snd k),
    x.snd.support.finite_toSet.subset fun k hk ↦ by
      simpa [Set.mem_ofPred_eq, ne_eq, add_eq_left, Finset.mem_coe,
        Finsupp.mem_support_iff] using hk⟩
  invFun y := Unitization.mk (y.1.1,
    Finsupp.ofSupportFinite (fun k ↦ y.1.2 k - Ideal.Quotient.mk m y.1.1) (by
      rw [show Function.support (fun k ↦ y.1.2 k - Ideal.Quotient.mk m y.1.1) =
        {k : ℕ | y.1.2 k ≠ Ideal.Quotient.mk m y.1.1} from by
          ext k; simp [Function.mem_support, sub_eq_zero]]
      exact y.2))
  left_inv x := by
    apply Unitization.toProd_injective
    refine Prod.ext rfl ?_
    ext k
    simp [Finsupp.ofSupportFinite_coe]
  right_inv y := Subtype.ext (Prod.ext rfl (funext fun k ↦ by
    change Ideal.Quotient.mk m y.1.1 + (y.1.2 k - Ideal.Quotient.mk m y.1.1) = y.1.2 k; ring))
  map_mul' x y := Subtype.ext (Prod.ext rfl (funext fun k ↦ by
    simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mul_apply, Algebra.smul_def]
    ring))
  map_add' x y := Subtype.ext (Prod.ext rfl (funext fun k ↦ by
    simp [Finsupp.add_apply]; ring))

@[simp] theorem unitizationDirectSumEquivRegNonCompactRing_apply_fst
    (D : Type*) [CommRing D] (m : Ideal D) (x : Unitization D (ℕ →₀ (D ⧸ m))) :
    (unitizationDirectSumEquivRegNonCompactRing D m x).1.1 = x.fst := rfl

@[simp] theorem unitizationDirectSumEquivRegNonCompactRing_apply_snd
    (D : Type*) [CommRing D] (m : Ideal D) (x : Unitization D (ℕ →₀ (D ⧸ m))) (k : ℕ) :
    (unitizationDirectSumEquivRegNonCompactRing D m x).1.2 k =
      Ideal.Quotient.mk m x.fst + x.snd k := rfl

private lemma ideal_map_ringEquiv_symm {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) I) = I := by
  ext x; rw [Ideal.mem_map_iff_of_surjective (e.symm : S →+* R) e.symm.surjective]
  simp only [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma continuous_withLower_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Continuous (fun I : WithLower (Ideal R) ↦
      WithLower.toLower (Ideal.map (e : R →+* S) (WithLower.ofLower I))) := by
  rw [Topology.IsLower.topology_eq (WithLower (Ideal S)), Topology.lower,
    continuous_generateFrom_iff]
  rintro _ ⟨b, rfl⟩
  have hpre : (fun I : WithLower (Ideal R) ↦
        WithLower.toLower (Ideal.map (e : R →+* S) (WithLower.ofLower I))) ⁻¹' (Ici b)ᶜ =
      (Ici (WithLower.toLower (Ideal.map (e.symm : S →+* R) (WithLower.ofLower b))))ᶜ := by
    ext I; simp only [mem_preimage, mem_compl_iff, mem_Ici]
    exact not_congr ⟨fun h ↦ (Ideal.map_mono h).trans (ideal_map_ringEquiv_symm e _).le,
      fun h ↦ (ideal_map_ringEquiv_symm e.symm _).symm.le.trans (Ideal.map_mono h)⟩
  exact hpre ▸ (isClosed_Ici_withLower _).isOpen_compl

private lemma mem_nonZeroDivisors_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {r : R} : e r ∈ nonZeroDivisors S ↔ r ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff, mem_nonZeroDivisors_iff,
    ← e.toEquiv.forall_congr_right, ← e.toEquiv.forall_congr_right]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_mul, e.map_eq_zero_iff]

private def regSetHomeomorphOfRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : regSet R ≃ₜ regSet S :=
  let toLowerHom : WithLower (Ideal R) ≃ₜ WithLower (Ideal S) :=
    { toFun := fun I ↦ WithLower.toLower (Ideal.map (e : R →+* S) (WithLower.ofLower I))
      invFun := fun J ↦ WithLower.toLower (Ideal.map (e.symm : S →+* R) (WithLower.ofLower J))
      left_inv := fun I ↦ WithLower.ofLower.injective (ideal_map_ringEquiv_symm e _)
      right_inv := fun J ↦ WithLower.ofLower.injective (ideal_map_ringEquiv_symm e.symm _)
      continuous_toFun := continuous_withLower_map_ringEquiv e
      continuous_invFun := continuous_withLower_map_ringEquiv e.symm }
  Homeomorph.subtype toLowerHom fun I ↦ by
    simp only [mem_regSet_iff, ne_eq, Ideal.eq_top_iff_one, toLowerHom]
    have hmap : ∀ r : R, e r ∈ Ideal.map (e : R →+* S) (WithLower.ofLower I) ↔
        r ∈ WithLower.ofLower I := fun r ↦ by
      rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
      exact ⟨fun ⟨x, hx, hxr⟩ ↦ e.injective hxr ▸ hx, fun hr ↦ ⟨r, hr, rfl⟩⟩
    refine and_congr (not_congr (by simpa using (hmap 1).symm))
      ⟨fun ⟨r, hr, hn⟩ ↦ ⟨e r, (hmap r).mpr hr, (mem_nonZeroDivisors_ringEquiv_iff e).mpr hn⟩,
       fun ⟨s, hs, hn⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := e.surjective s
    exact ⟨r, (hmap r).mp hs, (mem_nonZeroDivisors_ringEquiv_iff e).mp hn⟩

/-- If `D` is a one-dimensional integral domain and `m` is a maximal ideal of `D` that is not the
radical of any finitely generated ideal, then `regSet (Unitization D (ℕ →₀ (D ⧸ m)))` is not
quasi-compact. -/
theorem not_compactSpace_regSet_unitizationDirectSum {D : Type*} [CommRing D] [IsDomain D]
    (hdim : ringKrullDim D = 1) (m : Ideal D) [m.IsMaximal]
    (hm : ∀ I : Ideal D, I.FG → I.radical ≠ m) :
    ¬ CompactSpace (regSet (Unitization D (ℕ →₀ (D ⧸ m)))) := fun _ ↦
  not_compactSpace_regSet_regNonCompactRing hdim m hm
    (regSetHomeomorphOfRingEquiv (unitizationDirectSumEquivRegNonCompactRing D m)).compactSpace

end UnitizationDirectSumSection

/-! ### Section 2: Explicit One-Dimensional Non-Noetherian Domain & Non-Vacuity Witness -/

section NonNoetherianOneDimDomainSection

/-- Iterated composition endomorphism `(·.comp (X ^ 2 - X))^k` on `ℚ[X]`. -/
@[expose] noncomputable def iterStepHom : ℕ → Polynomial ℚ →+* Polynomial ℚ
  | 0 => RingHom.id (Polynomial ℚ)
  | k + 1 => (Polynomial.compRingHom (Polynomial.X ^ 2 - Polynomial.X)).comp (iterStepHom k)

private lemma natDegree_stepHom (f : Polynomial ℚ) :
    (f.comp (Polynomial.X ^ 2 - Polynomial.X)).natDegree = 2 * f.natDegree := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).natDegree = 2 := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [Polynomial.natDegree_comp, hdeg, mul_comm]

private lemma iterStepHom_injective (k : ℕ) : Function.Injective (iterStepHom k) := by
  have hstep : Function.Injective (Polynomial.compRingHom (Polynomial.X ^ 2 - Polynomial.X) :
      Polynomial ℚ →+* Polynomial ℚ) := (injective_iff_map_eq_zero _).mpr fun f hf ↦ by
    change f.comp (Polynomial.X ^ 2 - Polynomial.X) = 0 at hf
    have hdeg := congrArg Polynomial.natDegree hf
    rw [natDegree_stepHom, Polynomial.natDegree_zero, mul_eq_zero] at hdeg
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (hdeg.resolve_left (by decide))
    have hc := congrArg (Polynomial.eval 0) hf
    rw [Polynomial.C_comp, Polynomial.eval_C, Polynomial.eval_zero] at hc; rw [hc, Polynomial.C_0]
  induction k with
  | zero => exact Function.injective_id
  | succ _ ih => exact hstep.comp ih

private lemma iterStepHom_add (a b : ℕ) (f : Polynomial ℚ) :
    iterStepHom a (iterStepHom b f) = iterStepHom (a + b) f := by
  induction a with
  | zero => simp [iterStepHom]
  | succ _ ih => rw [Nat.succ_add]; exact congrArg (Polynomial.compRingHom _) ih

/-- Transition ring homomorphism `ℚ[X] →+* ℚ[X]` iterating `f ↦ f(X ^ 2 - X)` `j - i` times. -/
@[expose] noncomputable def dirHom (i j : ℕ) (_ : i ≤ j) : Polynomial ℚ →+* Polynomial ℚ :=
  iterStepHom (j - i)

private instance instDirectedSystemDirHom :
    DirectedSystem (fun _ : ℕ ↦ Polynomial ℚ) (fun i j hij ↦ dirHom i j hij) where
  map_self i x := by simp [dirHom, iterStepHom]
  map_map {k j i} _ _ x := by
    dsimp [dirHom]; rw [iterStepHom_add, show (k - j) + (j - i) = k - i by omega]

private lemma eval_zero_dirHom (i j : ℕ) (hij : i ≤ j) (f : Polynomial ℚ) :
    (dirHom i j hij f).eval 0 = f.eval 0 := by
  dsimp [dirHom]; induction (j - i) generalizing f with
  | zero => rfl
  | succ k ih =>
    change ((iterStepHom k f).comp (Polynomial.X ^ 2 - Polynomial.X)).eval 0 = f.eval 0
    rw [Polynomial.eval_comp]; simp [ih]

/-- Explicit one-dimensional non-Noetherian integral domain constructed as the direct limit
`lim_{n} ℚ[X]` along iterates of `f ↦ f(X ^ 2 - X)`. -/
@[expose] noncomputable def nonNoetherianOneDimDomain : Type :=
  Ring.DirectLimit (fun _ : ℕ ↦ Polynomial ℚ) (fun i j hij ↦ dirHom i j hij)

noncomputable instance instCommRingNonNoetherianOneDimDomain : CommRing nonNoetherianOneDimDomain :=
  inferInstanceAs (CommRing (Ring.DirectLimit _ _))

private noncomputable def stageOf (i : ℕ) : Polynomial ℚ →+* nonNoetherianOneDimDomain :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ Polynomial ℚ) (fun i j hij ↦ dirHom i j hij) i

private lemma stageOf_injective (i : ℕ) : Function.Injective (stageOf i) :=
  (injective_iff_map_eq_zero _).mpr fun f hf ↦ by
    obtain ⟨j, _, hj⟩ := Ring.DirectLimit.of.zero_exact (f' := fun i j hij ↦ dirHom i j hij) hf
    exact iterStepHom_injective (j - i) (hj.trans (map_zero _).symm)

private lemma exists_stageOf (z : nonNoetherianOneDimDomain) :
    ∃ i : ℕ, ∃ f : Polynomial ℚ, stageOf i f = z :=
  Ring.DirectLimit.exists_of (z : Ring.DirectLimit _ _)

private lemma stageOf_dirHom {i j : ℕ} (hij : i ≤ j) (f : Polynomial ℚ) :
    stageOf j (dirHom i j hij f) = stageOf i f :=
  Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ Polynomial ℚ) (f := fun i j hij ↦ dirHom i j hij) hij f

private lemma exists_finset_stageOf (S : Finset nonNoetherianOneDimDomain) :
    ∃ n : ℕ, ∀ s ∈ S, ∃ f : Polynomial ℚ, stageOf n f = s := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ by simp at h⟩
  | @insert a S _ ih =>
    obtain ⟨n₁, hn₁⟩ := ih; obtain ⟨n₂, f₂, rfl⟩ := exists_stageOf a
    refine ⟨max n₁ n₂, fun s hs ↦ ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hsS
    · exact ⟨dirHom n₂ (max n₁ n₂) (le_max_right _ _) f₂, stageOf_dirHom _ _⟩
    · obtain ⟨f, rfl⟩ := hn₁ s hsS
      exact ⟨dirHom n₁ (max n₁ n₂) (le_max_left _ _) f, stageOf_dirHom _ _⟩

noncomputable instance instIsDomainNonNoetherianOneDimDomain :
    IsDomain nonNoetherianOneDimDomain := by
  have hnt : Nontrivial nonNoetherianOneDimDomain :=
    ⟨⟨1, 0, fun h10 ↦ one_ne_zero (stageOf_injective 0 (by simpa using h10))⟩⟩
  have hnzd : NoZeroDivisors nonNoetherianOneDimDomain := ⟨fun {x y} hxy ↦ by
    obtain ⟨i, f, rfl⟩ := exists_stageOf x; obtain ⟨j, g, rfl⟩ := exists_stageOf y
    let k := max i j
    have hx' := (stageOf_dirHom (le_max_left i j) f).symm
    have hy' := (stageOf_dirHom (le_max_right i j) g).symm
    rw [hx', hy', ← map_mul, ← map_zero (stageOf k)] at hxy
    rcases mul_eq_zero.mp (stageOf_injective k hxy) with hf0 | hg0
    · exact Or.inl (by rw [hx', hf0, map_zero])
    · exact Or.inr (by rw [hy', hg0, map_zero])⟩
  exact IsDomain.mk

/-- Evaluation at `0` lifted to `nonNoetherianOneDimDomain`. -/
noncomputable def evalZeroHom : nonNoetherianOneDimDomain →+* ℚ :=
  Ring.DirectLimit.lift (fun _ : ℕ ↦ Polynomial ℚ) (fun i j hij ↦ dirHom i j hij) ℚ
    (fun _ : ℕ ↦ Polynomial.evalRingHom 0) eval_zero_dirHom

private lemma evalZeroHom_stageOf (i : ℕ) (f : Polynomial ℚ) : evalZeroHom (stageOf i f) =
    f.eval 0 :=
  Ring.DirectLimit.lift_of ℚ (fun _ : ℕ ↦ Polynomial.evalRingHom 0) eval_zero_dirHom i f

/-- The maximal ideal `ker(eval 0)` of `nonNoetherianOneDimDomain`. -/
@[expose] noncomputable def nonNoetherianOneDimDomainMaximal : Ideal nonNoetherianOneDimDomain :=
  RingHom.ker evalZeroHom

/-- Definitional expansion of `nonNoetherianOneDimDomainMaximal`. -/
theorem nonNoetherianOneDimDomainMaximal_def :
    nonNoetherianOneDimDomainMaximal = RingHom.ker evalZeroHom := rfl

noncomputable instance instIsMaximalNonNoetherianOneDimDomainMaximal :
    nonNoetherianOneDimDomainMaximal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evalZeroHom fun q ↦
    ⟨stageOf 0 (Polynomial.C q), by rw [evalZeroHom_stageOf, Polynomial.eval_C]⟩

/-- The ring `nonNoetherianOneDimDomain` has Krull dimension `1`. -/
theorem ringKrullDim_nonNoetherianOneDimDomain : ringKrullDim nonNoetherianOneDimDomain = 1 := by
  have hle : ringKrullDim nonNoetherianOneDimDomain ≤ 1 := by
    have hle1 : Ring.KrullDimLE 1 nonNoetherianOneDimDomain := by
      rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
      intro P hPne hPprime
      refine Ideal.isMaximal_def.mpr ⟨hPprime.ne_top, fun J hPJ ↦ ?_⟩
      obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
      obtain ⟨w, hwJ, hwP⟩ := IsConcreteLE.exists_of_lt hPJ
      obtain ⟨i, f, rfl⟩ := exists_stageOf z; obtain ⟨j, g, rfl⟩ := exists_stageOf w
      let k := max i j
      let f' := dirHom i k (le_max_left _ _) f; let g' := dirHom j k (le_max_right _ _) g
      let Pk : Ideal (Polynomial ℚ) := P.comap (stageOf k)
      let Jk : Ideal (Polynomial ℚ) := J.comap (stageOf k)
      have hPk_ne : Pk ≠ ⊥ := fun hbot ↦ hz0 (by
        have hmem : f' ∈ Pk := by simpa [Pk, f', stageOf_dirHom] using hzP
        rw [hbot, Submodule.mem_bot] at hmem
        rw [← stageOf_dirHom (le_max_left i j) f]; change stageOf k f' = 0; rw [hmem, map_zero])
      have hPk_lt_Jk : Pk < Jk := lt_of_le_of_ne (Ideal.comap_mono hPJ.le) fun heq ↦ hwP (by
        have hmem : g' ∈ Pk := heq ▸ (by simpa [Jk, g', stageOf_dirHom] using hwJ)
        simpa [Pk, g', stageOf_dirHom] using hmem)
      have hJk_top : Jk = ⊤ := by_contra fun hJk_ne ↦ hPk_lt_Jk.ne
        (((hPprime.comap (stageOf k)).isMaximal_of_ne_bot hPk_ne).eq_of_le hJk_ne hPk_lt_Jk.le)
      have h1 : (1 : Polynomial ℚ) ∈ Jk := hJk_top ▸ Submodule.mem_top
      exact (Ideal.eq_top_iff_one J).mpr (by simpa [Jk] using h1)
    simpa using (Ring.krullDimLE_iff.mp hle1 :
      ringKrullDim nonNoetherianOneDimDomain ≤ ((1 : ℕ) : WithBot ℕ∞))
  have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim nonNoetherianOneDimDomain := by
    let p₀ : PrimeSpectrum nonNoetherianOneDimDomain := ⟨⊥, Ideal.isPrime_bot⟩
    let p₁ : PrimeSpectrum nonNoetherianOneDimDomain :=
      ⟨nonNoetherianOneDimDomainMaximal, instIsMaximalNonNoetherianOneDimDomainMaximal.isPrime⟩
    have hlt : p₀ < p₁ := lt_of_le_of_ne bot_le fun heq ↦ Polynomial.X_ne_zero
      (stageOf_injective 0 (by
        have hx_mem : stageOf 0 Polynomial.X ∈ nonNoetherianOneDimDomainMaximal := by
          rw [nonNoetherianOneDimDomainMaximal_def, RingHom.mem_ker, evalZeroHom_stageOf,
            Polynomial.eval_X]
        have heq' : (⊥ : Ideal nonNoetherianOneDimDomain) = nonNoetherianOneDimDomainMaximal :=
          congrArg PrimeSpectrum.asIdeal heq
        have hx_bot : stageOf 0 Polynomial.X ∈ (⊥ : Ideal nonNoetherianOneDimDomain) :=
          heq'.symm ▸ hx_mem
        rwa [Submodule.mem_bot, ← map_zero (stageOf 0)] at hx_bot))
    rw [ringKrullDim]
    exact (Order.krullDim_fin 1).symm.le.trans (Order.krullDim_le_of_strictMono ![p₀, p₁]
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  exact le_antisymm hle hge

private lemma natDegree_iterStepHom_X_sub_one (k : ℕ) :
    (iterStepHom k (Polynomial.X - 1)).natDegree = 2 ^ k := by
  induction k with
  | zero =>
    rw [iterStepHom, RingHom.id_apply, show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
      Polynomial.natDegree_X_sub_C, pow_zero]
  | succ k ih =>
    change ((iterStepHom k (Polynomial.X - 1)).comp (Polynomial.X ^ 2 - Polynomial.X)).natDegree =
      2 ^ (k + 1)
    rw [natDegree_stepHom, ih, pow_succ']

private lemma span_stageOf_X_sub_one_ne_top (n : ℕ) :
    Ideal.span ({stageOf n (Polynomial.X - 1)} : Set nonNoetherianOneDimDomain) ≠ ⊤ := by
  rw [ne_eq, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
  rintro ⟨u, hu⟩; obtain ⟨m, q, rfl⟩ := exists_stageOf u
  let N := max n m
  let p := dirHom n N (le_max_left _ _) (Polynomial.X - 1)
  let q' := dirHom m N (le_max_right _ _) q
  have hmul : p * q' = 1 :=
    stageOf_injective N (by rw [map_mul, stageOf_dirHom, stageOf_dirHom, hu, map_one])
  have hp_deg : p.natDegree = 2 ^ (N - n) := natDegree_iterStepHom_X_sub_one (N - n)
  have hp0 : p ≠ 0 := fun h0 ↦ pow_ne_zero (N - n) (by decide : (2 : ℕ) ≠ 0)
    (by rw [h0, Polynomial.natDegree_zero] at hp_deg; exact hp_deg.symm)
  have hq0 : q' ≠ 0 := fun h0 ↦ zero_ne_one (by simp [h0] at hmul : (0 : Polynomial ℚ) = 1)
  have hdeg := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul hp0 hq0, hp_deg, Polynomial.natDegree_one] at hdeg
  have hpow_pos : 1 ≤ 2 ^ (N - n) := Nat.one_le_two_pow; omega

/-- No finitely generated ideal of `nonNoetherianOneDimDomain` has radical equal to
`nonNoetherianOneDimDomainMaximal`. -/
theorem not_radical_fg_nonNoetherianOneDimDomainMaximal :
    ∀ I : Ideal nonNoetherianOneDimDomain, I.FG → I.radical ≠ nonNoetherianOneDimDomainMaximal := by
  intro I hIFG hrad; obtain ⟨S, rfl⟩ := hIFG; obtain ⟨n, hn⟩ := exists_finset_stageOf S
  let step : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.compRingHom (Polynomial.X ^ 2 - Polynomial.X)
  have hI_le : Ideal.span (S : Set nonNoetherianOneDimDomain) ≤
      Ideal.span {stageOf (n + 1) (Polynomial.X - 1)} := Ideal.span_le.mpr fun s hs ↦ by
    obtain ⟨f, rfl⟩ := hn s hs
    have hsm : stageOf n f ∈ nonNoetherianOneDimDomainMaximal :=
      hrad ▸ Ideal.le_radical (Ideal.subset_span hs)
    rw [nonNoetherianOneDimDomainMaximal_def, RingHom.mem_ker, evalZeroHom_stageOf,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff] at hsm
    have hdvd2 : Polynomial.X - 1 ∣ step Polynomial.X := ⟨Polynomial.X, by
      change Polynomial.X.comp (Polynomial.X ^ 2 - Polynomial.X) = (Polynomial.X - 1) * Polynomial.X
      rw [Polynomial.X_comp]; ring⟩
    obtain ⟨g, hg⟩ := dvd_trans hdvd2 (map_dvd step hsm)
    have hdir : dirHom n (n + 1) (Nat.le_succ n) = step :=
      RingHom.ext fun p ↦ by simp [dirHom, iterStepHom, step]
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← stageOf_dirHom (Nat.le_succ n) f, hdir, hg,
      map_mul]
    exact dvd_mul_right _ _
  obtain ⟨nMax, hnMax_max, hle_nMax⟩ :=
    Ideal.exists_le_maximal _ (span_stageOf_X_sub_one_ne_top (n + 1))
  have hm_eq : nonNoetherianOneDimDomainMaximal = nMax :=
    instIsMaximalNonNoetherianOneDimDomainMaximal.eq_of_le hnMax_max.ne_top
      (hrad ▸ hnMax_max.isPrime.radical_le_iff.mpr (hI_le.trans hle_nMax))
  have hmem : stageOf (n + 1) (Polynomial.X - 1) ∈ nonNoetherianOneDimDomainMaximal :=
    hm_eq ▸ hle_nMax (Ideal.mem_span_singleton_self _)
  rw [nonNoetherianOneDimDomainMaximal_def, RingHom.mem_ker, evalZeroHom_stageOf] at hmem
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hmem
  ring_nf at hmem; exact neg_ne_zero.mpr one_ne_zero hmem

/-- The prime spectrum of `nonNoetherianOneDimDomain` is not a Noetherian topological space. -/
theorem not_noetherianSpace_primeSpectrum_nonNoetherianOneDimDomain :
    ¬ NoetherianSpace (PrimeSpectrum nonNoetherianOneDimDomain) := by
  intro hnoeth
  let m₀ : PrimeSpectrum nonNoetherianOneDimDomain :=
    ⟨nonNoetherianOneDimDomainMaximal, instIsMaximalNonNoetherianOneDimDomainMaximal.isPrime⟩
  let U : Set (PrimeSpectrum nonNoetherianOneDimDomain) := {m₀}ᶜ
  have hU_cov : U ⊆ ⋃ x : nonNoetherianOneDimDomainMaximal, (PrimeSpectrum.basicOpen
      (x : nonNoetherianOneDimDomain) : Set (PrimeSpectrum nonNoetherianOneDimDomain)) :=
    fun p hpU ↦ by
      obtain ⟨x, hxm, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle ↦ hpU (PrimeSpectrum.ext
        (instIsMaximalNonNoetherianOneDimDomainMaximal.eq_of_le p.isPrime.ne_top hle).symm))
      exact mem_iUnion.mpr ⟨⟨x, hxm⟩, hxp⟩
  obtain ⟨F, hF⟩ := (NoetherianSpace.isCompact U).elim_finite_subcover
    (fun x : nonNoetherianOneDimDomainMaximal ↦ (PrimeSpectrum.basicOpen
      (x : nonNoetherianOneDimDomain) : Set (PrimeSpectrum nonNoetherianOneDimDomain)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) hU_cov
  classical
  let I : Ideal nonNoetherianOneDimDomain :=
    Ideal.span ((F.image Subtype.val) : Set nonNoetherianOneDimDomain)
  have hrad : I.radical = nonNoetherianOneDimDomainMaximal := by
    refine le_antisymm (instIsMaximalNonNoetherianOneDimDomainMaximal.isPrime.radical_le_iff.mpr
      (Ideal.span_le.mpr fun _ hx ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact x.2)) ?_
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun P ⟨hIP, hPprime⟩ ↦ ?_
    by_cases hPm : P = nonNoetherianOneDimDomainMaximal
    · exact hPm.ge
    · obtain ⟨x, hxF, hxopen⟩ := mem_iUnion₂.mp (hF (fun heq ↦
        hPm (congrArg PrimeSpectrum.asIdeal heq) :
        (⟨P, hPprime⟩ : PrimeSpectrum nonNoetherianOneDimDomain) ∈ U))
      exact absurd (hIP (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hxF)))) (hxopen : (x : nonNoetherianOneDimDomain) ∉ P)
  exact not_radical_fg_nonNoetherianOneDimDomainMaximal I
    (Submodule.fg_span (Finset.finite_toSet _)) hrad

/-- There exists a commutative ring whose space `regSet R` of proper regular ideals is not
quasi-compact in the coarse lower topology. -/
theorem exists_not_compactSpace_regSet :
    ∃ (R : Type) (_ : CommRing R), ¬ CompactSpace (regSet R) :=
  ⟨Unitization nonNoetherianOneDimDomain
      (ℕ →₀ (nonNoetherianOneDimDomain ⧸ nonNoetherianOneDimDomainMaximal)),
    inferInstance,
    not_compactSpace_regSet_unitizationDirectSum ringKrullDim_nonNoetherianOneDimDomain
      nonNoetherianOneDimDomainMaximal not_radical_fg_nonNoetherianOneDimDomainMaximal⟩

/-- Non-vacuity witness inhabiting all standing hypotheses of Section 4.4's second example. -/
theorem exists_example2_hypotheses :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (m : Ideal D) (_ : m.IsMaximal),
      ringKrullDim D = 1 ∧ ¬ NoetherianSpace (PrimeSpectrum D) ∧
        ∀ I : Ideal D, I.FG → I.radical ≠ m :=
  ⟨nonNoetherianOneDimDomain, inferInstance, instIsDomainNonNoetherianOneDimDomain,
    nonNoetherianOneDimDomainMaximal, instIsMaximalNonNoetherianOneDimDomainMaximal,
    ringKrullDim_nonNoetherianOneDimDomain,
    not_noetherianSpace_primeSpectrum_nonNoetherianOneDimDomain,
    not_radical_fg_nonNoetherianOneDimDomainMaximal⟩

end NonNoetherianOneDimDomainSection

/-! ### Section 3: Case-2 Refutation of Section 4.4 Second Example (`D[X] / (X m)`) -/

section Example2Refutation

/-- The defining ideal `(X m)` of the quotient ring `D[X] ⧸ (X m)` in Section 4.4. -/
@[expose] noncomputable def example2QuotIdeal (D : Type*) [CommRing D] (m : Ideal D) :
    Ideal (Polynomial D) :=
  Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m

/-- Definitional expansion of `example2QuotIdeal`. -/
theorem example2QuotIdeal_def (D : Type*) [CommRing D] (m : Ideal D) : example2QuotIdeal D m =
    Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m := rfl

/-- The ideal `π((X, m))` in `D[X] ⧸ (X m)` from Section 4.4's second example. -/
@[expose] noncomputable def example2Ideal (D : Type*) [CommRing D] (m : Ideal D) :
    Ideal (Polynomial D ⧸ example2QuotIdeal D m) :=
  Ideal.map (Ideal.Quotient.mk (example2QuotIdeal D m))
    (Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m)

/-- Definitional expansion of `example2Ideal`. -/
theorem example2Ideal_def (D : Type*) [CommRing D] (m : Ideal D) :
    example2Ideal D m = Ideal.map (Ideal.Quotient.mk (example2QuotIdeal D m))
      (Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m) := rfl

private lemma mem_map_C_iff {D : Type*} [CommRing D] (m : Ideal D) (P : Polynomial D) :
    P ∈ Ideal.map Polynomial.C m ↔ ∀ k : ℕ, P.coeff k ∈ m := by
  classical
  constructor
  · refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun _ _ _ _ hu hv k ↦ by rw [Polynomial.coeff_add]; exact m.add_mem (hu k) (hv k))
      (fun _ _ _ hu k ↦ by
        rw [smul_eq_mul, Polynomial.coeff_mul]
        exact m.sum_mem fun ij _ ↦ m.mul_mem_left _ (hu ij.2))
    rintro _ ⟨a, ham, rfl⟩ k
    rw [Polynomial.coeff_C]; split_ifs <;> [exact ham; exact m.zero_mem]
  · intro hk; rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem Polynomial.C (hk k))

@[simp]
theorem mem_example2QuotIdeal_iff {D : Type*} [CommRing D] (m : Ideal D) {P : Polynomial D} :
    P ∈ example2QuotIdeal D m ↔ P.coeff 0 = 0 ∧ ∀ k : ℕ, P.coeff k ∈ m := by
  classical
  rw [example2QuotIdeal_def]; constructor
  · intro hP
    refine Submodule.mul_induction_on hP (fun f hf g hg ↦ ?_) (fun _ _ hu hv ↦
      ⟨by simp [hu.1, hv.1],
        fun k ↦ by rw [Polynomial.coeff_add]; exact m.add_mem (hu.2 k) (hv.2 k)⟩)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [mul_assoc]; refine ⟨by simp, fun k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_mul]
      exact m.sum_mem fun ij _ ↦ m.mul_mem_left _ ((mem_map_C_iff m g).mp hg ij.2)
  · rintro ⟨h0, hk⟩; rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    cases k with
    | zero => simp [h0]
    | succ k =>
      have hmon : Polynomial.monomial (k + 1) (P.coeff (k + 1)) =
          (Polynomial.X * Polynomial.monomial k 1) * Polynomial.C (P.coeff (k + 1)) := by
        ext j; cases j <;> simp [Polynomial.coeff_monomial]
      rw [hmon]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨Polynomial.monomial k 1, rfl⟩)
        (Ideal.mem_map_of_mem Polynomial.C (hk (k + 1)))

private lemma mem_spanX_sup_mapC_iff {D : Type*} [CommRing D] (m : Ideal D) (P : Polynomial D) :
    P ∈ Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m ↔
      P.coeff 0 ∈ m := by
  constructor
  · intro hP; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hP
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hu
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add]
    exact (mem_map_C_iff m v).mp hv 0
  · intro h0
    have hsub : P - Polynomial.C (P.coeff 0) ∈
        Ideal.span ({Polynomial.X} : Set (Polynomial D)) := by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]; simp
    simpa using Ideal.add_mem _ (Ideal.mem_sup_left hsub)
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem Polynomial.C h0))

@[simp]
theorem mk_mem_example2Ideal_iff {D : Type*} [CommRing D] (m : Ideal D) (P : Polynomial D) :
    Ideal.Quotient.mk (example2QuotIdeal D m) P ∈ example2Ideal D m ↔ P.coeff 0 ∈ m := by
  rw [example2Ideal_def, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨Q, hQ, hQP⟩
    have h0 : (Q - P).coeff 0 = 0 := ((mem_example2QuotIdeal_iff m).mp (Ideal.Quotient.eq.mp hQP)).1
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0; exact h0 ▸ (mem_spanX_sup_mapC_iff m Q).mp hQ
  · exact fun h0 ↦ ⟨P, (mem_spanX_sup_mapC_iff m P).mpr h0, rfl⟩

theorem mem_example2Ideal_iff {D : Type*} [CommRing D] (m : Ideal D)
    (x : Polynomial D ⧸ example2QuotIdeal D m) : x ∈ example2Ideal D m ↔
      ∃ P : Polynomial D, Ideal.Quotient.mk (example2QuotIdeal D m) P = x ∧ P.coeff 0 ∈ m := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨fun hx ↦ ⟨P, rfl, (mk_mem_example2Ideal_iff m P).mp hx⟩,
    fun ⟨Q, hQP, h0⟩ ↦ hQP ▸ (mk_mem_example2Ideal_iff m Q).mpr h0⟩

/-- The ideal `example2Ideal D m` is maximal in `D[X] ⧸ (X m)` whenever `m` is maximal in `D`. -/
theorem example2Ideal_isMaximal {D : Type*} [CommRing D] (m : Ideal D) [m.IsMaximal] :
    (example2Ideal D m).IsMaximal := by
  let ψ : Polynomial D →+* D ⧸ m := (Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)
  let φ : Polynomial D ⧸ example2QuotIdeal D m →+* D ⧸ m :=
    Ideal.Quotient.lift (example2QuotIdeal D m) ψ fun P hP ↦ by
      rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
        ((mem_example2QuotIdeal_iff m).mp hP).1, map_zero]
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk (example2QuotIdeal D m) (Polynomial.C d), by simp [φ, ψ]⟩
  have hker : RingHom.ker φ = example2Ideal D m := by
    ext x; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [φ, ψ, ← Polynomial.coeff_zero_eq_eval_zero, Ideal.Quotient.eq_zero_iff_mem]
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  rw [← hker]; exact RingHom.ker_isMaximal_of_surjective φ hsurj

/-- The closed family `𝒢 = {Reg(R) ∩ {π(f)R}^↑ | f ∈ m[X]} ∪ {Reg(R) ∩ {π(X)R}^↑}` of subsets of
`regSet (D[X] ⧸ (X m))` from Section 4.4's second example. -/
@[expose] noncomputable def example2ClosedFamily (D : Type*) [CommRing D] (m : Ideal D) :
    Set (Set (regSet (Polynomial D ⧸ example2QuotIdeal D m))) :=
  let up : Ideal (Polynomial D ⧸ example2QuotIdeal D m) →
      Set (regSet (Polynomial D ⧸ example2QuotIdeal D m)) :=
    fun J ↦ ((↑) : regSet (Polynomial D ⧸ example2QuotIdeal D m) →
      WithLower (Ideal (Polynomial D ⧸ example2QuotIdeal D m))) ⁻¹' Ici (WithLower.toLower J)
  { S | ∃ f ∈ Ideal.map Polynomial.C m,
      S = up (Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) f}) } ∪
    { up (Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) Polynomial.X}) }

/-- Definitional expansion of `example2ClosedFamily`. -/
theorem example2ClosedFamily_def (D : Type*) [CommRing D] (m : Ideal D) :
    example2ClosedFamily D m =
      { S | ∃ f ∈ Ideal.map Polynomial.C m, S =
        ((↑) : regSet (Polynomial D ⧸ example2QuotIdeal D m) →
          WithLower (Ideal (Polynomial D ⧸ example2QuotIdeal D m))) ⁻¹'
          Ici (WithLower.toLower (Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) f})) } ∪
      { ((↑) : regSet (Polynomial D ⧸ example2QuotIdeal D m) →
          WithLower (Ideal (Polynomial D ⧸ example2QuotIdeal D m))) ⁻¹' Ici (WithLower.toLower
          (Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) Polynomial.X})) } := rfl

/-- In Section 4.4's second example, the intersection `⋂₀ example2ClosedFamily D m` is nonempty
(it contains `example2Ideal D m`), refuting the claim that `⋂₀ 𝒢 = ∅`. -/
theorem not_sInter_example2ClosedFamily_eq_empty {D : Type*} [CommRing D] [IsDomain D]
    (hdim : ringKrullDim D = 1) (m : Ideal D) [hm : m.IsMaximal] :
    ⋂₀ example2ClosedFamily D m ≠ ∅ := by
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
    have hbot_max : (⊥ : Ideal D).IsMaximal := hbot ▸ hm
    have hle0 : ringKrullDim D ≤ ((0 : ℕ) : WithBot ℕ∞) := Ring.krullDimLE_iff.mp
      (Ring.KrullDimLE.mk₀ fun p hp ↦ (hbot_max.eq_of_le hp.ne_top bot_le) ▸ hbot_max)
    rw [hdim] at hle0; exact absurd hle0 (by decide)
  obtain ⟨c, hcm, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne_bot
  rw [← Set.nonempty_iff_ne_empty]
  refine ⟨⟨WithLower.toLower (example2Ideal D m),
    example2Ideal_mem_regSet m hm.ne_top hcm hc0⟩, fun S hS ↦ ?_⟩
  rcases hS with ⟨f, hf, rfl⟩ | rfl
  · change Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) f} ≤ example2Ideal D m
    rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right hf)
  · change Ideal.span {Ideal.Quotient.mk (example2QuotIdeal D m) Polynomial.X} ≤ example2Ideal D m
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

private lemma mk_mem_nonZeroDivisors_of_coeff_zero_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    (m : Ideal D) [m.IsMaximal] {F : Polynomial D} (hF0 : F.coeff 0 ≠ 0)
    (hFm : F ∉ Ideal.map Polynomial.C m) :
    Ideal.Quotient.mk (example2QuotIdeal D m) F ∈
      nonZeroDivisors (Polynomial D ⧸ example2QuotIdeal D m) := by
  let qPoly : Polynomial D →+* Polynomial (D ⧸ m) := Polynomial.mapRingHom (Ideal.Quotient.mk m)
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  have hqF_ne : qPoly F ≠ 0 := fun h0 ↦ hFm ((mem_map_C_iff m F).mpr fun k ↦ by
    simpa [qPoly, Ideal.Quotient.eq_zero_iff_mem] using
      congrArg (fun p : Polynomial (D ⧸ m) ↦ p.coeff k) h0)
  have hmain : ∀ y : Polynomial D ⧸ example2QuotIdeal D m,
      Ideal.Quotient.mk (example2QuotIdeal D m) F * y = 0 → y = 0 := fun y hy ↦ by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_example2QuotIdeal_iff] at hy
    have hP0 : P.coeff 0 = 0 :=
      (mul_eq_zero.mp (by simpa using hy.1 : F.coeff 0 * P.coeff 0 = 0)).resolve_left hF0
    have hqP0 : qPoly P = 0 := (mul_eq_zero.mp (by
      ext k; dsimp [qPoly]; rw [← Polynomial.map_mul, Polynomial.coeff_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy.2 k) : qPoly F * qPoly P = 0)).resolve_left
      hqF_ne
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_example2QuotIdeal_iff]
    exact ⟨hP0, fun k ↦ by
      simpa [qPoly, Ideal.Quotient.eq_zero_iff_mem] using
        congrArg (fun p : Polynomial (D ⧸ m) ↦ p.coeff k) hqP0⟩
  exact mem_nonZeroDivisors_iff.mpr ⟨hmain, fun y hy ↦ hmain y (by rwa [mul_comm])⟩

/-- Every maximal ideal of `D[X] ⧸ (X m)` is regular whenever `D` is an integral domain and `m`
is a maximal ideal of `D`. -/
theorem maxSet_subset_regSet_quot_X_mul {D : Type*} [CommRing D] [IsDomain D]
    (m : Ideal D) [hm : m.IsMaximal] :
    maxSet (Polynomial D ⧸ example2QuotIdeal D m) ⊆
      regSet (Polynomial D ⧸ example2QuotIdeal D m) := by
  intro M hM; rw [mem_maxSet_iff] at hM; rw [mem_regSet_iff]; refine ⟨hM.ne_top, ?_⟩
  let π := Ideal.Quotient.mk (example2QuotIdeal D m)
  let Q : Ideal (Polynomial D) := (WithLower.ofLower M).comap π
  have hQ_max : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  by_cases hex : ∃ F ∈ Q, F.coeff 0 ∉ m
  · obtain ⟨F, hFQ, hFm0⟩ := hex
    exact ⟨π F, hFQ, mk_mem_nonZeroDivisors_of_coeff_zero_ne_zero m
      (fun h0 ↦ hFm0 (h0 ▸ m.zero_mem)) (fun hmem ↦ hFm0 ((mem_map_C_iff m F).mp hmem 0))⟩
  · push Not at hex
    have hsup_ne_top :
        Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m ≠ ⊤ :=
      fun htop ↦ hm.ne_top ((Ideal.eq_top_iff_one m).mpr
        (by simpa using (mem_spanX_sup_mapC_iff m 1).mp (htop ▸ Submodule.mem_top)))
    have hQ_eq : Q = Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m :=
      hQ_max.eq_of_le hsup_ne_top fun F hFQ ↦ (mem_spanX_sup_mapC_iff m F).mpr (hex F hFQ)
    by_cases hm_bot : m = ⊥
    · have hXQ : Polynomial.X ∈ Q := hQ_eq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      have hX_left : ∀ y : Polynomial D ⧸ example2QuotIdeal D m, π Polynomial.X * y = 0 →
          y = 0 := fun y hy ↦ by
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_example2QuotIdeal_iff] at hy
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_example2QuotIdeal_iff]
        have hPm : ∀ k : ℕ, P.coeff k ∈ m :=
          fun k ↦ by simpa [Polynomial.coeff_X_mul] using hy.2 (k + 1)
        exact ⟨by have h0 := hPm 0; rwa [hm_bot, Submodule.mem_bot] at h0, hPm⟩
      exact ⟨π Polynomial.X, hXQ, mem_nonZeroDivisors_iff.mpr
        ⟨hX_left, fun y hy ↦ hX_left y (by rwa [mul_comm])⟩⟩
    · obtain ⟨c, hcm, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_bot
      have hmemQ : Polynomial.X + Polynomial.C c ∈ Q := by
        rw [hQ_eq, mem_spanX_sup_mapC_iff]; simp [hcm]
      exact ⟨π (Polynomial.X + Polynomial.C c), hmemQ, mk_X_add_C_mem_nonZeroDivisors m hcm hc0⟩

/-- For any integral domain `D` and maximal ideal `m` of `D`, the space `regSet (D[X] ⧸ (X m))`
is always quasi-compact. -/
theorem compactSpace_regSet_quot_X_mul {D : Type*} [CommRing D] [IsDomain D]
    (m : Ideal D) [m.IsMaximal] : CompactSpace (regSet (Polynomial D ⧸ example2QuotIdeal D m)) :=
  compactSpace_regSet (Or.inr (Or.inr (maxSet_subset_regSet_quot_X_mul m)))

/-- Strong refutation of Section 4.4's second example without requiring `hspec` or `hm`: for every
one-dimensional integral domain `D` and maximal ideal `m`, `regSet (D[X] ⧸ (X m))` is
quasi-compact. -/
theorem not_not_compactSpace_regSet_quot_X_mul {D : Type*} [CommRing D] [IsDomain D] :
    ringKrullDim D = 1 → ∀ (m : Ideal D) [m.IsMaximal],
      ¬ ¬ CompactSpace (regSet (Polynomial D ⧸ example2QuotIdeal D m)) :=
  fun _ m _ ↦ not_not.mpr (compactSpace_regSet_quot_X_mul m)

/-- Case-2 refutation of Section 4.4's second example (`ideal_spectral_spaces.tex:344-348`): under
all standing and local hypotheses of the example, `regSet (D[X] ⧸ (X m))` is quasi-compact, so
`¬ CompactSpace (regSet (D[X] ⧸ (X m)))` is false. -/
theorem refute_example2_not_compactSpace_regSet {D : Type*} [CommRing D] [IsDomain D] :
    ringKrullDim D = 1 → ∀ (m : Ideal D) [m.IsMaximal], ¬ NoetherianSpace (PrimeSpectrum D) →
      (∀ I : Ideal D, I.FG → I.radical ≠ m) →
      ¬ ¬ CompactSpace (regSet (Polynomial D ⧸ example2QuotIdeal D m)) :=
  fun _ m _ _ _ ↦ not_not.mpr (compactSpace_regSet_quot_X_mul m)

/-- Negated universal form of the Case-2 refutation, combining
`refute_example2_not_compactSpace_regSet` with the non-vacuity witness
`exists_example2_hypotheses`. -/
theorem not_forall_example2_not_compactSpace_regSet :
    ¬ (∀ (D : Type) [CommRing D] [IsDomain D], ringKrullDim D = 1 →
      ∀ (m : Ideal D) [m.IsMaximal], ¬ NoetherianSpace (PrimeSpectrum D) →
        (∀ I : Ideal D, I.FG → I.radical ≠ m) →
        ¬ CompactSpace (regSet (Polynomial D ⧸ example2QuotIdeal D m))) := by
  intro hall; obtain ⟨D, _, _, m, _, hdim, hspec, hm⟩ := exists_example2_hypotheses
  exact refute_example2_not_compactSpace_regSet hdim m hspec hm (hall D hdim m hspec hm)

end Example2Refutation

end Papers.arxiv_2209_12960
