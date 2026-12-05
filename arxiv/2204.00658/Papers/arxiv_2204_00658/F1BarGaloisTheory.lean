module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.F1BarDefs
public import Papers.arxiv_2204_00658.F1GaloisTheory

import Mathlib.Tactic.TypeStar

/-!
# Galois Theory over $\overline{\mathbb{F}}_1$ and $\hat{\mathbb{Z}}$ Centralizers

Formalization of Section 4 (`app:f1-galois`) of Xavier Caruso, Agnès David, and Ariane Mézard,
*Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658`), under standard Lean
axioms. For functor-level $\hat{\mathbb{Z}}$ centralizers and naturality obstructions on
$\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$, see
`Papers.arxiv_2204_00658.F1BarFunctorCentralizers`.

## Main declarations

- `exists_factor_vectF1Bar_of_finite`: finite-domain factorization through `scalarExtPowToBar n`.
- `ContAutFrobZHat`, `autFrobContinuous_zHat_mulEquiv`,
  `autFrobContinuous_zHat_mulEquiv_addRight_one`: profinite Frobenius centralizer of
  $\hat{\mathbb{Z}}$.
- `discrete_zHat_frobComm_nonTranslation`, `zHat_eq_one_of_sq_eq_one`,
  `not_nonempty_mulEquiv_autFrobPerm_zHat`, `not_nonempty_mulEquiv_autFrob_aResBar_stdOne`:
  discrete non-isomorphism disproofs.
- `aResBarFrobAut`, `aResBarPointAutEquivPerm`, `contAutFrob_aResBar_point_mulEquiv`,
  `aResBarStdOneAutEquivPerm`, `contAutFrob_aResBar_stdOne_mulEquiv`,
  `f1BarGalois_nonvacuity`: $\hat{\mathbb{Z}}$ Galois groups on point and standard objects
  together with an unconditional non-degenerate witness.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Appendix A.2 (`app:f1-galois`, lines 1308--1352).
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u v

private theorem mem_comp_ofFun_left {U V W : VectF1.{u}} (f : U.carrier → V.carrier)
    (g : V ⟶ W) (x : U.carrier) (z : W.carrier) :
    z ∈ (VectF1.ofFun f ≫ g).toFun x ↔ z ∈ g.toFun (f x) := by
  rw [VectF1.comp_toFun, PFun.comp_apply, VectF1.ofFun_toFun]
  exact Part.mem_bind_iff.trans
    ⟨fun ⟨_, hy, hz⟩ ↦ (Part.mem_some_iff.mp hy) ▸ hz, fun hz ↦ ⟨f x, Part.mem_some _, hz⟩⟩

private theorem mem_comp_ofFun_right {U V W : VectF1.{u}} (f : U ⟶ V)
    (g : V.carrier → W.carrier) (x : U.carrier) (z : W.carrier) :
    z ∈ (f ≫ VectF1.ofFun g).toFun x ↔ ∃ y ∈ f.toFun x, z = g y := by
  rw [VectF1.comp_toFun, PFun.comp_apply, VectF1.ofFun_toFun]
  exact Part.mem_bind_iff.trans (exists_congr fun _ ↦ and_congr_right fun _ ↦ Part.mem_some_iff)

private theorem ofFun_not_natural_of_mem {C : Type*} [Category C] (F : C ⥤ VectF1.{u})
    {V : C} (f : V ⟶ V) (φ : Equiv.Perm (F.obj V).carrier) {x y : (F.obj V).carrier}
    (hxy : y ∈ (F.map f).toFun x) (hnot : φ y ∉ (F.map f).toFun (φ x)) :
    F.map f ≫ VectF1.ofFun φ ≠ VectF1.ofFun φ ≫ F.map f := fun h ↦
  hnot ((mem_comp_ofFun_left φ (F.map f) x (φ y)).mp
    (h ▸ (mem_comp_ofFun_right (F.map f) φ x (φ y)).mpr ⟨y, hxy, rfl⟩))

private noncomputable def natAutPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}} (X : C) :
    Aut F →* Equiv.Perm (F.obj X).carrier :=
  ⟨⟨fun η ↦ vectF1_autMulEquiv (F.obj X) (Aut.of (η.asIso.app X)),
    map_one (vectF1_autMulEquiv (F.obj X))⟩,
    fun η₁ η₂ ↦ map_mul (vectF1_autMulEquiv (F.obj X))
      (Aut.of (η₁.asIso.app X)) (Aut.of (η₂.asIso.app X))⟩

private theorem natAut_ext {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    {η₁ η₂ : Aut F} (h : ∀ X, natAutPerm X η₁ = natAutPerm X η₂) : η₁ = η₂ := by
  apply Aut.ext; apply Iso.ext; ext X : 2
  exact congrArg (fun a : Aut (F.obj X) ↦ a.asIso.hom)
    ((vectF1_autMulEquiv (F.obj X)).injective (h X))

private noncomputable def natAutOfPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier)
    (hfwd : ∀ {X Y} (f : X ⟶ Y) x y, y ∈ (F.map f).toFun x → p Y y ∈ (F.map f).toFun (p X x))
    (hbwd : ∀ {X Y} (f : X ⟶ Y) x y, y ∈ (F.map f).toFun x →
      (p Y).symm y ∈ (F.map f).toFun ((p X).symm x)) : Aut F :=
  Aut.of <| NatIso.ofComponents
    (fun X ↦ ((vectF1_autMulEquiv (F.obj X)).symm (p X)).asIso) fun {X Y} f ↦
      VectF1.hom_ext <| PFun.ext fun x y ↦ by
        simp only [vectF1_autMulEquiv_symm_hom]
        exact (mem_comp_ofFun_right _ _ _ _).trans <| Iff.trans
          ⟨fun ⟨z, hz, hy⟩ ↦ hy.symm ▸ hfwd f x z hz,
           fun hy ↦ ⟨(p Y).symm y, by simpa using hbwd f (p X x) y hy,
             ((p Y).apply_symm_apply y).symm⟩⟩
          (mem_comp_ofFun_left _ _ _ _).symm

private theorem natAutPerm_ofPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier) (hfwd hbwd) (X : C) :
    natAutPerm X (natAutOfPerm p hfwd hbwd) = p X :=
  (vectF1_autMulEquiv (F.obj X)).apply_symm_apply _

private theorem natAutPerm_naturality_mem {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (η : Aut F) {X Y : C} (f : X ⟶ Y) {x : (F.obj X).carrier}
    {y : (F.obj Y).carrier} (hxy : y ∈ (F.map f).toFun x) :
    natAutPerm Y η y ∈ (F.map f).toFun (natAutPerm X η x) := by
  have happ (Z : C) : η.asIso.hom.app Z = VectF1.ofFun (natAutPerm Z η) := by
    have h := congrArg (fun a ↦ a.asIso.hom)
      ((vectF1_autMulEquiv (F.obj Z)).symm_apply_apply (Aut.of (η.asIso.app Z)))
    rw [vectF1_autMulEquiv_symm_hom] at h; exact h.symm
  have hnat := congrArg (fun m ↦ m.toFun x) (η.asIso.hom.naturality f)
  rw [happ X, happ Y] at hnat
  exact (mem_comp_ofFun_left _ _ _ _).mp <| hnat ▸
    (mem_comp_ofFun_right _ _ _ _).mpr ⟨y, hxy, rfl⟩

private theorem commute_iff_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y : G} {z : H} (hz : e y = z) : Commute x y ↔ Commute (e x) z := by
  rw [← hz]; exact ⟨fun h ↦ h.map e, fun h ↦ e.injective (by rw [map_mul, map_mul]; exact h)⟩

private def subgroupEquivOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Subgroup G} {T : Subgroup H} (h : ∀ g, g ∈ S ↔ e g ∈ T) : S ≃* T :=
  ⟨⟨fun g ↦ ⟨e g.1, (h g.1).mp g.2⟩,
    fun t ↦ ⟨e.symm t.1, (h (e.symm t.1)).mpr (by rw [e.apply_symm_apply]; exact t.2)⟩,
    fun g ↦ Subtype.ext (e.symm_apply_apply g.1), fun t ↦ Subtype.ext (e.apply_symm_apply t.1)⟩,
    fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1)⟩

private def autFrobEquivOfMulEquiv {C : Type*} [Category C] {X : C} {α : Type u}
    (e : Aut X ≃* Equiv.Perm α) {φ : Aut X} {ψ : Equiv.Perm α}
    (h : e φ = ψ) : AutFrob φ ≃* AutFrobPerm α ψ :=
  subgroupEquivOfMulEquiv e fun _ ↦
    (mem_AutFrob.trans (commute_iff_map e h)).trans mem_AutFrobPerm.symm

/-! ### 4. $\overline{\mathbb{F}}_1$-vector spaces and $\hat{\mathbb{Z}}$ Galois groups -/

/-- Any morphism in `VectF1Bar` with finite domain factors through `scalarExtPowToBar n`. -/
theorem exists_factor_vectF1Bar_of_finite {V W : VectF1Bar.{u}} [Finite V.carrier] (f : V ⟶ W) :
    ∃ (n : ℕ+) (g : VectF1Pow.of n V.carrier ⟶ VectF1Pow.of n W.carrier),
      (scalarExtPowToBar n).map g = f := by
  classical
  let _ : Fintype V.carrier := Fintype.ofFinite V.carrier
  choose T hTpos hTper using f.periodic'
  let n : ℕ+ := ⟨Finset.univ.lcm T, Nat.pos_of_ne_zero fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨x, _, hx⟩; exact (hTpos x).ne' hx⟩
  let g : VectF1Pow.of n V.carrier ⟶ VectF1Pow.of n W.carrier := ⟨fun k x ↦ f.component k.val x⟩
  refine ⟨n, g, VectF1Bar.hom_ext <| funext fun i ↦ funext fun (x : V.carrier) ↦ ?_⟩
  have hcomp : ((scalarExtPowToBar n).map g).component i x = f.component (i : ZMod n).val x := rfl
  rcases (Finset.dvd_lcm (Finset.mem_univ x) : T x ∣ (n : ℕ)) with ⟨q, hq⟩
  have hperN : Function.Periodic (fun j ↦ f.component j x) (n : ℕ) := fun j ↦ by
    have h := (hTper x).nsmul q j; simp only [nsmul_eq_mul] at h
    exact (congrArg (fun m ↦ f.component (j + m) x) (hq.trans (mul_comm _ _))).trans h
  exact hcomp.trans <| (congrArg (fun k ↦ f.component k x) (ZMod.val_natCast (n := n) i)).trans
    (hperN.map_mod_nat i)

/-- Subgroup of homeomorphisms of $\hat{\mathbb{Z}}$ commuting with $x \mapsto x + 1$. -/
def ContAutFrobZHat : Subgroup (Equiv.Perm (Additive TauCeti.zHat.{u})) where
  carrier := { f | Continuous f ∧ Continuous f.symm ∧ ∀ x, f (x + 1) = f x + 1 }
  one_mem' := ⟨continuous_id, continuous_id, fun _ ↦ rfl⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.1.comp hf.2.1, fun x ↦ by
    rw [Equiv.Perm.mul_apply, hg.2.2, hf.2.2, Equiv.Perm.mul_apply]⟩
  inv_mem' {f} hf := ⟨hf.2.1, hf.1, fun x ↦ f.injective <| by
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hf.2.2, Equiv.apply_symm_apply]⟩

/-- Membership characterization for `ContAutFrobZHat`. -/
@[simp] theorem mem_ContAutFrobZHat {f : Equiv.Perm (Additive TauCeti.zHat.{u})} :
    f ∈ ContAutFrobZHat.{u} ↔
      Continuous f ∧ Continuous f.symm ∧ ∀ x, f (x + 1) = f x + 1 := by rfl

private theorem contAutFrobZHat_eq_add (f : ContAutFrobZHat.{u}) :
    ∀ x : Additive TauCeti.zHat.{u}, f.1 x = x + f.1 0 := by
  have hint : ∀ k : ℤ,
      f.1 (k : Additive TauCeti.zHat.{u}) = (k : Additive TauCeti.zHat.{u}) + f.1 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Int.cast_add, Int.cast_one, f.2.2.2, ih]; ring
    | pred k ih =>
      have h1 := f.2.2.2 ((-k - 1 : ℤ) : Additive TauCeti.zHat.{u})
      have h2 : ((-k - 1 : ℤ) : Additive TauCeti.zHat.{u}) + 1 =
          ((-k : ℤ) : Additive TauCeti.zHat.{u}) := by push_cast; ring
      rw [h2, ih] at h1; rw [eq_sub_of_add_eq h1.symm]; push_cast; ring
  exact congrFun (TauCeti.zHat.denseRange_intCast.equalizer f.2.1
    (continuous_id.add continuous_const) (funext hint))

/-- Homeomorphisms of $\hat{\mathbb{Z}}$ commuting with $x \mapsto x + 1$ form $\hat{\mathbb{Z}}$.
-/
noncomputable def autFrobContinuous_zHat_mulEquiv : ContAutFrobZHat.{u} ≃* TauCeti.zHat.{u} :=
  ⟨⟨fun f ↦ (f.1 0).toMul,
    fun a ↦ ⟨Equiv.addRight (Additive.ofMul a), mem_ContAutFrobZHat.mpr
      ⟨continuous_id.add continuous_const, continuous_id.add continuous_const,
        fun _ ↦ by simp [add_right_comm]⟩⟩,
    fun f ↦ Subtype.ext <| Equiv.ext fun x ↦ (contAutFrobZHat_eq_add f x).symm,
    fun a ↦ by change (0 + Additive.ofMul a).toMul = a; simp⟩,
    fun f g ↦ by
      change (f.1 (g.1 0)).toMul = (f.1 0).toMul * (g.1 0).toMul
      rw [contAutFrobZHat_eq_add f (g.1 0), add_comm]; rfl⟩

/-- `autFrobContinuous_zHat_mulEquiv` maps translation by $1$ to `TauCeti.zHat.gen`. -/
theorem autFrobContinuous_zHat_mulEquiv_addRight_one :
    autFrobContinuous_zHat_mulEquiv.{u}
      ⟨Equiv.addRight 1, mem_ContAutFrobZHat.mpr
        ⟨continuous_id.add continuous_const,
          continuous_id.add continuous_const, fun _ ↦ rfl⟩⟩ = TauCeti.zHat.gen := by
  change ((0 : Additive TauCeti.zHat.{u}) + 1).toMul = TauCeti.zHat.gen
  rw [zero_add]; exact TauCeti.zHat.toMul_one

private theorem exists_not_mem_range_intCast :
    ∃ c : Additive TauCeti.zHat.{0}, c ∉ Set.range (Int.cast : ℤ → Additive TauCeti.zHat.{0}) := by
  let seq : ∀ n : ℕ+, ZMod n := fun n ↦ ∑ k ∈ Finset.range (n : ℕ), ((k.factorial : ℕ) : ZMod n)
  obtain ⟨c, hc, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq seq fun m n h ↦ by
    simp only [seq, map_sum, map_natCast]
    exact (Finset.sum_subset (Finset.range_mono (Nat.le_of_dvd n.pos h)) fun k _ hkm ↦
      (ZMod.natCast_eq_zero_iff k.factorial m).mpr
        (Nat.dvd_factorial m.pos (by simpa [Finset.mem_range] using hkm))).symm
  have hfac : ∀ m : ℕ, 4 ≤ m → (∑ k ∈ Finset.range m, k.factorial) + m < m.factorial := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm _ =>
      rw [Finset.sum_range_succ, Nat.factorial_succ]
      have h3 := Nat.mul_le_mul_right m.factorial (by omega : 3 ≤ m + 1)
      have h1 := Nat.factorial_pos m; omega
  refine ⟨c, ?_⟩; rintro ⟨z, hz⟩
  let m : ℕ := z.natAbs + 4; let M : ℕ+ := ⟨m.factorial, Nat.factorial_pos m⟩
  let S : ℕ := ∑ k ∈ Finset.range m, k.factorial
  have hzM : (z : ZMod M) = (S : ZMod M) := by
    have htoM : TauCeti.zHat.toZMod M c = (S : ZMod M) := by
      rw [hc M]; simp only [seq, S, Nat.cast_sum]
      exact (Finset.sum_subset (Finset.range_mono (Nat.self_le_factorial m)) fun k _ hkm ↦
        (ZMod.natCast_eq_zero_iff k.factorial M).mpr
          (Nat.factorial_dvd_factorial (by simpa [Finset.mem_range] using hkm))).symm
    simpa [htoM] using congrArg (TauCeti.zHat.toZMod M) hz
  have hS_ge : z.natAbs < S := lt_of_lt_of_le
    (lt_of_lt_of_le (by omega) (Nat.self_le_factorial (m - 1)))
    (Finset.single_le_sum (f := Nat.factorial) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))
  have hbound : S + m < (M : ℕ) := hfac m (by omega)
  have hle := Int.le_of_dvd (by omega : (0 : ℤ) < (S : ℤ) - z)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [sub_eq_zero, hzM]))
  omega

/-- The profinite group $\hat{\mathbb{Z}}$ is $2$-torsion-free. -/
theorem zHat_eq_one_of_sq_eq_one {z : TauCeti.zHat.{u}} (hz : z ^ 2 = 1) : z = 1 := by
  apply Additive.ofMul.injective; refine TauCeti.zHat.ext_of_toZMod fun n ↦ ?_
  let m : ℕ+ := ⟨2 * (n : ℕ), Nat.mul_pos (by decide) n.pos⟩
  have hadd : Additive.ofMul z + Additive.ofMul z = 0 := by
    change Additive.ofMul (z * z) = Additive.ofMul 1; rw [← sq, hz]
  have hx2 : ((2 * (TauCeti.zHat.toZMod m (Additive.ofMul z)).val : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul, ← map_add, hadd, map_zero]
  have hdvd : (n : ℕ) ∣ (TauCeti.zHat.toZMod m (Additive.ofMul z)).val :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hx2)
  have hnm : (n : ℕ) ∣ (m : ℕ) := ⟨2, mul_comm _ _⟩
  have hcast := congrArg (fun φ ↦ φ (Additive.ofMul z)) (TauCeti.zHat.castHom_comp_toZMod hnm)
  change ZMod.castHom hnm (ZMod n) (TauCeti.zHat.toZMod m (Additive.ofMul z)) =
    TauCeti.zHat.toZMod n (Additive.ofMul z) at hcast
  rw [ofMul_one, map_zero, ← hcast, ZMod.castHom_apply, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

private theorem exists_involution_autFrobPerm_zHat :
    ∃ (c : Additive TauCeti.zHat.{0})
      (σ : AutFrobPerm (Additive TauCeti.zHat.{0}) (Equiv.addRight 1)),
      c ∉ Set.range (Int.cast : ℤ → Additive TauCeti.zHat.{0}) ∧ σ.1 0 = c ∧ σ ^ 2 = 1 := by
  classical
  obtain ⟨c, hc⟩ := exists_not_mem_range_intCast
  let R : Set (Additive TauCeti.zHat.{0}) := Set.range (Int.cast : ℤ → Additive TauCeti.zHat.{0})
  have hR_add (x) : x + 1 ∈ R ↔ x ∈ R := ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by push_cast; rw [hk]; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨k + 1, by push_cast; rw [hk]⟩⟩
  have hdisj (x) (hx : x ∈ R) : x + c ∉ R := fun ⟨l, hl⟩ ↦
    let ⟨k, hk⟩ := hx; hc ⟨l - k, by push_cast; rw [hl, hk]; ring⟩
  let g (x : Additive TauCeti.zHat.{0}) : Additive TauCeti.zHat.{0} :=
    if x ∈ R then x + c else if x - c ∈ R then x - c else x
  have hinv : Function.Involutive g := fun x ↦ by
    by_cases hx : x ∈ R
    · simp only [g, hx, ↓reduceIte, hdisj x hx, add_sub_cancel_right]
    · by_cases hxc : x - c ∈ R <;> simp only [g, hx, hxc, ↓reduceIte, sub_add_cancel]
  let σ : Equiv.Perm (Additive TauCeti.zHat.{0}) := ⟨g, g, hinv, hinv⟩
  have hcomm : σ ∈ AutFrobPerm (Additive TauCeti.zHat.{0}) (Equiv.addRight 1) :=
    mem_AutFrobPerm_iff_forall.mpr fun x ↦ by
      have hxc_add : x + 1 - c ∈ R ↔ x - c ∈ R := by
        rw [add_sub_right_comm]; exact hR_add (x - c)
      change g (x + 1) = g x + 1
      by_cases hx : x ∈ R
      · simp only [g, hx, hR_add x, ↓reduceIte, add_right_comm]
      · by_cases hxc : x - c ∈ R
        · simp only [g, hx, hxc, hR_add x, hxc_add, ↓reduceIte]; exact add_sub_right_comm x 1 c
        · simp only [g, hx, hxc, hR_add x, hxc_add, ↓reduceIte]
  have h0R : (0 : Additive TauCeti.zHat.{0}) ∈ R := ⟨0, by simp⟩
  have hσ0 : σ 0 = c := by change g 0 = c; simp only [g, h0R, ↓reduceIte, zero_add]
  exact ⟨c, ⟨σ, hcomm⟩, hc, hσ0, Subtype.ext <| Equiv.ext fun x ↦ hinv x⟩

/-- Without continuity, there is a permutation of $\hat{\mathbb{Z}}$ commuting with
$x \mapsto x + 1$ that is not a translation. -/
theorem discrete_zHat_frobComm_nonTranslation :
    ∃ f : Equiv.Perm (Additive TauCeti.zHat.{0}),
      (∀ x, f (x + 1) = f x + 1) ∧ ¬ ∃ a : Additive TauCeti.zHat.{0}, ∀ x, f x = x + a := by
  obtain ⟨c, σ, hc, hσ0, hsq⟩ := exists_involution_autFrobPerm_zHat
  refine ⟨σ.1, mem_AutFrobPerm_iff_forall.mp σ.2, ?_⟩
  rintro ⟨a, ha⟩
  have hac : a = c := by simpa [hσ0] using (ha 0).symm
  have hsc : σ.1 c = 0 := by rw [← hσ0]; exact congrArg (fun τ : AutFrobPerm _ _ ↦ τ.1 0) hsq
  have h2c : (c.toMul) ^ 2 = 1 := by
    have hadd : c + c = 0 := by
      calc c + c = c + a := by rw [hac]
        _ = σ.1 c := (ha c).symm
        _ = 0 := hsc
    change Additive.ofMul (c.toMul * c.toMul) = Additive.ofMul 1 at hadd
    rw [← sq] at hadd; exact Additive.ofMul.injective hadd
  exact hc ⟨0, by simpa using congrArg Additive.ofMul (zHat_eq_one_of_sq_eq_one h2c).symm⟩

/-- The discrete Frobenius centralizer on $\hat{\mathbb{Z}}$ is not isomorphic to
$\hat{\mathbb{Z}}$. -/
theorem not_nonempty_mulEquiv_autFrobPerm_zHat :
    ¬ Nonempty (AutFrobPerm (Additive TauCeti.zHat.{0}) (Equiv.addRight 1) ≃*
      TauCeti.zHat.{0}) := by
  rintro ⟨e⟩
  obtain ⟨c, σ, hc, hσ0, hsq⟩ := exists_involution_autFrobPerm_zHat
  have hesq : (e σ) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have h1 : σ.1 0 = 0 := congrArg (fun τ : AutFrobPerm _ _ ↦ τ.1 0)
    (e.injective ((zHat_eq_one_of_sq_eq_one hesq).trans (map_one e).symm))
  exact hc ⟨0, by simpa [hσ0] using h1.symm⟩

/-- Categorical Frobenius automorphism of `aResBar.obj V`. -/
noncomputable def aResBarFrobAut (V : VectF1Bar.{u}) : Aut (aResBar.{u}.obj V) :=
  (vectF1_autMulEquiv (aResBar.{u}.obj V)).symm (aResBarFrob V)

/-- Forward morphism of `aResBarFrobAut` is `VectF1.ofFun (aResBarFrob V)`. -/
@[simp] theorem aResBarFrobAut_hom (V : VectF1Bar.{u}) :
    (aResBarFrobAut.{u} V).asIso.hom = VectF1.ofFun (aResBarFrob V) :=
  vectF1_autMulEquiv_symm_hom (aResBarFrob V)

/-- Inverse morphism of `aResBarFrobAut` is `VectF1.ofFun (aResBarFrob V).symm`. -/
@[simp] theorem aResBarFrobAut_inv (V : VectF1Bar.{u}) :
    (aResBarFrobAut.{u} V).asIso.inv = VectF1.ofFun (aResBarFrob V).symm :=
  vectF1_autMulEquiv_symm_inv (aResBarFrob V)

/-- Evaluating `vectF1_autMulEquiv` on `aResBarFrobAut` recovers `aResBarFrob`. -/
theorem vectF1_autMulEquiv_aResBarFrobAut (V : VectF1Bar.{u}) :
    vectF1_autMulEquiv (aResBar.{u}.obj V) (aResBarFrobAut.{u} V) = aResBarFrob V :=
  (vectF1_autMulEquiv (aResBar.{u}.obj V)).apply_symm_apply (aResBarFrob V)

private def prodUniquePermMulEquiv (α X : Type*) [Unique X] :
    Equiv.Perm (α × X) ≃* Equiv.Perm α where
  toFun σ := ⟨fun a ↦ (σ (a, default)).1, fun a ↦ (σ.symm (a, default)).1,
    fun a ↦ by
      have h : ((σ (a, default)).1, (default : X)) = σ (a, default) :=
        Prod.ext rfl (Subsingleton.elim _ _)
      dsimp only; rw [h, σ.symm_apply_apply],
    fun a ↦ by
      have h : ((σ.symm (a, default)).1, (default : X)) = σ.symm (a, default) :=
        Prod.ext rfl (Subsingleton.elim _ _)
      dsimp only; rw [h, σ.apply_symm_apply]⟩
  invFun τ := ⟨fun p ↦ (τ p.1, p.2), fun p ↦ (τ.symm p.1, p.2),
    fun p ↦ Prod.ext (τ.symm_apply_apply p.1) rfl, fun p ↦ Prod.ext (τ.apply_symm_apply p.1) rfl⟩
  left_inv σ := Equiv.ext fun p ↦ by
    have h1 : ((σ (p.1, default)).1, p.2) = σ (p.1, default) :=
      Prod.ext rfl (Subsingleton.elim _ _)
    exact h1.trans (congrArg σ (Prod.ext rfl (Subsingleton.elim _ _)))
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' σ τ := Equiv.ext fun a ↦
    congrArg (fun q ↦ (σ q).1) (Prod.ext rfl (Subsingleton.elim (τ (a, default)).2 default))

private noncomputable def aResBarUniqueAutEquivPerm (X : Type u) [Unique X] :
    Aut (aResBar.{u}.obj (VectF1Bar.of X)) ≃* Equiv.Perm (Additive TauCeti.zHat.{u}) :=
  (vectF1_autMulEquiv (aResBar.{u}.obj (VectF1Bar.of X))).trans
    (prodUniquePermMulEquiv (Additive TauCeti.zHat.{u}) X)

private theorem aResBarUniqueAutEquivPerm_frob (X : Type u) [Unique X] :
    aResBarUniqueAutEquivPerm X (aResBarFrobAut.{u} (VectF1Bar.of X)) =
      Equiv.addRight (1 : Additive TauCeti.zHat.{u}) := by
  refine Equiv.ext fun a ↦ ?_
  change (prodUniquePermMulEquiv (Additive TauCeti.zHat.{u}) X
    (vectF1_autMulEquiv (aResBar.{u}.obj (VectF1Bar.of X))
      (aResBarFrobAut.{u} (VectF1Bar.of X)))) a = a + 1
  rw [vectF1_autMulEquiv_aResBarFrobAut]
  exact congrArg Prod.fst (aResBarFrob_apply (VectF1Bar.of X) (a, default))

private theorem aResBarUniqueAutEquivPerm_hom_toFun (X : Type u) [Unique X]
    (f : Aut (aResBar.{u}.obj (VectF1Bar.of X))) (a : Additive TauCeti.zHat.{u}) (x : X) :
    f.asIso.hom.toFun (a, x) = Part.some (aResBarUniqueAutEquivPerm.{u} X f a, x) := by
  have h1 := vectF1_autMulEquiv_hom_toFun f (a, x)
  have h2 : vectF1_autMulEquiv (aResBar.{u}.obj (VectF1Bar.of X)) f (a, x) =
      (aResBarUniqueAutEquivPerm.{u} X f a, x) := by
    change vectF1_autMulEquiv (aResBar.{u}.obj (VectF1Bar.of X)) f (a, x) =
      ((vectF1_autMulEquiv (aResBar.{u}.obj (VectF1Bar.of X)) f (a, default)).1, x)
    exact Prod.ext
      (congrArg (fun y ↦ (vectF1_autMulEquiv _ f (a, y)).1) (Subsingleton.elim x default))
      (Subsingleton.elim _ x)
  exact h1.trans (congrArg Part.some h2)

private noncomputable def ContAutFrobAResBarUnique (X : Type u) [Unique X] :
    Subgroup (Aut (aResBar.{u}.obj (VectF1Bar.of X))) :=
  ContAutFrobZHat.{u}.comap (aResBarUniqueAutEquivPerm.{u} X).toMonoidHom

private theorem mem_ContAutFrobZHat_comap_unique (X : Type u) [Unique X]
    (f : Aut (aResBar.{u}.obj (VectF1Bar.of X))) :
    f ∈ ContAutFrobAResBarUnique.{u} X ↔
      Commute f (aResBarFrobAut.{u} (VectF1Bar.of X)) ∧
        Continuous (aResBarUniqueAutEquivPerm.{u} X f) ∧
        Continuous (aResBarUniqueAutEquivPerm.{u} X f).symm := by
  have hc : Commute f (aResBarFrobAut.{u} (VectF1Bar.of X)) ↔
      ∀ x, aResBarUniqueAutEquivPerm.{u} X f (x + 1) = aResBarUniqueAutEquivPerm.{u} X f x + 1 :=
    (commute_iff_map (aResBarUniqueAutEquivPerm.{u} X)
      (aResBarUniqueAutEquivPerm_frob.{u} X)).trans
      (mem_AutFrobPerm.symm.trans mem_AutFrobPerm_iff_forall)
  change aResBarUniqueAutEquivPerm.{u} X f ∈ ContAutFrobZHat.{u} ↔ _
  rw [mem_ContAutFrobZHat, hc]; tauto

private theorem aResBarFrobAut_mem_comap_unique (X : Type u) [Unique X] :
    aResBarFrobAut.{u} (VectF1Bar.of X) ∈ ContAutFrobAResBarUnique.{u} X :=
  (mem_ContAutFrobZHat_comap_unique.{u} X _).mpr ⟨Commute.refl _,
    by rw [aResBarUniqueAutEquivPerm_frob]; exact continuous_id.add continuous_const,
    by rw [aResBarUniqueAutEquivPerm_frob]; exact continuous_id.add continuous_const⟩

private noncomputable def contAutFrob_aResBar_unique_mulEquiv (X : Type u) [Unique X] :
    ContAutFrobAResBarUnique.{u} X ≃* TauCeti.zHat.{u} :=
  (subgroupEquivOfMulEquiv (aResBarUniqueAutEquivPerm.{u} X) fun _ ↦ Iff.rfl).trans
    autFrobContinuous_zHat_mulEquiv.{u}

private theorem unique_mulEquiv_frob (X : Type u) [Unique X] :
    contAutFrob_aResBar_unique_mulEquiv.{u} X
      ⟨_, aResBarFrobAut_mem_comap_unique.{u} X⟩ = TauCeti.zHat.gen := by
  change (aResBarUniqueAutEquivPerm.{u} X
    (aResBarFrobAut.{u} (VectF1Bar.of X)) 0).toMul = TauCeti.zHat.gen
  rw [aResBarUniqueAutEquivPerm_frob]; simp [TauCeti.zHat.toMul_one]

/-- Isomorphism `Aut (aResBar.obj (VectF1Bar.of (ULift (Fin 1)))) ≃* Perm (Additive zHat)`. -/
noncomputable def aResBarPointAutEquivPerm :
    Aut (aResBar.{u}.obj (VectF1Bar.of (ULift.{u} (Fin 1)))) ≃*
      Equiv.Perm (Additive TauCeti.zHat.{u}) :=
  aResBarUniqueAutEquivPerm.{u} (ULift.{u} (Fin 1))

/-- Forward morphism evaluation formula for `aResBarPointAutEquivPerm`. -/
theorem aResBarPointAutEquivPerm_hom_toFun
    (f : Aut (aResBar.{u}.obj (VectF1Bar.of (ULift.{u} (Fin 1)))))
    (a : Additive TauCeti.zHat.{u}) :
    f.asIso.hom.toFun (a, ULift.up 0) =
      Part.some (aResBarPointAutEquivPerm.{u} f a, ULift.up 0) :=
  aResBarUniqueAutEquivPerm_hom_toFun.{u} (ULift.{u} (Fin 1)) f a (ULift.up 0)

/-- `aResBarPointAutEquivPerm` sends `aResBarFrobAut` to translation by $1$. -/
@[simp] theorem aResBarPointAutEquivPerm_frob :
    aResBarPointAutEquivPerm.{u} (aResBarFrobAut.{u} (VectF1Bar.of (ULift.{u} (Fin 1)))) =
      Equiv.addRight (1 : Additive TauCeti.zHat.{u}) :=
  aResBarUniqueAutEquivPerm_frob.{u} (ULift.{u} (Fin 1))

/-- Subgroup of Frobenius-commuting homeomorphic automorphisms of
`aResBar.obj (VectF1Bar.of (ULift (Fin 1)))`. -/
noncomputable def ContAutFrobAResBarPoint :
    Subgroup (Aut (aResBar.{u}.obj (VectF1Bar.of (ULift.{u} (Fin 1))))) :=
  ContAutFrobAResBarUnique.{u} (ULift.{u} (Fin 1))

/-- Membership characterization for `ContAutFrobAResBarPoint`. -/
@[simp] theorem mem_ContAutFrobAResBarPoint
    {f : Aut (aResBar.{u}.obj (VectF1Bar.of (ULift.{u} (Fin 1))))} :
    f ∈ ContAutFrobAResBarPoint.{u} ↔
      Commute f (aResBarFrobAut.{u} (VectF1Bar.of (ULift.{u} (Fin 1)))) ∧
        Continuous (aResBarPointAutEquivPerm.{u} f) ∧
        Continuous (aResBarPointAutEquivPerm.{u} f).symm :=
  mem_ContAutFrobZHat_comap_unique.{u} (ULift.{u} (Fin 1)) f

/-- `aResBarFrobAut` lies in `ContAutFrobAResBarPoint`. -/
theorem aResBarFrobAut_mem_ContAutFrobAResBarPoint :
    aResBarFrobAut.{u} (VectF1Bar.of (ULift.{u} (Fin 1))) ∈ ContAutFrobAResBarPoint.{u} :=
  aResBarFrobAut_mem_comap_unique.{u} (ULift.{u} (Fin 1))

/-- Continuous Frobenius-commuting automorphisms of `aResBar.obj (of (ULift (Fin 1)))` ≃*
$\hat{\mathbb{Z}}$. -/
noncomputable def contAutFrob_aResBar_point_mulEquiv :
    ContAutFrobAResBarPoint.{u} ≃* TauCeti.zHat.{u} :=
  contAutFrob_aResBar_unique_mulEquiv.{u} (ULift.{u} (Fin 1))

/-- `contAutFrob_aResBar_point_mulEquiv` maps `aResBarFrobAut` to `TauCeti.zHat.gen`. -/
theorem contAutFrob_aResBar_point_mulEquiv_frob :
    contAutFrob_aResBar_point_mulEquiv.{u}
      ⟨_, aResBarFrobAut_mem_ContAutFrobAResBarPoint.{u}⟩ = TauCeti.zHat.gen :=
  unique_mulEquiv_frob.{u} (ULift.{u} (Fin 1))

/-- Isomorphism `Aut (aResBar.obj (VectF1Bar.stdSpace 1)) ≃* Perm (Additive zHat)`. -/
noncomputable def aResBarStdOneAutEquivPerm :
    Aut (aResBar.{0}.obj (VectF1Bar.stdSpace 1)) ≃* Equiv.Perm (Additive TauCeti.zHat.{0}) :=
  aResBarUniqueAutEquivPerm.{0} (Fin 1)

/-- Forward morphism evaluation formula for `aResBarStdOneAutEquivPerm`. -/
theorem aResBarStdOneAutEquivPerm_hom_toFun
    (f : Aut (aResBar.{0}.obj (VectF1Bar.stdSpace 1))) (a : Additive TauCeti.zHat.{0}) :
    f.asIso.hom.toFun (a, 0) = Part.some (aResBarStdOneAutEquivPerm f a, 0) :=
  aResBarUniqueAutEquivPerm_hom_toFun.{0} (Fin 1) f a 0

/-- `aResBarStdOneAutEquivPerm` sends `aResBarFrobAut` to translation by $1$. -/
@[simp] theorem aResBarStdOneAutEquivPerm_frob :
    aResBarStdOneAutEquivPerm (aResBarFrobAut.{0} (VectF1Bar.stdSpace 1)) =
      Equiv.addRight (1 : Additive TauCeti.zHat.{0}) :=
  aResBarUniqueAutEquivPerm_frob.{0} (Fin 1)

/-- Subgroup of Frobenius-commuting homeomorphic automorphisms of
`aResBar.obj (VectF1Bar.stdSpace 1)`. -/
noncomputable def ContAutFrobAResBarStdOne :
    Subgroup (Aut (aResBar.{0}.obj (VectF1Bar.stdSpace 1))) :=
  ContAutFrobAResBarUnique.{0} (Fin 1)

/-- Membership characterization for `ContAutFrobAResBarStdOne`. -/
@[simp] theorem mem_ContAutFrobAResBarStdOne
    {f : Aut (aResBar.{0}.obj (VectF1Bar.stdSpace 1))} :
    f ∈ ContAutFrobAResBarStdOne ↔
      Commute f (aResBarFrobAut.{0} (VectF1Bar.stdSpace 1)) ∧
        Continuous (aResBarStdOneAutEquivPerm f) ∧
        Continuous (aResBarStdOneAutEquivPerm f).symm :=
  mem_ContAutFrobZHat_comap_unique.{0} (Fin 1) f

/-- `aResBarFrobAut` lies in `ContAutFrobAResBarStdOne`. -/
theorem aResBarFrobAut_mem_ContAutFrobAResBarStdOne :
    aResBarFrobAut.{0} (VectF1Bar.stdSpace 1) ∈ ContAutFrobAResBarStdOne :=
  aResBarFrobAut_mem_comap_unique.{0} (Fin 1)

/-- Continuous Frobenius-commuting automorphisms of `aResBar.obj (stdSpace 1)` ≃*
$\hat{\mathbb{Z}}$. -/
noncomputable def contAutFrob_aResBar_stdOne_mulEquiv :
    ContAutFrobAResBarStdOne ≃* TauCeti.zHat.{0} :=
  contAutFrob_aResBar_unique_mulEquiv.{0} (Fin 1)

/-- `contAutFrob_aResBar_stdOne_mulEquiv` maps `aResBarFrobAut` to `TauCeti.zHat.gen`. -/
theorem contAutFrob_aResBar_stdOne_mulEquiv_frob :
    contAutFrob_aResBar_stdOne_mulEquiv
      ⟨_, aResBarFrobAut_mem_ContAutFrobAResBarStdOne⟩ = TauCeti.zHat.gen :=
  unique_mulEquiv_frob.{0} (Fin 1)

/-- Without continuity, `AutFrob (aResBarFrobAut (stdSpace 1))` is not isomorphic to
$\hat{\mathbb{Z}}$. -/
theorem not_nonempty_mulEquiv_autFrob_aResBar_stdOne :
    ¬ Nonempty (AutFrob (aResBarFrobAut.{0} (VectF1Bar.stdSpace 1)) ≃* TauCeti.zHat.{0}) := by
  rintro ⟨e⟩
  exact not_nonempty_mulEquiv_autFrobPerm_zHat
    ⟨(autFrobEquivOfMulEquiv aResBarStdOneAutEquivPerm
      aResBarStdOneAutEquivPerm_frob).symm.trans e⟩

/-- Unconditional non-degenerate witness for $\overline{\mathbb{F}}_1$-vector space factorization
and continuous Frobenius centralizers. -/
theorem f1BarGalois_nonvacuity :
    Nat.card (VectF1Bar.stdSpace 3).carrier = 3 ∧
      (∃ (n : ℕ+)
        (g : VectF1Pow.of n (VectF1Bar.stdSpace 3).carrier ⟶
          VectF1Pow.of n (VectF1Bar.stdSpace 3).carrier),
        (scalarExtPowToBar n).map g = 𝟙 (VectF1Bar.stdSpace 3)) ∧
      aResBarFrobAut.{0} (VectF1Bar.stdSpace 1) ≠ 1 ∧
      contAutFrob_aResBar_stdOne_mulEquiv
        ⟨aResBarFrobAut.{0} (VectF1Bar.stdSpace 1),
          aResBarFrobAut_mem_ContAutFrobAResBarStdOne⟩ = TauCeti.zHat.gen := by
  refine ⟨Nat.card_fin 3, exists_factor_vectF1Bar_of_finite (𝟙 (VectF1Bar.stdSpace 3)),
    fun h1 ↦ ?_, contAutFrob_aResBar_stdOne_mulEquiv_frob⟩
  have hperm : Equiv.addRight (1 : Additive TauCeti.zHat.{0}) = 1 :=
    aResBarStdOneAutEquivPerm_frob.symm.trans
      ((congrArg aResBarStdOneAutEquivPerm h1).trans (map_one aResBarStdOneAutEquivPerm))
  have h01 : (1 : Additive TauCeti.zHat.{0}) = 0 :=
    (zero_add (1 : Additive TauCeti.zHat.{0})).symm.trans
      (congrArg (fun σ : Equiv.Perm (Additive TauCeti.zHat.{0}) ↦ σ 0) hperm)
  have hz := congrArg (TauCeti.zHat.toZMod ⟨2, by decide⟩) h01
  rw [map_one, map_zero] at hz
  exact absurd hz (by decide)

end Papers.arxiv_2204_00658
