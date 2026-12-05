module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bijan Davvaz, Amartya Goswami, and
Karin-Therese Howell, "Primitive Hyperideals and Hyperstructure spaces of hyperrings",
arXiv:2212.14770 (v1), https://arxiv.org/abs/2212.14770. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Papers.arxiv_2212_14770.Primitivity

/-!
# Hyperstructure Spaces of Krasner Hyperrings

This module formalizes Sections 4.1–4.9 of Bijan Davvaz, Amartya Goswami, and Karin-Therese
Howell, *Primitive Hyperideals and Hyperstructure spaces of hyperrings* (`arXiv:2212.14770v1`),
strictly inside `namespace Papers.arxiv_2212_14770`, equipping the primitive spectrum
$\mathrm{Prim}(R)$ of a Krasner hyperring $R$ with its hull-kernel (Jacobson) topology and
establishing its separation, compactness, irreducibility, generic-point, sobriety, Noetherianity,
and $T_1$ properties under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hull, kernel, and Kuratowski closure (Section 4.1, Prop. 4.1)**: `PrimSpectrum.kernel`,
   `PrimSpectrum.hull`, `PrimSpectrum.gc_hull_kernel`, `PrimSpectrum.cl`,
   `PrimSpectrum.kuratowski_closure_axioms`, `PrimSpectrum.basicOpen`, `PrimSpectrum.locusOpen`.
2. **Jacobson topology, $T_0$ separation, and compactness (Prop. 4.2, Thm. 4.3)**:
   `PrimSpectrum.instTopologicalSpace`, `PrimSpectrum.closure_eq_cl`,
   `PrimSpectrum.specializes_iff_le`, `PrimSpectrum.instT0Space`, `PrimSpectrum.instCompactSpace`.
3. **Irreducibility, generic points, sobriety, and Noetherianity (Lem. 4.4, Props. 4.5–4.7,
   Cor. 4.8)**: `PrimSpectrum.isPrime_kernel_of_isIrreducible`, `isGenericPoint_unique`,
   `PrimSpectrum.exists_isGenericPoint_iff`, `quasiSober_primSpectrum_iff`,
   `quasiSober_primSpectrum_of_isPrime_imp_isPrimitive`,
   `quasiSober_primSpectrum_of_krasnerHyperfield`, `quasiSober_primSpectrum_of_finite`,
   `PrimSpectrum.isClosed_and_isIrreducible_iff_exists_closure_singleton`,
   `PrimSpectrum.existsUnique_isGenericPoint_of_isIrreducible_isClosed`, `PrimSpectrum.IsMinimal`,
   `PrimSpectrum.mem_irreducibleComponents_iff`, `PrimSpectrum.noetherianSpace_of_isNoetherian`,
   `PrimSpectrum.finite_irreducibleComponents_of_isNoetherian`,
   `PrimSpectrum.finite_minimal_primSpectrum`.
4. **$T_1$ separation and maximal hyperideals (Thm. 4.9)**:
   `PrimSpectrum.t1Space_iff_forall_le_eq`, `PrimSpectrum.t1Space_iff_isPrimitive_eq_isMaximal`,
   `PrimSpectrum.instT1SpaceOfComm`.

## Formalization Notes
1. **Sobriety in Lemma 4.4, Prop. 4.5, Prop. 4.6, and
   Cor. 4.8 (`lines 351–400`)**: Primality of $\mathcal{K}_C$ for irreducible $C$ holds
   unconditionally (`PrimSpectrum.isPrime_kernel_of_isIrreducible`), whereas $C = \mathrm{Cl}(p)$
   for a unique $p \in \mathrm{Prim}(R)$ holds iff $\mathcal{K}_C$ is primitive
   (`PrimSpectrum.exists_isGenericPoint_iff`, i.e. `QuasiSober (PrimSpectrum R)`). We prove the
   unconditional results together with the exact characterizations under
   `∀ P : Hyperideal R, P.IsPrime → IsPrimitive P` and `QuasiSober (PrimSpectrum R)`.
2. **Unitality in Theorem 4.9 (`lines 404–411`)**: Over general non-unital hyperrings, $T_1$
   separation is equivalent to pairwise incomparability (`PrimSpectrum.t1Space_iff_forall_le_eq`);
   coincidence with maximal hyperideals (`PrimSpectrum.t1Space_iff_isPrimitive_eq_isMaximal`)
   requires unitality.
-/

public section

namespace Papers.arxiv_2212_14770

universe u

/-! ### Section 1: Hull, Kernel, and Kuratowski Closure on `PrimSpectrum R` -/

namespace PrimSpectrum

section HullKernel
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Kernel hyperideal $\mathcal{K}_S = \bigcap_{\mathfrak{p} \in S} \mathfrak{p}$ of a subset `S`
of `PrimSpectrum R`. -/
def kernel (S : Set (PrimSpectrum R)) : Hyperideal R := ⨅ p ∈ S, p.asHyperideal

lemma kernel_def (S : Set (PrimSpectrum R)) : kernel S = ⨅ p ∈ S, p.asHyperideal := by rfl

@[simp, grind =] theorem mem_kernel {S : Set (PrimSpectrum R)} {x : R} :
    x ∈ kernel S ↔ ∀ p ∈ S, x ∈ p.asHyperideal := by simp [kernel_def]

@[simp] theorem kernel_empty : kernel (∅ : Set (PrimSpectrum R)) = ⊤ := by simp [kernel_def]

@[simp] theorem kernel_singleton (p : PrimSpectrum R) : kernel {p} = p.asHyperideal := by
  simp [kernel_def]

/-- The kernel of a binary union of subsets equals the intersection of their kernels. -/
theorem kernel_union (S T : Set (PrimSpectrum R)) : kernel (S ∪ T) = kernel S ⊓ kernel T :=
  SetLike.ext fun _ ↦ by
    rw [mem_kernel, Hyperideal.mem_inf, mem_kernel, mem_kernel]
    exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
      fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

/-- Inclusion of subsets reverses order on kernels. -/
theorem kernel_anti {S T : Set (PrimSpectrum R)} (h : S ⊆ T) : kernel T ≤ kernel S := biInf_mono h

/-- Hull `{p : PrimSpectrum R | I ≤ p.asHyperideal}` of a two-sided hyperideal `I` in
`PrimSpectrum R`. -/
def hull (I : Hyperideal R) : Set (PrimSpectrum R) := {p | I ≤ p.asHyperideal}

lemma hull_def (I : Hyperideal R) : hull I = {p | I ≤ p.asHyperideal} := by rfl

@[simp, grind =] theorem mem_hull {I : Hyperideal R} {p : PrimSpectrum R} :
    p ∈ hull I ↔ I ≤ p.asHyperideal := Iff.rfl

/-- Inclusion of hyperideals reverses inclusion on hulls. -/
theorem hull_anti {I J : Hyperideal R} (h : I ≤ J) : hull J ⊆ hull I := fun _ hp ↦ h.trans hp

@[simp] theorem hull_bot : hull (⊥ : Hyperideal R) = Set.univ := by ext p; simp

@[simp] theorem hull_top : hull (⊤ : Hyperideal R) = ∅ := by
  ext p
  simp only [mem_hull, top_le_iff, Set.mem_empty_iff_false, iff_false]
  exact p.ne_top

/-- The hull of an indexed supremum of hyperideals is the intersection of their hulls. -/
theorem hull_iSup {ι : Sort*} (I : ι → Hyperideal R) : hull (⨆ i, I i) = ⋂ i, hull (I i) := by
  ext p; simp

/-- The hull of a binary sum of hyperideals is the binary intersection of their hulls. -/
theorem hull_sup (I J : Hyperideal R) : hull (I ⊔ J) = hull I ∩ hull J := by ext p; simp

/-- The hull of a hyperideal product equals the union of the hulls, by primality of primitive
hyperideals. -/
theorem hull_mul (I J : Hyperideal R) : hull (I * J) = hull I ∪ hull J :=
  Set.ext fun p ↦ ⟨p.isPrime.or_of_mul_le,
    fun h ↦ h.elim (Hyperideal.mul_le_left.trans) (Hyperideal.mul_le_right.trans)⟩

/-- The hull of an intersection of two-sided hyperideals equals the union of their hulls. -/
theorem hull_inf (I J : Hyperideal R) : hull (I ⊓ J) = hull I ∪ hull J := by
  ext p; simp only [mem_hull, Set.mem_union]
  exact ⟨p.isPrime.or_of_inf_le, fun h ↦ h.elim (inf_le_left.trans) (inf_le_right.trans)⟩

/-- Antitone adjunction between `hull` and `kernel`: `S ⊆ hull I ↔ I ≤ kernel S`. -/
theorem subset_hull_iff_le_kernel {S : Set (PrimSpectrum R)} {I : Hyperideal R} :
    S ⊆ hull I ↔ I ≤ kernel S := by
  rw [kernel_def, le_iInf₂_iff]; rfl

/-- Order-reversing Galois connection between `Hyperideal R` and `Set (PrimSpectrum R)` given by
`hull` and `kernel`. -/
theorem gc_hull_kernel :
    GaloisConnection (fun I : Hyperideal R ↦ OrderDual.toDual (hull I))
      (fun S ↦ kernel (OrderDual.ofDual S)) :=
  fun _ _ ↦ subset_hull_iff_le_kernel

/-- Hull-kernel Kuratowski closure operator $\mathrm{Cl}(S) = \mathrm{hull}(\mathcal{K}_S)$ on
subsets of `PrimSpectrum R`. -/
def cl (S : Set (PrimSpectrum R)) : Set (PrimSpectrum R) := hull (kernel S)

lemma cl_def (S : Set (PrimSpectrum R)) : cl S = hull (kernel S) := by rfl

@[simp, grind =] theorem mem_cl {S : Set (PrimSpectrum R)} {p : PrimSpectrum R} :
    p ∈ cl S ↔ kernel S ≤ p.asHyperideal := Iff.rfl

/-- Monotonicity of the closure operator `cl`. -/
theorem cl_mono {S T : Set (PrimSpectrum R)} (h : S ⊆ T) : cl S ⊆ cl T := hull_anti (kernel_anti h)

/-- Closure of a singleton `{p}` equals `hull p.asHyperideal`. -/
theorem cl_singleton (p : PrimSpectrum R) : cl {p} = hull p.asHyperideal := by
  rw [cl_def, kernel_singleton]

/-- Kuratowski empty-set law: `cl ∅ = ∅`. -/
@[simp] theorem cl_empty : cl (∅ : Set (PrimSpectrum R)) = ∅ := by
  rw [cl_def, kernel_empty, hull_top]

/-- Kuratowski extensivity law: `S ⊆ cl S`. -/
theorem subset_cl (S : Set (PrimSpectrum R)) : S ⊆ cl S := subset_hull_iff_le_kernel.mpr le_rfl

@[simp] theorem cl_hull (I : Hyperideal R) : cl (hull I) = hull I := gc_hull_kernel.l_u_l_eq_l I

@[simp] theorem kernel_cl (S : Set (PrimSpectrum R)) : kernel (cl S) = kernel S :=
  gc_hull_kernel.u_l_u_eq_u S

/-- Kuratowski idempotence law: `cl (cl S) = cl S`. -/
@[simp] theorem cl_cl (S : Set (PrimSpectrum R)) : cl (cl S) = cl S := cl_hull (kernel S)

/-- Kuratowski binary-union law: `cl (S ∪ T) = cl S ∪ cl T`. -/
theorem cl_union (S T : Set (PrimSpectrum R)) : cl (S ∪ T) = cl S ∪ cl T := by
  rw [cl_def, kernel_union, hull_inf, ← cl_def, ← cl_def]

/-- Kuratowski's four closure axioms (Proposition 4.1(i)–(iv)) for the hull-kernel closure
operator `cl` on `PrimSpectrum R`. -/
theorem kuratowski_closure_axioms :
    cl (∅ : Set (PrimSpectrum R)) = ∅ ∧
      (∀ S : Set (PrimSpectrum R), S ⊆ cl S) ∧
      (∀ S : Set (PrimSpectrum R), cl (cl S) = cl S) ∧
      (∀ S T : Set (PrimSpectrum R), cl (S ∪ T) = cl S ∪ cl T) :=
  ⟨cl_empty, subset_cl, cl_cl, cl_union⟩

/-- Typical open subset $\mathcal{O}(S) = \{\mathfrak{p} \in \mathrm{Prim}(R) \mid
\mathcal{K}_S \not\subseteq \mathfrak{p}\}$ associated to `S : Set (PrimSpectrum R)`. -/
def basicOpen (S : Set (PrimSpectrum R)) : Set (PrimSpectrum R) := {p | ¬ kernel S ≤ p.asHyperideal}

lemma basicOpen_def (S : Set (PrimSpectrum R)) :
    basicOpen S = {p | ¬ kernel S ≤ p.asHyperideal} := by rfl

@[simp, grind =] theorem mem_basicOpen {S : Set (PrimSpectrum R)} {p : PrimSpectrum R} :
    p ∈ basicOpen S ↔ ¬ kernel S ≤ p.asHyperideal := Iff.rfl

/-- `basicOpen S` is the set-theoretic complement of `cl S`. -/
theorem basicOpen_eq_compl_cl (S : Set (PrimSpectrum R)) : basicOpen S = (cl S)ᶜ :=
  Set.ext fun _ ↦ mem_basicOpen

/-- Open complement `(hull I)ᶜ = {p : PrimSpectrum R | ¬ I ≤ p.asHyperideal}` associated to a
two-sided hyperideal `I` of `R`. -/
def locusOpen (I : Hyperideal R) : Set (PrimSpectrum R) := (hull I)ᶜ

lemma locusOpen_def (I : Hyperideal R) : locusOpen I = (hull I)ᶜ := by rfl

@[simp, grind =] theorem mem_locusOpen {I : Hyperideal R} {p : PrimSpectrum R} :
    p ∈ locusOpen I ↔ ¬ I ≤ p.asHyperideal := Iff.rfl

end HullKernel

/-! ### Section 2: Jacobson Topology, $T_0$ Separation, and Compactness -/

section JacobsonTopology
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Jacobson (hull-kernel) topology on the hyperstructure space `PrimSpectrum R`, whose closed
subsets are precisely the subsets `C` invariant under `cl` (`cl C = C`). -/
instance instTopologicalSpace : TopologicalSpace (PrimSpectrum R) where
  IsOpen U := cl Uᶜ = Uᶜ
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by rw [Set.compl_inter, cl_union, hU, hV]
  isOpen_sUnion 𝒰 h𝒰 := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (subset_cl _)
    rw [Set.compl_sUnion, Set.mem_sInter]
    rintro _ ⟨U, hU, rfl⟩
    exact h𝒰 U hU ▸ cl_mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU)) hp

/-- A subset `C` of `PrimSpectrum R` is closed if and only if `cl C = C`. -/
theorem isClosed_iff_cl_eq {C : Set (PrimSpectrum R)} : IsClosed C ↔ cl C = C := by
  rw [← isOpen_compl_iff]; change cl Cᶜᶜ = Cᶜᶜ ↔ cl C = C; rw [compl_compl]

/-- Every hull `hull I` of a two-sided hyperideal is closed in `PrimSpectrum R`. -/
theorem isClosed_hull (I : Hyperideal R) : IsClosed (hull I) := isClosed_iff_cl_eq.mpr (cl_hull I)

/-- A subset `C` of `PrimSpectrum R` is closed if and only if `C = hull I` for some two-sided
hyperideal `I` of `R`. -/
theorem isClosed_iff_exists_hull {C : Set (PrimSpectrum R)} :
    IsClosed C ↔ ∃ I : Hyperideal R, hull I = C :=
  ⟨fun hC ↦ ⟨kernel C, isClosed_iff_cl_eq.mp hC⟩, fun ⟨I, hI⟩ ↦ hI ▸ isClosed_hull I⟩

/-- Every `basicOpen S` is open in the Jacobson topology on `PrimSpectrum R`. -/
theorem isOpen_basicOpen (S : Set (PrimSpectrum R)) : IsOpen (basicOpen S) := by
  rw [basicOpen_eq_compl_cl, isOpen_compl_iff, isClosed_iff_cl_eq, cl_cl]

/-- Every `locusOpen I` is open in the Jacobson topology on `PrimSpectrum R`. -/
theorem isOpen_locusOpen (I : Hyperideal R) : IsOpen (locusOpen I) := (isClosed_hull I).isOpen_compl

/-- Topological `closure` in `PrimSpectrum R` agrees with the hull-kernel operator `cl`. -/
theorem closure_eq_cl (S : Set (PrimSpectrum R)) : closure S = cl S := by
  refine Set.Subset.antisymm (closure_minimal (subset_cl S) (isClosed_hull (kernel S))) ?_
  have hcl : cl (closure S) = closure S := isClosed_iff_cl_eq.mp isClosed_closure
  exact hcl ▸ cl_mono subset_closure

@[simp] theorem kernel_closure (S : Set (PrimSpectrum R)) : kernel (closure S) = kernel S := by
  rw [closure_eq_cl, kernel_cl]

/-- Topological closure of a singleton `{p}` equals `hull p.asHyperideal`. -/
theorem closure_singleton (p : PrimSpectrum R) :
    closure ({p} : Set (PrimSpectrum R)) = hull p.asHyperideal := by
  rw [closure_eq_cl, cl_singleton]

@[simp, grind =] theorem mem_closure_singleton_iff {p q : PrimSpectrum R} :
    q ∈ closure ({p} : Set (PrimSpectrum R)) ↔ p ≤ q := by
  rw [closure_singleton, mem_hull, asHyperideal_le_asHyperideal]

/-- Specialization in `PrimSpectrum R` coincides with inclusion of primitive hyperideals:
`p ⤳ q ↔ p ≤ q`. -/
theorem specializes_iff_le {p q : PrimSpectrum R} : p ⤳ q ↔ p ≤ q :=
  specializes_iff_mem_closure.trans mem_closure_singleton_iff

/-- Distinct primitive hyperideals have distinct point closures in `PrimSpectrum R`. -/
theorem closure_singleton_inj {p q : PrimSpectrum R} :
    closure ({p} : Set (PrimSpectrum R)) = closure ({q} : Set (PrimSpectrum R)) ↔ p = q :=
  ⟨fun h ↦ le_antisymm (mem_closure_singleton_iff.mp (h ▸ subset_closure (Set.mem_singleton q)))
    (mem_closure_singleton_iff.mp (h.symm ▸ subset_closure (Set.mem_singleton p))), fun h ↦ h ▸ rfl⟩

/-- Every hyperstructure space `PrimSpectrum R` is a $T_0$ topological space. -/
instance instT0Space : T0Space (PrimSpectrum R) where
  t0 _ _ h := let ⟨hpq, hqp⟩ := inseparable_iff_specializes_and.mp h
    le_antisymm (specializes_iff_le.mp hpq) (specializes_iff_le.mp hqp)

end JacobsonTopology

section Compactness

/-- Over any unital Krasner hyperring `R`, the hyperstructure space `PrimSpectrum R` is compact. -/
instance instCompactSpace {R : Type u} [KrasnerHyperring R] : CompactSpace (PrimSpectrum R) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subfamily_closed]
  intro ι C hC hInter
  have hEmpty : hull (⨆ i, kernel (C i)) = ∅ := by
    have hEq : (⋂ i, hull (kernel (C i))) = ⋂ i, C i :=
      Set.iInter_congr fun i ↦ isClosed_iff_cl_eq.mp (hC i)
    rw [hull_iSup, hEq, ← Set.univ_inter (⋂ i, C i)]
    exact Set.disjoint_iff_inter_eq_empty.mp hInter
  have hSupTop : (⨆ i, kernel (C i) : Hyperideal R) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := exists_le_isMaximal_hyperideal hne
    exact Set.eq_empty_iff_forall_notMem.mp hEmpty ⟨M, isPrimitive_of_isMaximal hM⟩ hle
  rcases Hyperideal.mem_iSup_iff.mp (hSupTop ▸ trivial : (1 : R) ∈ ⨆ i, kernel (C i)) with
    ⟨l, hl, h1l⟩
  classical
  choose idx hidx using fun y : {z : R // z ∈ l} ↦ hl y.1 y.2
  let s : Finset ι := l.attach.toFinset.image idx
  have hFinTop : (⨆ i ∈ s, kernel (C i) : Hyperideal R) = ⊤ :=
    Hyperideal.eq_top_iff_one_mem.mpr <| (⨆ i ∈ s, kernel (C i)).haddList_subset
      (fun y hy ↦ le_biSup (fun i ↦ kernel (C i))
        (Finset.mem_image_of_mem idx (List.mem_toFinset.mpr (List.mem_attach l ⟨y, hy⟩)))
        (hidx ⟨y, hy⟩)) h1l
  refine ⟨s, Set.disjoint_iff_inter_eq_empty.mpr
    (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ p.ne_top ?_)⟩
  rw [← top_le_iff, ← hFinTop, iSup₂_le_iff]
  intro i hi
  have hpC : p ∈ C i := Set.mem_iInter₂.mp hp.2 i hi
  rwa [← isClosed_iff_cl_eq.mp (hC i)] at hpC

end Compactness

end PrimSpectrum

/-! ### Section 3: Irreducibility, Generic Points, Sobriety, and Noetherianity -/

/-- Uniqueness of generic points in `PrimSpectrum R`: any closed subset has at most one generic
point. -/
theorem isGenericPoint_unique {R : Type u} [NonUnitalKrasnerHyperring R]
    {p q : PrimSpectrum R} {C : Set (PrimSpectrum R)}
    (hp : IsGenericPoint p C) (hq : IsGenericPoint q C) : p = q :=
  hp.eq hq

section CommPrimeFinite
variable {R : Type u} [CommKrasnerHyperring R]

/-- If `P` is a prime hyperideal of a commutative unital Krasner hyperring and `r ^ n ∈ P`, then
`r ∈ P`. -/
theorem isPrime_mem_of_pow_mem {P : Hyperideal R} (hP : P.IsPrime) {r : R} :
    ∀ {n : ℕ}, r ^ n ∈ P → r ∈ P
  | 0, h0 => False.elim (hP.ne_top (Hyperideal.eq_top_iff_one_mem.mpr (pow_zero r ▸ h0)))
  | _ + 1, hsucc =>
      ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 _ _ (pow_succ r _ ▸ hsucc)).elim
        (isPrime_mem_of_pow_mem hP) id

/-- Over a finite commutative unital Krasner hyperring, every prime hyperideal is maximal. -/
theorem isPrime_isMaximal_of_finite [Finite R] {P : Hyperideal R} (hP : P.IsPrime) :
    P.IsMaximal := by
  rw [Hyperideal.isMaximal_iff]; refine ⟨hP.ne_top, fun J hPJ ↦ ?_⟩
  obtain ⟨a, haJ, haP⟩ := IsConcreteLE.exists_of_lt hPJ
  let π := Hyperideal.mkQ P
  have hsurj : Function.Surjective π := Hyperideal.mkQ_surjective P
  have _ : Finite (R ⧸ P) := Finite.of_surjective π hsurj
  let u : R ⧸ P := π a
  have hnozero : ∀ z : R ⧸ P, u * z = 0 → z = 0 := fun z hz ↦ by
    obtain ⟨b, rfl⟩ := hsurj z
    have hab : a * b ∈ P :=
      Hyperideal.mkQ_eq_zero_iff.mp (by simpa only [KrasnerHom.map_mul] using hz)
    exact Hyperideal.mkQ_eq_zero_iff.mpr
      (((Hyperideal.isPrime_iff_mem_mul.mp hP).2 a b hab).resolve_left haP)
  have hinj : Function.Injective (u * ·) := fun z₁ z₂ (h12 : u * z₁ = u * z₂) ↦ by
    have h0 : (0 : R ⧸ P) ∈ HyperAdd.hadd (u * z₁) (-(u * z₂)) :=
      h12 ▸ Polygroup.zero_mem_hadd_neg (u * z₂)
    rw [← NonUnitalKrasnerHyperring.mul_neg, ← NonUnitalKrasnerHyperring.mul_hadd] at h0
    rcases h0 with ⟨w, hw, huw⟩
    rw [hnozero w huw, Polygroup.zero_mem_hadd_iff] at hw
    exact neg_inj.mp hw.symm
  obtain ⟨v, huv⟩ := Finite.surjective_of_injective hinj (1 : R ⧸ P)
  obtain ⟨c, rfl⟩ := hsurj v
  have hmk : π 1 = π (a * c) := by
    change (1 : R ⧸ P) = π (a * c); rw [π.map_mul]; exact huv.symm
  rcases mem_haddRight_iff.mp (Hyperideal.mkQ_eq_iff.mp hmk) with ⟨p, hpP, h1sum⟩
  exact Hyperideal.eq_top_iff_one_mem.mpr
    (J.hadd_subset (hPJ.le hpP) (J.mul_right_mem c haJ) h1sum)

end CommPrimeFinite

namespace PrimSpectrum

section IrreducibilityAndComponents
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Every singleton closure `closure {p}` in `PrimSpectrum R` is irreducible. -/
theorem isIrreducible_closure_singleton (p : PrimSpectrum R) :
    IsIrreducible (closure ({p} : Set (PrimSpectrum R))) :=
  isIrreducible_singleton.closure

/-- For every `p : PrimSpectrum R`, `hull p.asHyperideal` is an irreducible closed subset. -/
theorem isIrreducible_hull_of_mem (p : PrimSpectrum R) : IsIrreducible (hull p.asHyperideal) :=
  closure_singleton p ▸ isIrreducible_closure_singleton p

/-- Every point `p : PrimSpectrum R` is a generic point of `closure {p}`. -/
theorem isGenericPoint_closure_singleton (p : PrimSpectrum R) :
    IsGenericPoint p (closure ({p} : Set (PrimSpectrum R))) :=
  isGenericPoint_closure

/-- For any irreducible subset `C` of `PrimSpectrum R`, its kernel `kernel C` is a prime two-sided
hyperideal of `R`. -/
theorem isPrime_kernel_of_isIrreducible {C : Set (PrimSpectrum R)} (hC : IsIrreducible C) :
    (kernel C).IsPrime :=
  Hyperideal.isPrime_iff.mpr ⟨fun htop ↦
    let ⟨p, hp⟩ := hC.nonempty; p.ne_top (top_unique (htop ▸ subset_cl C hp)),
    fun I J hIJ ↦ (isPreirreducible_iff_isClosed_union_isClosed.mp hC.isPreirreducible
      (hull I) (hull J) (isClosed_hull I) (isClosed_hull J)
      ((subset_cl C).trans ((hull_anti hIJ).trans (hull_mul I J).subset))).imp
      subset_hull_iff_le_kernel.mp subset_hull_iff_le_kernel.mp⟩

/-- Exact criterion for existence of a generic point in `PrimSpectrum R`: a subset `C` admits a
generic point `p : PrimSpectrum R` if and only if `C` is closed and `kernel C` is primitive. -/
theorem exists_isGenericPoint_iff {C : Set (PrimSpectrum R)} :
    (∃ p : PrimSpectrum R, IsGenericPoint p C) ↔ IsClosed C ∧ IsPrimitive (kernel C) :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨hp.isClosed, by rw [← hp.def, kernel_closure, kernel_singleton]; exact p.2⟩,
    fun ⟨hC, hprim⟩ ↦ ⟨⟨kernel C, hprim⟩, by
      rw [IsGenericPoint, closure_singleton, ← cl_def, isClosed_iff_cl_eq.mp hC]⟩⟩

/-- When every prime two-sided hyperideal of `R` is primitive (Lemma 4.4), a subset `C` of
`PrimSpectrum R` is closed and irreducible if and only if `C = closure {p}` for some
`p : PrimSpectrum R`. -/
theorem isClosed_and_isIrreducible_iff_exists_closure_singleton
    (h : ∀ P : Hyperideal R, P.IsPrime → IsPrimitive P) {C : Set (PrimSpectrum R)} :
    IsClosed C ∧ IsIrreducible C ↔
      ∃ p : PrimSpectrum R, C = closure ({p} : Set (PrimSpectrum R)) :=
  ⟨fun ⟨hC, hI⟩ ↦
    let ⟨p, hp⟩ := exists_isGenericPoint_iff.mpr ⟨hC, h _ (isPrime_kernel_of_isIrreducible hI)⟩
    ⟨p, hp.def.symm⟩,
   fun ⟨p, hp⟩ ↦ hp ▸ ⟨isClosed_closure, isIrreducible_closure_singleton p⟩⟩

/-- When every prime two-sided hyperideal of `R` is primitive (Proposition 4.5), every
irreducible closed subset of `PrimSpectrum R` possesses a unique generic point. -/
theorem existsUnique_isGenericPoint_of_isIrreducible_isClosed
    (h : ∀ P : Hyperideal R, P.IsPrime → IsPrimitive P) {C : Set (PrimSpectrum R)}
    (hI : IsIrreducible C) (hC : IsClosed C) :
    ∃! p : PrimSpectrum R, IsGenericPoint p C :=
  let ⟨p, hp⟩ := exists_isGenericPoint_iff.mpr ⟨hC, h _ (isPrime_kernel_of_isIrreducible hI)⟩
  ⟨p, hp, fun _ hq ↦ isGenericPoint_unique hq hp⟩

/-- Minimality of a primitive hyperideal among all primitive hyperideals of `R`. -/
def IsMinimal (p : PrimSpectrum R) : Prop := Minimal (fun _ : PrimSpectrum R ↦ True) p

lemma isMinimal_def (p : PrimSpectrum R) :
    p.IsMinimal = Minimal (fun _ : PrimSpectrum R ↦ True) p := by rfl

@[simp, grind =] theorem isMinimal_iff {p : PrimSpectrum R} :
    p.IsMinimal ↔ ∀ q : PrimSpectrum R, q ≤ p → q = p :=
  ⟨fun h _ hqp ↦ le_antisymm hqp (h.2 trivial hqp),
    fun h ↦ ⟨trivial, fun _ _ hqp ↦ (h _ hqp).ge⟩⟩

/-- Every generic point of an irreducible component of `PrimSpectrum R` is a minimal primitive
hyperideal. -/
theorem isMinimal_of_mem_irreducibleComponents_of_isGenericPoint {C : Set (PrimSpectrum R)}
    {p : PrimSpectrum R} (hC : C ∈ irreducibleComponents (PrimSpectrum R))
    (hp : IsGenericPoint p C) : p.IsMinimal :=
  isMinimal_iff.mpr fun q hqp ↦ by
    have hsub : C ⊆ closure ({q} : Set (PrimSpectrum R)) := hp.def ▸
      isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (mem_closure_singleton_iff.mpr hqp))
    exact isGenericPoint_unique
      (Set.Subset.antisymm (hC.2 (isIrreducible_closure_singleton q) hsub) hsub) hp

/-- Over a quasi-sober hyperstructure space `PrimSpectrum R` (Proposition 4.6), the irreducible
components of `PrimSpectrum R` are precisely the closures `closure {p}` of minimal primitive
hyperideals `p`. -/
theorem mem_irreducibleComponents_iff [QuasiSober (PrimSpectrum R)] {C : Set (PrimSpectrum R)} :
    C ∈ irreducibleComponents (PrimSpectrum R) ↔
      ∃ p : PrimSpectrum R, p.IsMinimal ∧ C = closure ({p} : Set (PrimSpectrum R)) := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · have hClosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    obtain ⟨p, hp⟩ := QuasiSober.sober hC.1 hClosed
    exact ⟨p, isMinimal_of_mem_irreducibleComponents_of_isGenericPoint hC hp, hp.def.symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨isIrreducible_closure_singleton p, fun D hD hsub ↦ ?_⟩
    obtain ⟨q, hq⟩ := QuasiSober.sober hD.closure isClosed_closure
    have hpq : p ∈ closure ({q} : Set (PrimSpectrum R)) :=
      hq.def.symm ▸ subset_closure (hsub (subset_closure (Set.mem_singleton p)))
    have hqp : q = p := isMinimal_iff.mp hp q (mem_closure_singleton_iff.mp hpq)
    exact subset_closure.trans (hq.def.symm.trans (congrArg _ (congrArg _ hqp))).subset

/-- Order embedding `Closeds (PrimSpectrum R) ↪o (Hyperideal R)ᵒᵈ` sending each closed subset `C`
to `OrderDual.toDual (kernel C)`. -/
def closedsOrderEmbeddingKernel :
    TopologicalSpace.Closeds (PrimSpectrum R) ↪o (Hyperideal R)ᵒᵈ :=
  OrderEmbedding.ofMapLEIff
    (fun C : TopologicalSpace.Closeds (PrimSpectrum R) ↦
      OrderDual.toDual (kernel (C : Set (PrimSpectrum R))))
    fun C₁ C₂ ↦ ⟨fun h ↦ by
      change (C₁ : Set (PrimSpectrum R)) ⊆ C₂
      rw [← isClosed_iff_cl_eq.mp C₁.isClosed, ← isClosed_iff_cl_eq.mp C₂.isClosed]
      exact hull_anti h, fun h ↦ kernel_anti h⟩

/-- If `R` is a Noetherian Krasner hyperring (`Hyperideal.IsNoetherian R`), then
`PrimSpectrum R` is a Noetherian topological space. -/
theorem noetherianSpace_of_isNoetherian (hN : Hyperideal.IsNoetherian R) :
    TopologicalSpace.NoetherianSpace (PrimSpectrum R) := by
  have hwf : WellFoundedGT (Hyperideal R) := (Hyperideal.isNoetherian_iff R).mp hN
  have hwfLT : WellFoundedLT (TopologicalSpace.Closeds (PrimSpectrum R)) :=
    (closedsOrderEmbeddingKernel (R := R)).wellFounded ⟨hwf.1⟩
  exact ((TopologicalSpace.noetherianSpace_tfae (PrimSpectrum R)).out 1 2).mpr hwfLT

/-- Unconditionally, the primitive spectrum of any Noetherian Krasner hyperring has only finitely
many irreducible components. -/
theorem finite_irreducibleComponents_of_isNoetherian (hN : Hyperideal.IsNoetherian R) :
    (irreducibleComponents (PrimSpectrum R)).Finite :=
  @TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (PrimSpectrum R) _
    (noetherianSpace_of_isNoetherian hN)

/-- Over a Noetherian Krasner hyperring with `QuasiSober (PrimSpectrum R)` (Corollary 4.8), the
set of minimal primitive hyperideals is finite. -/
theorem finite_minimal_primSpectrum [QuasiSober (PrimSpectrum R)]
    (hN : Hyperideal.IsNoetherian R) :
    {p : PrimSpectrum R | p.IsMinimal}.Finite := by
  let f : PrimSpectrum R → Set (PrimSpectrum R) := fun p ↦ closure ({p} : Set (PrimSpectrum R))
  have hinj : Function.Injective f := fun _ _ h ↦ closure_singleton_inj.mp h
  exact ((finite_irreducibleComponents_of_isNoetherian hN).preimage hinj.injOn).subset
    fun p hp ↦ mem_irreducibleComponents_iff.mpr ⟨p, hp, rfl⟩

end IrreducibilityAndComponents

end PrimSpectrum

section SobrietyCriteria

/-- `QuasiSober (PrimSpectrum R)` holds if and only if every irreducible closed subset `C` of
`PrimSpectrum R` has a primitive kernel `PrimSpectrum.kernel C`. -/
theorem quasiSober_primSpectrum_iff {R : Type u} [NonUnitalKrasnerHyperring R] :
    QuasiSober (PrimSpectrum R) ↔
      ∀ ⦃C : Set (PrimSpectrum R)⦄,
        IsClosed C → IsIrreducible C → IsPrimitive (PrimSpectrum.kernel C) :=
  ⟨fun hq _ hC hI ↦
    (PrimSpectrum.exists_isGenericPoint_iff.mp (@QuasiSober.sober _ _ hq _ hI hC)).2,
   fun hsob ↦ ⟨fun hI hC ↦ PrimSpectrum.exists_isGenericPoint_iff.mpr ⟨hC, hsob hC hI⟩⟩⟩

/-- Whenever every prime two-sided hyperideal of `R` is primitive, `PrimSpectrum R` is
quasi-sober (and hence sober, since `PrimSpectrum R` is always $T_0$). -/
theorem quasiSober_primSpectrum_of_isPrime_imp_isPrimitive {R : Type u}
    [NonUnitalKrasnerHyperring R] (h : ∀ P : Hyperideal R, P.IsPrime → IsPrimitive P) :
    QuasiSober (PrimSpectrum R) :=
  quasiSober_primSpectrum_iff.mpr fun _ _ hI ↦
    h _ (PrimSpectrum.isPrime_kernel_of_isIrreducible hI)

/-- Every Krasner hyperfield `K` has a quasi-sober primitive spectrum `PrimSpectrum K`. -/
theorem quasiSober_primSpectrum_of_krasnerHyperfield {K : Type u} [KrasnerHyperfield K] :
    QuasiSober (PrimSpectrum K) := by
  refine quasiSober_primSpectrum_of_isPrime_imp_isPrimitive fun P hP ↦ ?_
  have hbot : P = ⊥ := le_bot_iff.mp fun x hx ↦ by
    by_contra hx0
    exact hP.ne_top (Hyperideal.eq_top_iff_one_mem.mpr
      (mul_inv_cancel₀ hx0 ▸ P.mul_right_mem x⁻¹ hx))
  exact hbot ▸ isPrimitiveHyperring_iff.mp isPrimitiveHyperring_of_krasnerHyperfield

/-- Every finite commutative unital Krasner hyperring `R` has a quasi-sober primitive spectrum
`PrimSpectrum R`. -/
theorem quasiSober_primSpectrum_of_finite {R : Type u} [CommKrasnerHyperring R] [Finite R] :
    QuasiSober (PrimSpectrum R) :=
  quasiSober_primSpectrum_of_isPrime_imp_isPrimitive fun _ hP ↦
    isPrimitive_of_isMaximal (isPrime_isMaximal_of_finite hP)

end SobrietyCriteria

/-! ### Section 4: $T_1$ Separation and Maximal Hyperideals -/

namespace PrimSpectrum

section T1NonUnital
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- A singleton `{p}` is closed in `PrimSpectrum R` if and only if `p` is maximal in the inclusion
order on `PrimSpectrum R`. -/
theorem isClosed_singleton_iff_forall_le_eq (p : PrimSpectrum R) :
    IsClosed ({p} : Set (PrimSpectrum R)) ↔ ∀ q : PrimSpectrum R, p ≤ q → p = q := by
  rw [← closure_subset_iff_isClosed]
  exact ⟨fun h q hpq ↦ (Set.mem_singleton_iff.mp (h (mem_closure_singleton_iff.mpr hpq))).symm,
    fun h q hq ↦ Set.mem_singleton_iff.mpr (h q (mem_closure_singleton_iff.mp hq)).symm⟩

/-- Over a general non-unital Krasner hyperring `R`, `PrimSpectrum R` is a $T_1$ space if and only
if distinct primitive hyperideals are pairwise incomparable (`∀ p q, p ≤ q → p = q`). -/
theorem t1Space_iff_forall_le_eq :
    T1Space (PrimSpectrum R) ↔ ∀ p q : PrimSpectrum R, p ≤ q → p = q :=
  ⟨fun h p ↦ (isClosed_singleton_iff_forall_le_eq p).mp (h.t1 p),
    fun h ↦ ⟨fun p ↦ (isClosed_singleton_iff_forall_le_eq p).mpr (h p)⟩⟩

end T1NonUnital

section T1Unital
variable {R : Type u} [KrasnerHyperring R]

/-- Over a unital Krasner hyperring `R`, `{p}` is closed in `PrimSpectrum R` if and only if
`p.asHyperideal` is a maximal two-sided hyperideal of `R`. -/
theorem isClosed_singleton_iff_isMaximal (p : PrimSpectrum R) :
    IsClosed ({p} : Set (PrimSpectrum R)) ↔ p.asHyperideal.IsMaximal := by
  rw [isClosed_singleton_iff_forall_le_eq]
  refine ⟨fun h ↦ ?_, fun hp q hpq ↦ PrimSpectrum.ext ?_⟩
  · obtain ⟨M, hM, hpM⟩ := exists_le_isMaximal_hyperideal p.ne_top
    exact congrArg asHyperideal (h ⟨M, isPrimitive_of_isMaximal hM⟩ hpM) ▸ hM
  · have hle : p.asHyperideal ≤ q.asHyperideal := hpq
    exact (eq_or_lt_of_le hle).resolve_right fun hlt ↦
      q.ne_top ((Hyperideal.isMaximal_iff.mp hp).2 q.asHyperideal hlt)

/-- Over a unital Krasner hyperring `R`, `PrimSpectrum R` is a $T_1$ space if and only if the set
of primitive two-sided hyperideals coincides with the set of maximal two-sided hyperideals. -/
theorem t1Space_iff_isPrimitive_eq_isMaximal :
    T1Space (PrimSpectrum R) ↔
      {P : Hyperideal R | IsPrimitive P} = {P : Hyperideal R | P.IsMaximal} :=
  ⟨fun hT1 ↦ Set.ext fun P ↦
    ⟨fun hP ↦ (isClosed_singleton_iff_isMaximal ⟨P, hP⟩).mp (hT1.t1 ⟨P, hP⟩),
      isPrimitive_of_isMaximal⟩,
    fun heq ↦ ⟨fun p ↦ (isClosed_singleton_iff_isMaximal p).mpr
      (by have hp : p.asHyperideal ∈ {P : Hyperideal R | IsPrimitive P} := p.2; rwa [heq] at hp)⟩⟩

end T1Unital

/-- Over any commutative unital Krasner hyperring `R`, `PrimSpectrum R` is a $T_1$ space. -/
instance instT1SpaceOfComm {R : Type u} [CommKrasnerHyperring R] : T1Space (PrimSpectrum R) :=
  t1Space_iff_isPrimitive_eq_isMaximal.mpr (Set.ext fun _ ↦ isPrimitive_iff_isMaximal)

end PrimSpectrum

end Papers.arxiv_2212_14770

end
