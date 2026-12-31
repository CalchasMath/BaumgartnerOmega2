import Baumgartner.OwnReading

/-!
# The height of the model can be found below a supercompact cardinal

`ba_of_measure` and `ba_of_supercompact` build the model at the height of the type universe, seen one
universe higher. So, literally, they use an inaccessible cardinal above κ, which does not follow from
the supercompactness of κ. Here we prove that this is not needed if κ is supercompact:

* `reflect`: if κ is supercompact, then some δ < κ is 2^δ-supercompact;
* `inaccessibles`: κ is inaccessible, and the inaccessible cardinals are unbounded in κ;
* `model_inside`: hence `ba_below` applies to δ and to an inaccessible θ with δ < θ < κ. All sets
  used in the construction have rank less than κ, and there is no change of the universe.

The proof of `reflect` is the usual one, written without an ultrapower. Let M be a normal fine measure
on P = P_κ(𝒫(κ)), and let N be a normal fine measure on P_κ(𝒫(P)). For N-almost every z let
δ = d(z) be the ordinal z ∩ κ, let V(z) = z ∩ 𝒫(κ), and let T(z) = z. The traces of the sets in
T(z) ∩ M on P_δ(V(z)) are a normal fine measure, and V(z) has size 2^δ.
-/

set_option autoImplicit false
open Set Cardinal Function Order TreeProperty TreeProperty.Posets
open BAOmega2 BAOmega2.Measured BAOmega2.MasterRow

namespace OwnReading
universe u
open Statement (Pk NormalFine IsSupercompact IsPowerSupercompact IsZFC)

/-! ### Two facts about normal measures -/

section
variable {κ : Cardinal.{u}} {Z X Y : Type u} {N : Measure κ Z} {d : Z → Idx κ}

/-- Subsets B(z) agree on s(z) with one fixed set, for almost every z. -/
theorem approx {s : Z → Set X} (h : IsNormalFineFor N s) (B : Z → Set X) :
    ∃ A : Set X, ∀ᶠ z in N, ∀ x ∈ s z, (x ∈ B z ↔ x ∈ A) := by
  refine ⟨{x | ∀ᶠ z in N, x ∈ B z}, h.diag fun x ↦ ?_⟩
  by_cases k : ∀ᶠ z in N, x ∈ B z
  · exact k.mono fun z l ↦ iff_of_true l k
  · exact (Ultrafilter.eventually_not.mpr k).mono fun z l ↦ iff_of_false l k

/-- A subset p(z) of V(z) with fewer than d(z) elements is the same set for almost every z. -/
theorem fixed (D : IsNormalFineFor N fun z ↦ Iio (d z)) {V : Z → Set X} (h : IsNormalFineFor N V)
    (p : Z → Set X) (sm : ∀ᶠ z in N, p z ⊆ V z ∧ #(p z) < #(Iio (d z))) :
    ∃ A : Set X, #A < κ ∧ ∀ᶠ z in N, p z = A := by
  let A := {x | ∀ᶠ z in N, x ∈ p z}
  have size : #A < κ := by
    by_contra! large
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType κ).le.trans large)
    have a : ∀ᶠ z in N, ∀ i ∈ Iio (d z), (e i).val ∈ p z := D.diag fun i ↦ (e i).property
    obtain ⟨z, l, _, small⟩ := (a.and sm).exists
    let f (i : Iio (d z)) : p z := ⟨_, l i i.property⟩
    have inj : Injective f := fun _ _ b ↦ Subtype.ext
      (e.injective (Subtype.ext (congrArg (fun a : p z ↦ a.val) b)))
    exact small.not_ge (mk_le_of_injective inj)
  have s (x : X) : ∀ᶠ z in N, x ∈ p z → x ∈ A := by
    by_cases k : x ∈ A
    · exact .of_forall fun _ _ ↦ k
    · exact (Ultrafilter.eventually_not.mpr k).mono fun _ n m ↦ (n m).elim
  refine ⟨A, size, ?_⟩
  filter_upwards [h.diag s, sm, N.complete size (A := fun x : A ↦ fun z ↦ x.val ∈ p z)
    fun x ↦ x.property] with z b k c
  exact subset_antisymm (fun _ m ↦ b _ (k.1 m) m) fun _ m ↦ c ⟨_, m⟩

/-- P_δ(V(z)) for δ = d(z), as a subset of P_κ(Y). -/
def Few (d : Z → Idx κ) (V : Z → Set Y) (z : Z) : Set (SmallSubset κ Y) :=
  {x | x.val ⊆ V z ∧ #x.val < #(Iio (d z))}

theorem few_normal (hi : κ.IsInaccessible) (D : IsNormalFineFor N fun z ↦ Iio (d z))
    {V : Z → Set Y} (h : IsNormalFineFor N V) : IsNormalFineFor N (Few d V) := by
  refine ⟨fun x ↦ ?_, fun R r ↦ ?_⟩
  · obtain ⟨i, le⟩ := exists_le_card_Iio x.property
    filter_upwards [subset_event h x.property, D.isInaccessible hi, D.fine i] with z a b c
    exact ⟨a, le.trans_lt (b.2 i c)⟩
  · obtain ⟨x, hx⟩ := r.choice
    obtain ⟨A, small, e⟩ := fixed D h (fun z ↦ (x z).val) (hx.mono fun z k ↦ k.1)
    refine ⟨⟨A, small⟩, ?_⟩
    filter_upwards [hx, e] with z a b
    have eq : x z = ⟨A, small⟩ := Subtype.ext b
    exact eq ▸ a.2

/-- If V(z) consists of subsets of κ, then their traces on d(z) are all subsets of d(z), each of
them once. -/
theorem power (hi : κ.IsInaccessible) (D : IsNormalFineFor N fun z ↦ Iio (d z))
    {V : Z → Set (Set (Idx κ))} (h : IsNormalFineFor N V) :
    ∀ᶠ z in N, #(V z) = 2 ^ #(Iio (d z)) := by
  classical
  have : Infinite (Idx κ) := Over.infinite hi
  let g (p : Set (Idx κ) × Set (Idx κ)) : Idx κ :=
    if c : ∃ i, ¬(i ∈ p.1 ↔ i ∈ p.2) then c.choose else Classical.arbitrary _
  have sep : ∀ᶠ z in N, ∀ p ∈ V z ×ˢ V z, g p ∈ Iio (d z) := (h.prod h).operation D g
  have hit : ∀ᶠ z in N, ∀ C : Set (Idx κ), ∃ A ∈ V z, ∀ i ∈ Iio (d z), (i ∈ C ↔ i ∈ A) := by
    by_contra no
    have no' : ∀ᶠ z in N, ∃ C : Set (Idx κ), ∀ A ∈ V z, ¬ ∀ i ∈ Iio (d z), (i ∈ C ↔ i ∈ A) :=
      (Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by
        by_contra c
        exact n fun C ↦ by
          by_contra c'
          exact c ⟨C, fun A hA k ↦ c' ⟨A, hA, k⟩⟩
    obtain ⟨C, hC⟩ := no'.choice
    obtain ⟨A, hA⟩ := approx D C
    obtain ⟨z, n, a, v⟩ := (hC.and (hA.and (h.fine A))).exists
    exact n A v a
  filter_upwards [sep, hit] with z a b
  rw [← mk_set]
  let f (A : V z) : Set (Iio (d z)) := {i | i.val ∈ A.val}
  refine mk_congr (Equiv.ofBijective f ⟨fun A A' e ↦ ?_, fun C ↦ ?_⟩)
  · by_contra ne
    have c : ∃ i, ¬(i ∈ A.val ↔ i ∈ A'.val) := by
      by_contra! c
      exact ne (Subtype.ext (Set.ext c))
    have m := a (A.val, A'.val) ⟨A.property, A'.property⟩
    simp only [g, dite_eq_left c] at m
    exact c.choose_spec (Set.ext_iff.mp e ⟨_, m⟩)
  · obtain ⟨A, hA, k⟩ := b (Subtype.val '' C)
    refine ⟨⟨A, hA⟩, Set.ext fun i ↦ (k i.val i.property).symm.trans ?_⟩
    exact ⟨fun ⟨i', hi', e⟩ ↦ Subtype.ext e ▸ hi', fun hi' ↦ ⟨i, hi', rfl⟩⟩

end

/-! ### The trace of a measure -/

section
variable {κ : Cardinal.{u}} {Y : Type u}

/-- The trace on S of the measure one sets in T. -/
def Trace (M : Measure κ (SmallSubset κ Y)) (S : Set (SmallSubset κ Y))
    (T : Set (Set (SmallSubset κ Y))) (A : Set (SmallSubset κ Y)) : Prop :=
  ∃ B ∈ T, (∀ᶠ x in M, x ∈ B) ∧ ∀ x ∈ S, (x ∈ A ↔ x ∈ B)

/-- The trace is a δ-complete normal fine ultrafilter on S = P_δ(V). -/
structure Good (M : Measure κ (SmallSubset κ Y)) (δ : Cardinal.{u}) (V : Set Y)
    (S : Set (SmallSubset κ Y)) (T : Set (Set (SmallSubset κ Y))) : Prop where
  total : ∀ A, Trace M S T A ∨ Trace M S T Aᶜ
  proper : ∀ B ∈ T, (∀ᶠ x in M, x ∈ B) → ∃ x ∈ S, x ∈ B
  complete : ∀ C ⊆ T, #C < δ → (∀ B ∈ C, ∀ᶠ x in M, x ∈ B) → Trace M S T (⋂₀ C)
  fine : ∀ y ∈ V, Trace M S T {x | y ∈ x.val}
  normal : ∀ R : Set (Y × SmallSubset κ Y), Trace M S T {x | ∃ y ∈ x.val, (y, x) ∈ R} →
    ∃ y ∈ V, Trace M S T {x | (y, x) ∈ R}

variable {Z : Type u} {N : Measure κ Z} {d : Z → Idx κ} {M : Measure κ (SmallSubset κ Y)}
  {V : Z → Set Y} {T : Z → Set (Set (SmallSubset κ Y))}

/-- If N is normal and fine for all sets of subsets of P_κ(Y), then almost every trace is good. -/
theorem traces (hi : κ.IsInaccessible) (hM : IsNormalFineFor M fun x ↦ x.val)
    (D : IsNormalFineFor N fun z ↦ Iio (d z)) (hV : IsNormalFineFor N V)
    (hT : IsNormalFineFor N T) :
    ∀ᶠ z in N, Good M #(Iio (d z)) (V z) (Few d V z) (T z) := by
  have hS := few_normal hi D hV
  have total : ∀ᶠ z in N, ∀ A, Trace M (Few d V z) (T z) A ∨ Trace M (Few d V z) (T z) Aᶜ := by
    by_contra no
    have no' : ∀ᶠ z in N, ∃ A, ¬Trace M (Few d V z) (T z) A ∧ ¬Trace M (Few d V z) (T z) Aᶜ :=
      (Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by push Not at n; exact n
    obtain ⟨A, hA⟩ := no'.choice
    obtain ⟨B, hB⟩ := approx hS A
    by_cases m : ∀ᶠ x in M, x ∈ B
    · obtain ⟨z, ⟨a, _⟩, b, c⟩ := (hA.and (hB.and (hT.fine B))).exists
      exact a ⟨B, c, m, b⟩
    · obtain ⟨z, ⟨_, a⟩, b, c⟩ := (hA.and (hB.and (hT.fine Bᶜ))).exists
      exact a ⟨Bᶜ, c, Ultrafilter.eventually_not.mpr m, fun x hx ↦ not_congr (b x hx)⟩
  have proper : ∀ᶠ z in N, ∀ B ∈ T z, (∀ᶠ x in M, x ∈ B) → ∃ x ∈ Few d V z, x ∈ B := by
    by_contra no
    obtain ⟨B, hB⟩ := hT.press (fun B z ↦ (∀ᶠ x in M, x ∈ B) ∧ ∀ x ∈ Few d V z, x ∉ B)
      ((Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by push Not at n; exact n)
    obtain ⟨_, m, _⟩ := hB.exists
    obtain ⟨x, hx⟩ := m.exists
    obtain ⟨z, ⟨_, b⟩, c⟩ := (hB.and (hS.fine x)).exists
    exact b x c hx
  have complete : ∀ᶠ z in N, ∀ C ⊆ T z, #C < #(Iio (d z)) → (∀ B ∈ C, ∀ᶠ x in M, x ∈ B) →
      Trace M (Few d V z) (T z) (⋂₀ C) := by
    by_contra no
    have no' : ∀ᶠ z in N, ∃ C ⊆ T z, #C < #(Iio (d z)) ∧ (∀ B ∈ C, ∀ᶠ x in M, x ∈ B) ∧
        ¬Trace M (Few d V z) (T z) (⋂₀ C) :=
      (Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by push Not at n; exact n
    obtain ⟨C, hC⟩ := no'.choice
    obtain ⟨C', small, e⟩ := fixed D hT C (hC.mono fun z k ↦ ⟨k.1, k.2.1⟩)
    obtain ⟨_, k, e'⟩ := (hC.and e).exists
    have m : ∀ᶠ x in M, x ∈ ⋂₀ C' :=
      (M.complete small (A := fun B : C' ↦ fun x ↦ x ∈ B.val)
        fun B ↦ k.2.2.1 B.val (e' ▸ B.property)).mono fun x l B hB ↦ l ⟨B, hB⟩
    obtain ⟨z, ⟨_, _, _, n⟩, e'', t⟩ := (hC.and (e.and (hT.fine (⋂₀ C')))).exists
    exact n (e'' ▸ ⟨_, t, m, fun _ _ ↦ Iff.rfl⟩)
  have fine : ∀ᶠ z in N, ∀ y ∈ V z, Trace M (Few d V z) (T z) {x | y ∈ x.val} :=
    (hV.diag (R := fun y z ↦ {x : SmallSubset κ Y | y ∈ x.val} ∈ T z) fun y ↦ hT.fine _).mono
      fun z l y hy ↦ ⟨_, l y hy, hM.fine y, fun _ _ ↦ Iff.rfl⟩
  have normal : ∀ᶠ z in N, ∀ R : Set (Y × SmallSubset κ Y),
      Trace M (Few d V z) (T z) {x | ∃ y ∈ x.val, (y, x) ∈ R} →
        ∃ y ∈ V z, Trace M (Few d V z) (T z) {x | (y, x) ∈ R} := by
    by_contra no
    have no' : ∀ᶠ z in N, ∃ R : Set (Y × SmallSubset κ Y),
        Trace M (Few d V z) (T z) {x | ∃ y ∈ x.val, (y, x) ∈ R} ∧
          ∀ y ∈ V z, ¬Trace M (Few d V z) (T z) {x | (y, x) ∈ R} :=
      (Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by push Not at n; exact n
    obtain ⟨R, hR⟩ := no'.choice
    obtain ⟨R', hR'⟩ := approx (hV.prod hS) R
    obtain ⟨B, hB⟩ := hT.press (fun B z ↦ (∀ᶠ x in M, x ∈ B) ∧
      ∀ x ∈ Few d V z, (x ∈ {x : SmallSubset κ Y | ∃ y ∈ x.val, (y, x) ∈ R z} ↔ x ∈ B))
      (hR.mono fun z k ↦ k.1)
    obtain ⟨_, m, _⟩ := hB.exists
    have m' : ∀ᶠ x in M, ∃ y ∈ x.val, (y, x) ∈ R' := m.mono fun x hx ↦ by
      obtain ⟨z, ⟨_, b⟩, c, s⟩ := (hB.and (hR'.and (hS.fine x))).exists
      obtain ⟨y, yx, r⟩ := (b x s).mpr hx
      exact ⟨y, yx, (c (y, x) ⟨s.1 yx, s⟩).mp r⟩
    obtain ⟨y, hy⟩ := hM.press (fun y x ↦ (y, x) ∈ R') m'
    obtain ⟨z, ⟨_, n⟩, c, v, t⟩ :=
      (hR.and (hR'.and ((hV.fine y).and (hT.fine {x | (y, x) ∈ R'})))).exists
    exact n y v ⟨_, t, hy, fun x s ↦ c (y, x) ⟨v, s⟩⟩
  filter_upwards [total, proper, complete, fine, normal] with z a b c e f
  exact ⟨a, b, c, e, f⟩

variable {δ : Cardinal.{u}} {W : Set Y} {Q : Set (Set (SmallSubset κ Y))}

/-- A good trace gives a normal fine ultrafilter on P_δ(W) in the sense of the textbook. -/
theorem Good.normalFine (unc : ℵ₀ < δ) (lt : δ < κ)
    (g : Good M δ W {x | x.val ⊆ W ∧ #x.val < δ} Q) :
    ∃ U : Ultrafilter (Pk δ W), NormalFine δ W U := by
  set S : Set (SmallSubset κ Y) := {x | x.val ⊆ W ∧ #x.val < δ} with hS
  -- Finitely many, and even fewer than δ, sets in the trace have a common part in the trace.
  have meet : ∀ C : Set (Set (SmallSubset κ Y)), #C < δ → (∀ A ∈ C, Trace M S Q A) →
      Trace M S Q (⋂₀ C) := by
    intro C small h
    choose! f hf using h
    obtain ⟨B, hB, m, e⟩ := g.complete (f '' C) (by rintro _ ⟨A, hA, rfl⟩; exact (hf A hA).1)
      (mk_image_le.trans_lt small) (by rintro _ ⟨A, hA, rfl⟩; exact (hf A hA).2.1)
    refine ⟨B, hB, m, fun x hx ↦ Iff.trans ?_ (e x hx)⟩
    constructor
    · rintro k _ ⟨A, hA, rfl⟩
      exact ((hf A hA).2.2 x hx).mp (k A hA)
    · intro k A hA
      exact ((hf A hA).2.2 x hx).mpr (k _ ⟨A, hA, rfl⟩)
  have pair : ∀ A B, Trace M S Q A → Trace M S Q B → Trace M S Q (A ∩ B) := by
    intro A B a b
    have := meet {A, B} (((Set.toFinite _).mk_lt_aleph0).trans unc) (by
      rintro _ (rfl | rfl)
      exacts [a, b])
    rwa [sInter_pair] at this
  have meets : ∀ A, Trace M S Q A → ∃ x ∈ S, x ∈ A := by
    rintro A ⟨B, hB, m, e⟩
    obtain ⟨x, hx, k⟩ := g.proper B hB m
    exact ⟨x, hx, (e x hx).mpr k⟩
  have up : ∀ A B, Trace M S Q A → (∀ x ∈ S, x ∈ A → x ∈ B) → Trace M S Q B := by
    intro A B a sub
    refine (g.total B).resolve_right fun b ↦ ?_
    obtain ⟨x, hx, k, l⟩ := meets _ (pair _ _ a b)
    exact l (sub x hx k)
  have all : Trace M S Q univ := by
    have := meet ∅ ((mk_eq_zero _).trans_lt (aleph0_pos.trans unc)) (by simp)
    rwa [sInter_empty] at this
  let F : Filter (SmallSubset κ Y) :=
    { sets := {A | Trace M S Q A}
      univ_sets := all
      sets_of_superset := fun {A B} a sub ↦ up A B a fun x _ k ↦ sub k
      inter_sets := fun {A B} a b ↦ pair A B a b }
  have mem : ∀ A, A ∈ F ↔ Trace M S Q A := fun _ ↦ Iff.rfl
  let E : Ultrafilter (SmallSubset κ Y) := .ofComplNotMemIff F fun A ↦ by
    rw [mem, mem]
    refine ⟨fun n ↦ (g.total A).resolve_right n, fun a b ↦ ?_⟩
    obtain ⟨x, _, k, l⟩ := meets _ (pair _ _ a b)
    exact l k
  have memE : ∀ A, A ∈ E ↔ Trace M S Q A := fun _ ↦ Iff.rfl
  -- P_δ(W) is embedded onto S.
  let i (s : Pk δ W) : SmallSubset κ Y := ⟨Subtype.val '' s.1, (mk_image_le.trans_lt s.2).trans lt⟩
  have inj : Injective i := fun s t e ↦
    Subtype.ext (Subtype.val_injective.image_injective (congrArg Subtype.val e))
  have onto : ∀ x ∈ S, ∃ s, i s = x := by
    rintro x ⟨sub, small⟩
    refine ⟨⟨Subtype.val ⁻¹' x.val, (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt
      small⟩, Subtype.ext ?_⟩
    change Subtype.val '' (Subtype.val ⁻¹' x.val) = x.val
    rw [image_preimage_eq_inter_range, Subtype.range_val]
    exact inter_eq_left.mpr sub
  have large : range i ∈ E := up univ _ all fun x hx _ ↦ onto x hx
  have memU : ∀ A : Set (Pk δ W), A ∈ E.comap inj large ↔ Trace M S Q (i '' A) := fun A ↦
    Ultrafilter.mem_comap E inj large
  refine ⟨E.comap inj large, fun C small h ↦ ?_, fun a ↦ ?_, fun f h ↦ ?_⟩
  · rw [memU]
    refine up _ _ (meet ((fun A ↦ i '' A) '' C) (mk_image_le.trans_lt small) ?_) fun x hx k ↦ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact (memU A).mp (h A hA)
    · obtain ⟨s, rfl⟩ := onto x hx
      refine ⟨s, fun A hA ↦ ?_, rfl⟩
      obtain ⟨t, ht, e⟩ := k _ ⟨A, hA, rfl⟩
      exact inj e ▸ ht
  · rw [memU]
    refine up _ _ (g.fine a.1 a.2) fun x hx k ↦ ?_
    obtain ⟨s, rfl⟩ := onto x hx
    obtain ⟨b, hb, e⟩ := k
    exact ⟨s, Subtype.ext e ▸ hb, rfl⟩
  · rw [memU] at h
    obtain ⟨y, hy, k⟩ := g.normal {p | ∃ s, i s = p.2 ∧ (f s).1 = p.1} (up _ _ h fun x _ k ↦ by
      obtain ⟨s, hs, rfl⟩ := k
      exact ⟨(f s).1, ⟨f s, hs, rfl⟩, s, rfl, rfl⟩)
    refine ⟨⟨y, hy⟩, (memU _).mpr (up _ _ k fun x _ l ↦ ?_)⟩
    obtain ⟨s, e, e'⟩ := l
    exact ⟨s, Subtype.ext e', e⟩

end

/-! ### The theorems -/

/-- Normal fine ultrafilters can be transported to sets of the same size. -/
theorem equiv {κ : Cardinal.{u}} {X Y : Type u} (e : X ≃ Y) {U : Ultrafilter (Pk κ X)}
    (h : NormalFine κ X U) : ∃ U' : Ultrafilter (Pk κ Y), NormalFine κ Y U' := by
  let f (x : Pk κ X) : Pk κ Y := ⟨e '' x.1, mk_image_le.trans_lt x.2⟩
  refine ⟨U.map f, fun C small k ↦ ?_, fun a ↦ ?_, fun g k ↦ ?_⟩
  · refine U.mem_of_superset (h.complete ((fun A ↦ f ⁻¹' A) '' C) (mk_image_le.trans_lt small) ?_)
      fun x hx A hA ↦ hx _ ⟨A, hA, rfl⟩
    rintro _ ⟨A, hA, rfl⟩
    exact k A hA
  · obtain ⟨x, rfl⟩ := e.surjective a
    exact U.mem_of_superset (h.fine x) fun z hz ↦ mem_image_of_mem e hz
  · obtain ⟨a, ha⟩ := h.normal (fun x ↦ e.symm (g (f x))) (U.mem_of_superset k fun z hz ↦ by
      obtain ⟨x, hx, eq⟩ := hz
      change e.symm (g (f z)) ∈ z.1
      rw [← eq, e.symm_apply_apply]
      exact hx)
    refine ⟨e a, U.mem_of_superset ha fun z hz ↦ ?_⟩
    change g (f z) = e a
    exact (e.symm_apply_eq.mp hz)

section
variable {κ : Cardinal.{u}} (sc : IsSupercompact κ)
include sc

/-- One measure which sees κ, the subsets of κ, and the sets of subsets of P_κ(𝒫(κ)). -/
theorem setup : ∃ (Z : Type u) (N : Measure κ Z) (d : Z → Idx κ) (V : Z → Set (Set (Idx κ)))
    (T : Z → Set (Set (SmallSubset κ (Set (Idx κ))))),
    IsNormalFineFor N (fun z ↦ Iio (d z)) ∧ IsNormalFineFor N V ∧ IsNormalFineFor N T := by
  let P := SmallSubset κ (Set (Idx κ))
  have one : #(Set (Idx κ)) ≤ #P := by
    refine mk_le_of_injective (f := fun y ↦ (⟨{y}, ?_⟩ : P)) fun y y' e ↦ ?_
    · rw [mk_singleton]
      exact one_lt_aleph0.trans sc.1
    · exact singleton_injective (congrArg Subtype.val e)
  have two : #P ≤ #(Set P) := by
    rw [mk_set]
    exact (cantor _).le
  have zero : #(Idx κ) ≤ #(Set (Idx κ)) := by
    rw [mk_set]
    exact (cantor _).le
  have three := zero.trans (one.trans two)
  obtain ⟨U, hU⟩ := sc.2 (Set P) ((mk_ord_toType κ).ge.trans three)
  obtain ⟨N, hN⟩ := OwnReading.measure (Equiv.refl _) hU
  let w : Window N (Set P) := ⟨fun z ↦ z.val, hN, fun z ↦ z.property⟩
  obtain ⟨d, D⟩ := initial (narrow w three)
  exact ⟨_, N, d, _, _, D, (narrow w (one.trans two)).normal, hN⟩

/-- κ is inaccessible, and the inaccessible cardinals are unbounded in κ. -/
theorem inaccessibles : κ.IsInaccessible ∧
    ∀ γ < κ, ∃ θ : Cardinal.{u}, γ < θ ∧ θ < κ ∧ θ.IsInaccessible := by
  obtain ⟨Z, N, d, _, _, D, _, _⟩ := setup sc
  have hi : κ.IsInaccessible := Measured.inaccessible sc.1 D
  refine ⟨hi, fun γ lt ↦ ?_⟩
  obtain ⟨x, le⟩ := exists_le_card_Iio lt
  obtain ⟨z, ⟨a, b⟩, c⟩ := ((D.isInaccessible hi).and (D.fine x)).exists
  exact ⟨_, le.trans_lt (b x c), mk_predecessors_lt κ (d z), a⟩

/-- If κ is supercompact, then some δ < κ is 2^δ-supercompact. -/
theorem reflect : ∃ δ < κ, IsPowerSupercompact δ := by
  obtain ⟨Z, N, d, V, T, D, hV, hT⟩ := setup sc
  have hi := (inaccessibles sc).1
  obtain ⟨U, hU⟩ := sc.2 (Set (Idx κ)) (by
    rw [mk_set, mk_ord_toType]
    exact (cantor κ).le)
  obtain ⟨M, hM⟩ := OwnReading.measure (Equiv.refl _) hU
  obtain ⟨z, g, s, i, _⟩ := ((traces hi hM D hV hT).and ((power hi D hV).and
    (D.isInaccessible hi))).exists
  have lt : #(Iio (d z)) < κ := mk_predecessors_lt κ (d z)
  obtain ⟨U', hU'⟩ := Good.normalFine i.aleph0_lt lt g
  have eq : #(V z) = #(Set (#(Iio (d z))).ord.ToType) := by
    rw [s, mk_set, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  exact ⟨_, lt, i.aleph0_lt, equiv e hU'⟩

/-- If κ is supercompact, then there is a countable transitive model of ZFC and Baumgartner's axiom
for ℵ₂-dense sets of reals. The cardinals used in the proof are δ < θ < κ, where δ is
2^δ-supercompact and θ is inaccessible. -/
theorem model_inside : ∃ δ θ : Cardinal.{u}, δ < θ ∧ θ < κ ∧ IsPowerSupercompact δ ∧
    θ.IsInaccessible ∧ ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ Statement.BA (fun x y : A ↦ x.1 ∈ y.1) := by
  obtain ⟨δ, lt, h⟩ := reflect sc
  obtain ⟨θ, a, b, c⟩ := (inaccessibles sc).2 δ lt
  exact ⟨δ, θ, a, b, h, c, model_below h c a⟩

end
end OwnReading
