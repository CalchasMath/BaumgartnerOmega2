module

public import BAOmega2.Schedule

@[expose] public section

/-! # From a normal fine measure to Baumgartner’s axiom at ω₂ -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Schedule
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean Over
variable {κ μ : Cardinal.{u}} {C P X Y I : Type u} [Preorder C] [Preorder P]
open Relative
open Combined hiding valB
open Iteration (Edge Place Length Slot pack unpack edge_size slot_size place_size product_le plus_one finite_size)

section
open Internal
variable [LinearOrder I] {i : I} {F : System (Joint P I κ) I (Edge κ)}
variable {cl' : IsCountablyClosed (Joint P I κ)}

def query (F : System (Joint P I κ) I (Edge κ)) (i : I) : Slot κ → Prev F i :=
  ask (freeze F i) i

theorem schedule (inf : ℵ₀ ≤ κ) (chain : ChainCondition (succ κ) P) (large : κ < cof I)
    (coins : Place κ ↪ I) (cc : (over F univ cl').CC) (f : Slot κ → Alg F) (c : Plan P I κ) :
    ∃ i, i ∉ range coins ∧ ∃ d ≤ c,
      ∀ v, On (part F univ d) (f v) (embed F i (query F i v)) := by
  obtain ⟨r,l,n,k⟩ := family_code inf chain (plan_closed inf) cc (slot_size inf) f c
  obtain ⟨j,h⟩ := early_family F inf large (slot_size inf) n
  obtain ⟨i,a,b,d,u,e⟩ := fresh inf large coins n j r
  refine ⟨i,b,d,u.trans l,fun v => ((k v).below (part_mono _ _ u)).trans (On.symm ?_)⟩
  have y := congrArg (embed F i) (show _ = _ from ask_on (freeze F i) e v)
  rw [map_inf,map_inf,embed_part,h _ a] at y
  exact y

theorem respond {p : Alg F} {R S : Rows (Alg F) κ} (h : Full p R) (k : Full p S)
    {d : Plan P I κ} (m : Answered F i (query F i))
    (e : ∀ v, On (part F univ d) (pack p R S v) (embed F i (query F i v))) :
    Nonempty (Match (part F univ d ⊓ p) R S) := by
  let a := query F i
  let v := part (freeze F i) (Iio i) d ⊓ a none
  have eq : embed F i v = part F univ d ⊓ p := by
    unfold v
    rw [map_inf,embed_part]
    exact (e none).symm
  have r : Same (part F univ d ⊓ p) R (liftRows (embed F i) (unpack a false)) :=
    fun x n => (e (some (false,x,n))).below inf_le_left
  have s : Same (part F univ d ⊓ p) S (liftRows (embed F i) (unpack a true)) :=
    fun x n => (e (some (true,x,n))).below inf_le_left
  have sub : v ≤ usable a := by
    refine usable_max inf_le_right fun b => reflect_full _ (embed_injective F i) ?_
    rw [eq]
    cases b
    · exact r.full inf_le_right h
    exact s.full inf_le_right k
  obtain ⟨z⟩ := m
  exact ⟨r.symm.matching s.symm (eq.ge.trans (OrderHomClass.mono _ sub)) z⟩

theorem isomorphisms (inf : ℵ₀ ≤ κ) (chain : ChainCondition (succ κ) P) (large : κ < cof I)
    (coins : Place κ ↪ I) (cc : (over F univ cl').CC) (svc : ∀ i, i ∉ range coins → Answered F i (query F i))
    (p : Alg F) (pos : p ≠ ⊥) (R S : Rows (Alg F) κ) (h : Full p R) (k : Full p S) :
    ∃ b ≤ p, b ≠ ⊥ ∧ Nonempty (Match b R S) := by
  obtain ⟨t,u⟩ := valB.exists_le pos
  obtain ⟨i,w,d,l,e⟩ := schedule inf chain large coins cc (pack p R S) t.base.1
  exact ⟨_,inf_le_right,ne_bot_of_le_ne_bot (part_alive t l) (inf_le_inf_left _ u),
    respond h k (svc i w) e⟩
end

omit [Preorder P] in
theorem partial_size {X Y : Type u} (inf : ℵ₀ ≤ μ) (pow : μ ^ κ = μ)
    (x : #X ≤ μ) (y : #Y ≤ μ) :
    #(LtPartialFunction (succ κ) (fun _ : X => Y)) ≤ μ := by
  let f (p : LtPartialFunction (succ κ) (fun _ : X => Y)) : Diagonal.Pieces κ (X × Option Y) :=
    ⟨(fun i => (i,p.lookup i)) '' p.dom,mk_image_le.trans (lt_succ_iff.mp p.mk_dom_lt)⟩
  have mono {p q} (e : f p = f q) : p ≤ q := by
    intro i b h
    have t : (i,q.lookup i) ∈ (f q).val := mem_image_of_mem (fun i => (i,q.lookup i))
      (LtPartialFunction.mem_dom_iff_exists.mpr ⟨_,h⟩)
    rw [← e] at t
    obtain ⟨j,_,eq⟩ := t
    obtain rfl := (Prod.mk.inj eq).1
    exact (Prod.mk.inj eq).2.trans h
  exact (mk_le_of_injective (f := f) (fun _ _ h => le_antisymm (mono h) (mono h.symm))).trans
    (Diagonal.pieces_size inf pow (product_le inf x (plus_one inf y)))

theorem size (inf : ℵ₀ ≤ κ) (hp : #P ≤ 2 ^ κ)
    (F : System (Joint P (Length κ) κ) (Length κ) (Edge κ)) : #(All F) ≤ 2 ^ κ := by
  have pow : ((2 : Cardinal.{u}) ^ κ) ^ κ = 2 ^ κ := by rw [← power_mul,mul_eq_self inf]
  have b := succ_le_of_lt (cantor κ)
  have a := inf.trans (cantor κ).le
  have len : #(Length κ) ≤ 2 ^ κ := (mk_ord_toType _).le.trans b
  have plan := partial_size a pow len (task_size inf b pow hp)
  exact Combined.size F a (product_le a plan hp) (by rwa [mk_univ])
    ((edge_size inf).trans (cantor _).le)

/-- Force a schedule at the same time as the matching preparation.
The schedule can collapse cardinals above κ. -/
theorem solve (hi : κ.IsInaccessible) (h : Measured.Matching κ P) :
    ∃ F : System (Joint P (Length κ) κ) (Length κ) (Edge κ), #(All F) ≤ 2 ^ κ ∧
      PreservesRegular (Alg F) (ℵ_ 1) ∧ PreservesRegular (Alg F) κ ∧
      Collapses (All F) (ℵ_ 1) κ ∧ Internal.Solves (Alg F) κ := by
  have : Infinite (Idx κ) := Over.infinite hi
  have inf := hi.aleph0_lt.le
  obtain ⟨coins⟩ := (Cardinal.le_def _ _).mp
    (((place_size inf).trans (le_succ κ)).trans_eq (mk_ord_toType _).symm)
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat Bool
  let color := (⟨c,hc⟩ : Bool ↪ ℕ).trans (Infinite.natEmbedding (Edge κ))
  have joint : Over.Prepared κ (Joint P (Length κ) κ) := Product.prepare hi h (plan_closed inf)
  obtain ⟨F,cc,free,svc⟩ :=
    build (Over.closed joint) coins color (fun i G => ask G i) hi joint
  have large : κ < cof (Length κ) := by
    unfold Length Idx
    rw [Ordinal.cof_toType,(isRegular_succ inf).cof_ord]
    exact lt_succ _
  exact ⟨F,size inf h.small F,Base.CC.preserves cc isRegular_aleph_one (by simp) joint.one,
    Base.CC.preserves cc hi.isRegular hi.aleph0_lt joint.keep,
    joint.collapse.pull (baseProj F univ),continuum coins color free,
    isomorphisms inf h.cc large coins cc svc⟩

end BAOmega2.Schedule

namespace BAOmega2
open Set Cardinal Order TreeProperty TreeProperty.BV TreeProperty.Posets NoAronszajn TauCeti.Forcing
open Measured
variable {κ θ : Cardinal.{u}}

/-- This statement names only the cardinals the final model must compute correctly. -/
def RealizesBA (κ : Cardinal.{u}) : Prop :=
  ∃ (Q : Type u) (_ : Preorder Q), Nonempty Q ∧ #Q ≤ 2 ^ κ ∧
    PreservesRegular (RegularCompletion Q) (ℵ_ 1) ∧ PreservesRegular (RegularCompletion Q) κ ∧
    Collapses Q (ℵ_ 1) κ ∧ Internal.Solves (RegularCompletion Q) κ

theorem CanForce.realizes (a : CanForce κ) (hi : κ.IsInaccessible) : RealizesBA κ := by
  obtain ⟨P,_,_,h⟩ := a
  have := Schedule.plan_nonempty P (Iteration.Length κ) κ
  obtain ⟨F,s⟩ := Schedule.solve hi h
  exact ⟨Combined.All F,inferInstance,inferInstance,s⟩

theorem RealizesBA.model (a : RealizesBA κ) (unc : ℵ_ 1 < κ) (height : θ.IsInaccessible)
    (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.BA (InSet A) := by
  obtain ⟨Q,_,_,size,one,keep,collapse,solves⟩ := a
  have small := size.trans_lt (height.isStrongLimit.isStrongPrelimit lt)
  have : IsHeight θ (RegularCompletion Q) := Internal.height_of_small height regularCompletionMap small
  have : Nontrivial (RegularCompletion Q) :=
    ⟨⟨_,_,regularCompletionMap.ne_bot (Classical.arbitrary Q)⟩⟩
  have eq : succ ℵ₀ = ℵ_ (1 : Ordinal.{u}) := by simp
  refine solves.transitive_model (unc.trans lt) lt
    (eq ▸ Internal.Gap.successor (a := ℵ₀) (eq.symm ▸ one))
    (Internal.Gap.of_regular unc keep ?_)
  exact fun _ o => collapse.ontoVal_eq_top regularCompletionMap (mk_toType_lt o)

theorem realizes_of_measure (unc : ℵ₀ < κ) (M : Measure κ (Points κ))
    (normal : IsNormalFineFor M (fun z => z.val)) : RealizesBA κ :=
  CanForce.realizes (force_of_measure unc M normal) (high unc normal)

/-- The forcing conclusion from supercompactness, in the original universe. -/
theorem realizes_of_supercompact (sc : Supercompact κ) : RealizesBA κ := by
  obtain ⟨M,h⟩ := sc.2 _ (cantor κ).le
  exact realizes_of_measure sc.1 M h

theorem ba_below (unc : ℵ₀ < κ) (M : Measure κ (Points κ))
    (normal : IsNormalFineFor M (fun z => z.val)) (height : θ.IsInaccessible) (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.BA (InSet A) :=
  (realizes_of_measure unc M normal).model (Compare.uncountable (high unc normal)) height lt

namespace ChangeUniverse
open Function

/-- Completeness transfers because every indexing type below the lifted cardinal
has an equivalent type in the original universe. -/
def move {Z : Type u} {Y : Type (u+1)} (M : Measure κ Z) (f : Z → Y) :
    Measure (lift.{u+1} κ) Y where
  filter := M.filter.map f
  complete := by
    intro I lt A h
    have : Small.{u} I := small_iff_lift_mk_lt_univ.mpr (by
      rw [lift_id]
      exact lt.trans (lift_lt_univ _))
    let e := equivShrink.{u} I
    have sz : #(Shrink.{u} I) < κ :=
      lift_lt.{u,u+1}.mp (((lift_mk_eq'.mpr ⟨e.symm⟩).trans (lift_id'.{u,u+1} _)).trans_lt lt)
    have k := M.complete sz (A := fun i z => A (e.symm i) (f z)) fun i => h (e.symm i)
    exact k.mono fun z g i => by simpa using g (e i)

theorem transport (M : Measure κ (Points κ)) (h : IsNormalFineFor M (fun z => z.val)) :
    ∃ N : Measure (lift.{u+1} κ) (Points (lift.{u+1} κ)),
      IsNormalFineFor N (fun z => z.val) := by
  have eq : lift.{u+1} #(Ambient κ) = lift.{u} #(Ambient (lift.{u+1} κ)) := by
    unfold Ambient
    rw [mk_ord_toType,mk_ord_toType,lift_id'.{u,u+1},lift_power,lift_ofNat]
  obtain ⟨e⟩ := lift_mk_eq'.mp eq
  let f (z : Points κ) : Points (lift.{u+1} κ) :=
    ⟨e '' z.val,by
      have le := mk_image_le_lift (f := e) (s := z.val)
      rw [lift_id'.{u,u+1}] at le
      exact le.trans_lt (lift_lt.mpr z.property)⟩
  refine ⟨move M f,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (h.fine x).mono fun z hz => mem_image_of_mem e hz
  intro R a
  have b : ∀ᶠ z in M, ∃ y ∈ e '' z.val, R y (f z) := a
  obtain ⟨x,k⟩ := h.press (fun x z => R (e x) (f z)) (b.mono (by
    rintro z ⟨_,⟨x,hx,rfl⟩,r⟩
    exact ⟨x,hx,r⟩))
  exact ⟨e x,k⟩

end ChangeUniverse

/-- A transitive model in Lean. The model height is the inaccessible
cardinal of the starting type universe, as seen one universe higher. -/
theorem ba_of_measure (unc : ℵ₀ < κ) (M : Measure κ (Points κ))
    (normal : IsNormalFineFor M (fun z => z.val)) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.BA (InSet A) := by
  obtain ⟨N,h⟩ := ChangeUniverse.transport M normal
  have u : ℵ₀ < lift.{u+1} κ := by simpa using lift_lt.{u,u+1}.mpr unc
  exact ba_below u N h IsInaccessible.univ (lift_lt_univ _)

theorem ba_of_supercompact (sc : Supercompact κ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.BA (InSet A) := by
  obtain ⟨M,h⟩ := sc.2 _ (cantor κ).le
  exact ba_of_measure sc.1 M h

end BAOmega2
