module

public import BAOmega2.Diagonal

@[expose] public section

/-! # Preservation of regularity from a relative antichain bound -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Preservation
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I K P : Type u} {κ : Cardinal.{u}} [Preorder P] [Preorder K] {π : Projection P K}

def Meet {Q : Type u} [Preorder Q] (p q : Q) := ∃ r ≤ p, r ≤ q

def Apart (s : Idx κ → Set P) :=
  ∀ i j, i ≠ j → ∀ p ∈ s i, ∀ q ∈ s j, ¬Meet p q

/-- A bound on which colors can still appear over k. -/
def Cuts (π : Projection P K) (s : Idx κ → Set P) (k : K) (b : Idx κ) :=
  ∀ i, b ≤ i → ∀ p ∈ s i, ¬Meet k (π p)

/-- Every colored antichain has bounded colors after a refinement of
the preparatory condition. Within one color any repetitions are allowed. -/
def Relative (π : Projection P K) (κ : Cardinal.{u}) :=
  ∀ s : Idx κ → Set P, (∀ i, #(s i) ≤ κ) → Apart s →
    ∀ k, ∃ l ≤ k, ∃ b, Cuts π s l b

theorem Cuts.mono {s : Idx κ → Set P} {k l : K} {b : Idx κ}
    (le : l ≤ k) (h : Cuts π s k b) : Cuts π s l b := by
  rintro i hi p hp ⟨t,g,f⟩
  exact h i hi p hp ⟨t,g.trans le,f⟩

theorem Relative.bound (rel : Relative π κ) {s : Idx κ → Set P}
    (sz : ∀ i, #(s i) ≤ κ) (sep : Apart s) :
    ∃ n : ElementName K (Idx κ), ∀ k b, n.read k b → Cuts π s k b :=
  ElementName.choose_mono (Cuts π s) (rel s sz sep) Cuts.mono

section
variable {B : Type u} [CompleteBooleanAlgebra B] (m : CompletionMap P B)

theorem represent (cc : ChainCondition (succ κ) P) (b : B) :
    ∃ s : Set P, #s ≤ κ ∧ b = ⨆ p ∈ s, m p := by
  let S := {p : P // m p ≤ b}
  obtain ⟨s,small,le⟩ := (Agreement.width_of_cc m cc).reduce (fun p : S => m p.val)
  refine ⟨Subtype.val '' s,mk_image_le.trans small,le_antisymm ?_ ?_⟩
  · have high : b ≤ ⨆ p : S, m p.val :=
      m.le_of_forall_le_imp_le (fun p h => le_iSup (fun x : S => m x.val) ⟨p,h⟩)
    exact high.trans (le.trans (iSup_le fun p => iSup_le fun hp =>
      le_iSup₂_of_le p.val (mem_image_of_mem _ hp) le_rfl))
  refine iSup_le fun a => iSup_le ?_
  rintro ⟨p,_,rfl⟩
  exact p.property

theorem Relative.excludes (rel : Relative π κ) (cc : ChainCondition (succ κ) P)
    (f : Idx κ → B) (sv : ∀ i j, i ≠ j → f i ⊓ f j = ⊥) :
    ∃ n : ElementName K (Idx κ), ∀ p b, n.read (π p) b → ∀ i, b ≤ i → m p ≤ (f i)ᶜ := by
  choose s size a using fun i => represent m cc (f i)
  have low (i p) (hp : p ∈ s i) : m p ≤ f i :=
    (le_iSup₂_of_le p hp le_rfl).trans (a i).ge
  have sep : Apart s := by
    rintro i j ne p hp q hq ⟨r,l,h⟩
    exact Boolean.meet_pos (m.ne_bot r) ((m.monotone' l).trans (low i p hp))
      ((m.monotone' h).trans (low j q hq)) (sv _ _ ne)
  obtain ⟨n,h⟩ := rel.bound size sep
  refine ⟨n,fun p b read i hi => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)⟩
  rw [a i,inf_iSup_eq]
  apply bot_unique
  refine iSup_le fun q => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hq => le_of_eq (by_contra fun ne => ?_)
  obtain ⟨r,l,k⟩ := m.inf_ne_bot_iff.mp ne
  exact h _ _ read i hi q hq ⟨π r,π.mono l,π.mono k⟩

include m in
/-- The common bound is itself a name for an ordinal in the preparation.
Only the preparation is used to bound a family of fewer than κ such names. -/
theorem Relative.preserves (rel : Relative π κ) (cc : ChainCondition (succ κ) P)
    (safe : PosetPreservesRegular K κ) : PreservesRegular B κ := by
  intro X size f one
  choose n h using fun x => rel.excludes m cc (f x) (one x)
  obtain ⟨a,u⟩ := exists_name_above safe size n
  apply top_unique
  apply m.le_of_forall_le_imp_le
  intro p _
  apply m.le_of_forall_le_exists_le
  intro q _
  obtain ⟨k,l,b,hb⟩ := a.dense (π q)
  obtain ⟨r,v,w⟩ := π.lift q k l
  refine ⟨r,v,le_iSup_of_le b (le_iInf fun x =>
    le_iInf fun y => le_iInf fun ge => ?_)⟩
  apply m.le_of_forall_le_exists_le
  intro t lt
  obtain ⟨s,ls,i,mn⟩ := (n x).dense (π t)
  obtain ⟨z,tz,zs⟩ := π.lift t s ls
  have lt' := u x s i b mn (a.mono (ls.trans ((π.mono lt).trans w)) hb)
  exact ⟨z,tz,h x z i ((n x).mono zs mn) y (lt'.le.trans ge)⟩
end

def Local (π : Projection P K) (κ : Cardinal.{u}) (W : Set P) :=
  ∀ s : Idx κ → Set P, (∀ i, #(s i) ≤ κ) → (∀ i, s i ⊆ W) → Apart s →
    ∀ k, ∃ l ≤ k, ∃ b, Cuts π s l b

/-- A κ-sized set of incompatible choices in W is, on a dense set
of K-conditions, confined to fewer than κ old choices. -/
theorem Local.few {W : Set P} (rel : Local π κ W)
    {X : Type u} (size : #X ≤ κ) (a : X → P) (early : ∀ x, a x ∈ W)
    (inc : ∀ x y, x ≠ y → ¬Meet (a x) (a y)) (k : K) :
    ∃ l ≤ k, #{x | Meet l (π (a x))} < κ := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
  let s (i : Idx κ) := a '' {x | e x = i}
  have small (i) : #(s i) ≤ κ := mk_image_le.trans ((mk_set_le _).trans size)
  have part (i) : s i ⊆ W := image_subset_iff.mpr fun x _ => early x
  have apart : Apart s := by
    rintro i j ne _ ⟨x,rfl,rfl⟩ _ ⟨y,rfl,rfl⟩
    exact inc x y fun eq => ne (congrArg _ eq)
  obtain ⟨l,h,b,hb⟩ := rel s small part apart k
  let f (x : {x | Meet l (π (a x))}) : Iio b :=
    ⟨e x.val,lt_of_not_ge fun ge => hb (e x.val) ge _ ⟨x.val,rfl,rfl⟩ x.property⟩
  exact ⟨l,h,(mk_le_of_injective (f := f) (fun _ _ eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq)))).trans_lt (mk_predecessors_lt _ _)⟩

theorem Local.small {W A : Set P} (rel : Local π κ W) (cc : ChainCondition (succ κ) P)
    (early : A ⊆ W) (anti : A.Pairwise fun p q => ¬Meet p q) (k : K) :
    ∃ l ≤ k, #{p ∈ A | Meet l (π p)} < κ := by
  have inc : ∀ x y : A, x ≠ y → ¬Meet x.val y.val :=
    fun x y ne => anti x.property y.property (fun h => ne (Subtype.ext h))
  have size := lt_succ_iff.mp (cc A Subtype.val inc)
  obtain ⟨l,h,t⟩ := rel.few size Subtype.val (fun x => early x.property) inc k
  let f (p : {p ∈ A | Meet l (π p)}) : {p : A | Meet l (π p.val)} :=
    ⟨⟨_,p.property.1⟩,p.property.2⟩
  exact ⟨l,h,(mk_le_of_injective (f := f) fun _ _ eq =>
    Subtype.ext (congrArg (fun p => p.val.val) eq)).trans_lt t⟩

/-- The test can be performed separately on prefixes when every
κ-sized set of conditions eventually appears on one of them. -/
theorem relative_of_local {X : Type u} (inf : ℵ₀ ≤ κ) (W : X → Set P)
    (bounded : ∀ A : Set P, #A ≤ κ → ∃ i, A ⊆ W i) (localCC : ∀ i, Local π κ (W i)) :
    Relative π κ := by
  intro s sz sep
  obtain ⟨j,h⟩ := bounded _ (union_bound inf (mk_ord_toType _).le s sz)
  exact localCC j s sz (fun i => (subset_iUnion s i).trans h) sep

end BAOmega2.Preservation

namespace BAOmega2.Diagonal
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
open Preservation
variable {D : Supply κ I K} {L : Labels D G} [WellFoundedLT I] {θ : Cardinal.{u}}

def Series.Test (C : Series D) (L : Labels D G) (i : I) :=
  Local (project L) κ {p | C.At i p}

theorem Series.relative (C : Series D) (large : κ < cof I) (inf : ℵ₀ ≤ κ)
    (h : ∀ i, C.Test L i) : Relative (project L) κ := by
  refine relative_of_local inf (fun i => {p | C.At i p}) ?_ h
  intro A ha
  obtain ⟨i,hi⟩ := Diagonal.early large inf (Cond.val '' A) (mk_image_le.trans ha)
  exact ⟨i,fun _ e => C.early (hi _ (mem_image_of_mem _ e))⟩

theorem Series.preserves (C : Series D) (lt : ℵ_ 1 < κ) (seq : κ ^ ℵ₀ = κ)
    (large : κ < cof I) (cc : ChainCondition (succ κ) K)
    (safe : PosetPreservesRegular K κ) (h : ∀ i, C.Test L i) : PreservesRegular (Alg L) κ :=
  (C.relative large ((aleph0_le_aleph 1).trans lt.le) h).preserves regularCompletionMap
    (chain L lt.le seq cc) safe

end BAOmega2.Diagonal
