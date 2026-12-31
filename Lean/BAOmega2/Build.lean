module

public import BAOmega2.Combined

@[expose] public section

/-! # Recursive choice of the finite-support iteration -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Combined
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean Relative
variable {P I E : Type u} [Preorder P] [LinearOrder I]
open Iteration (product_le plus_one finite_size Edge Place Slot Length edge_size slot_size place_size pack unpack coincide col before col_mono before_mono col_empty col_finite)
open Internal
variable {κ : Cardinal.{u}}

section
variable {F : System P I (Edge κ)} {i : I} {B : Type u} [CompleteBooleanAlgebra B] {b : B}

/-- The largest region on which the proposed pair consists of dense orders. -/
def usable (a : Slot κ → B) :=
  ⨆ b : {b : B // b ≤ a none ∧ ∀ d, Full b (unpack a d)}, b.val

theorem usable_max {a : Slot κ → B} (l : b ≤ a none) (h : ∀ d, Full b (unpack a d)) :
    b ≤ usable a := le_iSup_of_le ⟨b,l,h⟩ le_rfl

theorem usable_full (a : Slot κ → B) (d : Bool) : Full (usable a) (unpack a d) := by
  constructor
  · exact fun x y ne => iSup_le fun b => (b.property.2 d).diff x y ne
  · exact fun x => iSup_le fun b => (b.property.2 d).left x
  · exact fun x => iSup_le fun b => (b.property.2 d).right x
  intro x y t
  unfold usable
  rw [iSup_inf_eq]
  exact iSup_le fun b => (b.property.2 d).large x y t

def Answered (F : System P I (Edge κ)) (i : I) (a : Slot κ → Prev F i) :=
  Nonempty (Match (embed F i (usable a))
    (liftRows (embed F i) (unpack a false)) (liftRows (embed F i) (unpack a true)))
end

def coin (c : Bool ↪ E) : Rule P I E where
  run _ _ m := ∃ d, m ⊆ {c d}
  empty _ _ := ⟨false,empty_subset _⟩
  mono _ _ h := h

section
variable {F : System P I E} {i : I} {c : Bool ↪ E} {cl : IsCountablyClosed P}

theorem coin_works (cc : (over F (Iio i) cl).CC) (c : Bool ↪ E) :
    Works cl F i (coin c) := by
  intro X q m w R big few le _ run
  let π := baseProj F (Iio i)
  let v := Base.restrict π cl q w
  have a : (over F (Iio i) cl).Big v := Base.restrict_big π cl q w le big
  obtain ⟨d,h⟩ := a.pick (fun d j => m j ⊆ {c d}) (fun j _ => run j)
  obtain ⟨x,y,e,k⟩ := cc.overlap h ((Base.restrict_few π cl q w le few).mono Base.part_le)
  obtain ⟨f,l⟩ := Base.part_pos (ne_bot_of_le_ne_bot k inf_le_left)
  obtain ⟨g,u⟩ := Base.part_pos (ne_bot_of_le_ne_bot k inf_le_right)
  obtain ⟨p,r,t⟩ := valB.inf_ne_bot_iff.mp (show valB (q x) ⊓ valB (q y) ≠ ⊥ from
    ne_bot_of_le_ne_bot k (inf_le_inf (Base.part_le x |>.trans inf_le_right)
      (Base.part_le y |>.trans inf_le_right)))
  exact ⟨x,y,e,p,r,t,d,union_subset f g⟩

theorem flip_coin (h : F i = coin c) (p : All F) (fresh : i ∉ Prod.fst '' p.val) (d : Bool) :
    ∃ q ≤ p, q.val = insert (i,c d) p.val := by
  have at_i : col {(i,c d)} i = {c d} := by ext; simp [col]
  have other (j : I) (ne : j ≠ i) : col {(i,c d)} j = ∅ := by ext; simp [col,ne]
  have valid : Valid F p.base {(i,c d)} := by
    intro j
    by_cases e : j = i
    · subst j
      rw [at_i,h]
      exact ⟨d,Subset.rfl⟩
    rw [other j e]
    exact (F j).empty _ _
  let r : All F := ⟨p.base,_,finite_singleton _,fun _ _ => trivial,valid⟩
  have agree (j : I) : col r.val j ⊆ col p.val j ∨ col p.val j ⊆ col r.val j := by
    by_cases e : j = i
    · subst j
      exact Or.inr ((col_empty fresh).le.trans (empty_subset _))
    exact Or.inl ((other j e).le.trans (empty_subset _))
  exact ⟨r.join p le_rfl le_rfl agree,⟨le_rfl,subset_union_right⟩,by change {(i,c d)} ∪ p.val = _; rw [singleton_union]⟩

def heads (F : System P I E) (i : I) (c : Bool ↪ E) :=
  event (valB (P := All F)) (fun p => (i,c true) ∈ p.val)

theorem tails (h : F i = coin c) (p : All F) (hp : (i,c false) ∈ p.val) :
    valB p ≤ (heads F i c)ᶜ := by
  let R (q : All F) := (i,c false) ∈ q.val
  refine (event_of valB (A := R) hp).trans (le_compl_iff_disjoint_right.mpr ?_)
  apply disjoint_iff_inf_le.mpr
  refine (event_disjoint valB (R := R) (S := fun q => (i,c true) ∈ q.val)
    (fun l x => Cond.subset l x) (fun l x => Cond.subset l x) ?_).le
  intro q a b
  have k := q.ok i
  rw [h] at k
  obtain ⟨d,u⟩ := k
  exact Bool.false_ne_true (c.injective ((show c false = c d from u a).trans
    (show c true = c d from u b).symm))
end

section
variable {F : System P I (Edge κ)}

theorem continuum (coins : Place κ ↪ I) (c : Bool ↪ Edge κ)
    (free : ∀ a, F (coins a) = coin c) : ∃ R : Rows (Alg F) κ, Apart ⊤ R := by
  let R : Rows (Alg F) κ := fun x n => heads F (coins (x,n)) c
  refine ⟨R,fun x y ne => ?_⟩
  by_contra bad
  obtain ⟨p,_,le⟩ := valB.exists_le_le_compl_of_not_le bad
  have : Infinite Digit.{u} := aleph0_le_mk_iff.mp (mk_ord_toType ℵ₀).ge
  have fin (x : Idx κ) : ((fun n => coins (x,n)) ⁻¹' (Prod.fst '' p.val)).Finite :=
    (p.fin.image _).preimage (fun _ _ _ _ h => (Prod.mk.inj (coins.injective h)).2)
  obtain ⟨n,hn⟩ := ((fin x).union (fin y)).exists_notMem
  obtain ⟨q,lq,hq⟩ := flip_coin (free (x,n)) p (fun h => hn (Or.inl h)) false
  have fresh : coins (y,n) ∉ Prod.fst '' q.val := by
    rw [hq,image_insert_eq]
    rintro (h|h)
    · exact ne (Prod.mk.inj (coins.injective h)).1.symm
    exact hn (Or.inr h)
  obtain ⟨r,lr,hr⟩ := flip_coin (free (y,n)) q fresh true
  have l := lr.trans lq
  have a : valB r ≤ (R x n)ᶜ := tails (free (x,n)) r (by rw [hr,hq]; simp)
  have b : valB r ≤ R y n :=
    event_of valB (A := fun p : All F => (coins (y,n),c true) ∈ p.val)
      (by rw [hr]; exact mem_insert _ _)
  have same := coincide (R := R) ((valB.monotone' l).trans le) n
  exact meet_pos (valB.ne_bot r) (bit_transfer (d := true) b (by rw [bihimp_comm]; exact same)) a
    inf_compl_eq_bot
end

theorem install [WellFoundedLT I] (step : I → System P I E → Rule P I E) :
    ∃ F : System P I E, ∀ i, F i = step i (freeze F i) := by
  let aux (i : I) (g : ∀ j : I, j < i → Rule P I E) :=
    step i (fun j => if h : j < i then g j h else blank)
  let F : System P I E := wellFounded_lt.fix (C := fun _ => Rule P I E) aux
  refine ⟨F,fun i => ?_⟩
  conv => lhs; unfold F; rw [WellFounded.fix_eq]
  unfold aux
  congr 1

/-- Both the ground-model schedule and a generic schedule are read at a prefix. -/
abbrev Agenda (P I : Type u) [Preorder P] (κ : Cardinal.{u}) [LinearOrder I] :=
  ∀ i : I, ∀ G : System P I (Edge κ), Slot κ → RegularCompletion (Cond G (Iio i))

variable (cl : IsCountablyClosed P) (coins : Place κ ↪ Length κ) (color : Bool ↪ Edge κ)
  (a : Agenda P (Length κ) κ) (i : Length κ) (G : System P (Length κ) (Edge κ))

def Instruction (A : Rule P (Length κ) (Edge κ)) :=
  (over G (Iio i) cl).CC →
  Works cl G i A ∧ (i ∈ range coins → A = coin color) ∧
    (i ∉ range coins → ∃ T : Round (RegularCompletion (Cond G (Iio i))) (Idx κ),
      A = action T ∧ T.base = usable (a i G) ∧
      T.line = (fun d => ofRows (unpack (a i G) d)) ∧ T.Ready)

variable (hi : κ.IsInaccessible) (H : Over.Prepared κ P)
include hi H

theorem choose_instruction : ∃ A, Instruction cl coins color a i G A := by
  have : Infinite (Idx κ) := Over.infinite hi
  by_cases cc : (over G (Iio i) cl).CC
  · by_cases bit : i ∈ range coins
    · exact ⟨coin color,fun _ => ⟨coin_works cc color,fun _ => rfl,fun ne => (ne bit).elim⟩⟩
    have early : #(Iio i) ≤ κ := lt_succ_iff.mp (mk_predecessors_lt (succ κ) i)
    have bound := coded cc hi.aleph0_lt.le (Compare.sequences hi) early
      (edge_size hi.aleph0_lt.le)
    obtain ⟨T,t,l,am,s⟩ := Round.prepare hi H cc bound (usable (a i G))
      (fun d => ofRows (unpack (a i G) d)) (fun d => rich (usable_full _ d))
    exact ⟨action T,fun _ => ⟨action_works T cl am,fun e => (bit e).elim,fun _ => ⟨T,rfl,t,l,s⟩⟩⟩
  exact ⟨blank,fun h => (cc h).elim⟩

theorem build :
    ∃ F : System P (Length κ) (Edge κ), (over F univ cl).CC ∧
      (∀ v, F (coins v) = coin color) ∧ ∀ i, i ∉ range coins → Answered F i (a i (freeze F i)) := by
  have : Infinite (Idx κ) := Over.infinite hi
  choose step spec using fun j K => choose_instruction cl coins color a j K hi H
  obtain ⟨F,eq⟩ := install step
  have ok (i) : Instruction cl coins color a i (freeze F i) (F i) := eq i ▸ spec i (freeze F i)
  have good (i) : Good cl F i := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact (ok i (past_chain cl ih)).1
  have run (i) := ok i (past_chain cl (fun j _ => good j))
  refine ⟨F,all_chain cl good,fun v => (run _).2.1 (mem_range_self v),fun i h => ?_⟩
  obtain ⟨T,act,b,l,s⟩ := (run i).2.2 h
  unfold Answered
  rw [← b]
  exact matched act s (fun d => by rw [l,b]; exact rich (usable_full _ d))
    (by rw [l]) (by rw [l])

end BAOmega2.Combined
