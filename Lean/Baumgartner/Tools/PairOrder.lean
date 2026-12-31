/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.FiniteBoxes

/-!
# The square of an infinite cardinal

Well order the pairs lexicographically by their maximum and then by the two
coordinates. The project already proves the existence of heights in an
arbitrary internal well order. We need only verify the initial segment bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

def Triple (E : M → M → Prop) (p i x y : M) : Prop :=
  IsPair E p x y ∧ (i = x ∨ i = y) ∧ (x = i ∨ E x i) ∧ (y = i ∨ E y i)

theorem d_Triple {n : ℕ} (i0 i1 i2 i3 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Triple E (v i0) (v i1) (v i2) (v i3)) := by
  unfold Triple
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Triple _ _ _ _)

def Earlier (E : M → M → Prop) (p q : M) : Prop :=
  ∃ i x y j s t, Triple E p i x y ∧ Triple E q j s t ∧
    (E i j ∨ (i = j ∧ (E x s ∨ (x = s ∧ E y t))))

theorem d_Earlier {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Earlier E (v i0) (v i1)) := by
  unfold Earlier
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Earlier _ _)

variable (h : ZFC E)
include h

theorem sub_of_not_gt {a b : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b)
    (n : ¬ E b a) : Sub E a b := by
  rcases ord_total h ha hb with lt | rfl | gt
  · exact fun _ k ↦ hb.trans k lt
  · exact fun _ k ↦ k
  · exact (n gt).elim

theorem unique_triple {p i x y j s t : M} (a : Triple E p i x y) (b : Triple E p j s t) :
    i = j ∧ x = s ∧ y = t := by
  obtain ⟨rfl,rfl⟩ := h.inj a.1 b.1
  have ij : i = j ∨ E i j := a.2.1.elim (fun e ↦ e.symm ▸ b.2.2.1) fun e ↦ e.symm ▸ b.2.2.2
  have ji : j = i ∨ E j i := b.2.1.elim (fun e ↦ e.symm ▸ a.2.2.1) fun e ↦ e.symm ▸ a.2.2.2
  exact ⟨ij.resolve_right (fun m ↦ (ji.elim (fun e ↦ irrefl h _ (e ▸ m)) (h.asymm m))),rfl,rfl⟩

theorem triples {X k : M} (hk : IsOrdinal E k) (g : Grid E k k X) {p : M} (hp : E p X) :
    ∃ i x y, E i k ∧ E x k ∧ E y k ∧ Triple E p i x y := by
  obtain ⟨x,y,hx,hy,hp⟩ := (g p).mp hp
  rcases ord_linear h hk x y hx hy with c | rfl | c
  · exact ⟨y,x,y,hy,hx,hy,hp,.inr rfl,.inr c,.inl rfl⟩
  · exact ⟨x,x,x,hx,hx,hx,hp,.inl rfl,.inl rfl,.inl rfl⟩
  · exact ⟨x,x,y,hx,hx,hy,hp,.inl rfl,.inl rfl,.inr c⟩

theorem earlier_iff {p q i x y j s t : M} (a : Triple E p i x y) (b : Triple E q j s t) :
    Earlier E p q ↔ (E i j ∨ (i = j ∧ (E x s ∨ (x = s ∧ E y t)))) := by
  refine ⟨?_, fun k ↦ ⟨i,x,y,j,s,t,a,b,k⟩⟩
  rintro ⟨i',x',y',j',s',t',c,d,r⟩
  obtain ⟨rfl,rfl,rfl⟩ := unique_triple h a c
  obtain ⟨rfl,rfl,rfl⟩ := unique_triple h b d
  exact r

theorem least_pair {X k S : M} (hk : IsOrdinal E k) (g : Grid E k k X) (ne : ∃ x, E x S)
    (sub : Sub E S X) : ∃ q, E q S ∧ ∀ p, E p S → ¬ Earlier E p q := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨i,x,y,hi,hx,hy,t⟩ := triples h hk g (sub _ hp)
  obtain ⟨a,_,⟨q,u,v,hq,s⟩,m⟩ :=
    exists_min h (P := fun _ E S _ _ a ↦ ∃ q u v, E q S ∧ Triple E q a u v) (by define)
      S S S k ⟨i,hi,p,x,y,hp,t⟩
  obtain ⟨r,w,z,_,hu,_,s'⟩ := triples h hk g (sub _ hq)
  obtain ⟨rfl,rfl,rfl⟩ := unique_triple h s s'
  obtain ⟨b,_,⟨l,v',hl,t'⟩,n⟩ :=
    exists_min h (P := fun _ E S a _ b ↦ ∃ q v, E q S ∧ Triple E q a b v) (by define)
      S a S k ⟨u,hu,q,v,hq,s⟩
  obtain ⟨r,w,z,_,_,hv,s'⟩ := triples h hk g (sub _ hl)
  obtain ⟨rfl,rfl,rfl⟩ := unique_triple h t' s'
  obtain ⟨c,_,⟨q,hq,u⟩,o⟩ :=
    exists_min h (P := fun _ E S a b c ↦ ∃ q, E q S ∧ Triple E q a b c) (by define)
      S a b k ⟨v',hv,l,hl,t'⟩
  refine ⟨q,hq,?_⟩
  intro p hp pq
  obtain ⟨i,x,y,hi,hx,hy,t⟩ := triples h hk g (sub _ hp)
  rcases (earlier_iff h t u).mp pq with e|⟨rfl,e|⟨rfl,e⟩⟩
  · exact m _ e hi ⟨p,x,y,hp,t⟩
  · exact n _ e hx ⟨p,y,hp,t⟩
  · exact o _ e hy ⟨p,hp,t⟩

theorem pairs_tree {X k : M} (hk : IsOrdinal E k) (g : Grid E k k X) :
    ∃ R, IsTree E X R ∧
      (∀ p q, Rel E R p q ↔ E p X ∧ E q X ∧ Earlier E p q) ∧
      ∀ p q, E p X → E q X → Rel E R p q ∨ p = q ∨ Rel E R q p := by
  obtain ⟨R,_,r⟩ := exists_graph h (G := fun _ E _ _ _ p q ↦ Earlier E p q)
    (by define) X X X X X
  have lin : ∀ p q, E p X → E q X → Rel E R p q ∨ p = q ∨ Rel E R q p := by
    intro p q hp hq
    obtain ⟨i,x,y,hi,hx,hy,a⟩ := triples h hk g hp
    obtain ⟨j,s,t,hj,hs,ht,b⟩ := triples h hk g hq
    rw [r p q,r q p,earlier_iff h a b,earlier_iff h b a]
    rcases ord_linear h hk _ _ hi hj with e|rfl|e
    · exact .inl ⟨hp,hq,.inl e⟩
    · rcases ord_linear h hk _ _ hx hs with e|rfl|e
      · exact .inl ⟨hp,hq,.inr ⟨rfl,.inl e⟩⟩
      · rcases ord_linear h hk _ _ hy ht with e|rfl|e
        · exact .inl ⟨hp,hq,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩
        · exact .inr (.inl (pair_unique h a.1 b.1))
        · exact .inr (.inr ⟨hq,hp,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩)
      · exact .inr (.inr ⟨hq,hp,.inr ⟨rfl,.inl e⟩⟩)
    · exact .inr (.inr ⟨hq,hp,.inl e⟩)
  refine ⟨R,⟨?_,?_,fun _ p q _ hp hq _ _ ↦ lin _ _ hp hq,?_⟩,r,lin⟩
  · intro p hp pp
    obtain ⟨i,x,y,_,_,_,a⟩ := triples h hk g hp
    rcases (earlier_iff h a a).mp ((r _ _).mp pp).2.2 with e | ⟨_,e|⟨_,e⟩⟩
    all_goals exact irrefl h _ e
  · intro p q l hp hq hl e f
    obtain ⟨i,x,y,_,_,_,a⟩ := triples h hk g hp
    obtain ⟨j,s,t,_,_,_,b⟩ := triples h hk g hq
    obtain ⟨d,u,v,hd,hu,hv,c⟩ := triples h hk g hl
    have eq := (earlier_iff h a b).mp ((r _ _).mp e).2.2
    have fl := (earlier_iff h b c).mp ((r _ _).mp f).2.2
    refine (r _ _).mpr ⟨hp,hl,(earlier_iff h a c).mpr ?_⟩
    rcases eq with e|⟨e,g⟩ <;> rcases fl with f|⟨f,l⟩
    · exact .inl ((hk.mem hd).trans e f)
    · exact .inl (f ▸ e)
    · exact .inl (e.symm ▸ f)
    refine .inr ⟨e.trans f,?_⟩
    rcases g with a|⟨a,b⟩ <;> rcases l with c|⟨c,d⟩
    · exact .inl ((hk.mem hu).trans a c)
    · exact .inl (c ▸ a)
    · exact .inl (a.symm ▸ c)
    exact .inr ⟨a.trans c,(hk.mem hv).trans b d⟩
  · intro p S _ ne sub
    obtain ⟨x,hx,least⟩ := least_pair h hk g ne fun z hz ↦ (sub z hz).1
    exact ⟨x,hx,fun y hy yx ↦ least _ hy ((r _ _).mp yx).2.2⟩

end Specker
