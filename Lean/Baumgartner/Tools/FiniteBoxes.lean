/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.Inside

/-!
# Rectangles in the model

The first lemma uses just the successor step at a limit ordinal. All finite
inductions below take place in the model's own omega.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

variable (h : ZFC E)
include h

theorem adjoining (S p : M) : ∃ Y, ∀ x, E x Y ↔ E x S ∨ x = p := by
  obtain ⟨U,u⟩ := h.single p
  obtain ⟨T,t⟩ := h.pairing S U
  obtain ⟨Y,y⟩ := h.union T
  refine ⟨Y,fun x ↦ (y x).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,v⟩
    rcases (t z).mp hz with rfl|rfl
    exacts [.inl v,.inr ((u _).mp v)]
  · rintro (hx|hx)
    exacts [⟨S,(t _).mpr (.inl rfl),hx⟩,⟨U,(t _).mpr (.inr rfl),(u _).mpr hx⟩]

theorem below_add {w S p Y : M} (hw : IsLimit E w) (s : Below E w S)
    (y : ∀ x, E x Y ↔ E x S ∨ x = p) : Below E w Y := by
  obtain ⟨a,ha,f,hf,fi⟩ := s
  obtain ⟨a',aa⟩ := succ_exists h a
  refine ⟨a',limit_succ h hw ha aa,injects_of h
    (G := fun _ E f p a x z ↦ Rel E f x z ∨ (x = p ∧ z = a ∧ ¬ ∃ b, Rel E f x b))
    (by define) f p a Y a' ?_ ?_ ?_⟩
  · intro x hx
    by_cases r : ∃ b, Rel E f x b
    · obtain ⟨b,hb⟩ := r
      exact ⟨b,(aa b).mpr (.inl (fun_dom h hf hb).2),.inl hb⟩
    have xp := ((y x).mp hx).resolve_left fun l ↦ r (hf.2 x l).exists
    exact ⟨a,(aa _).mpr (.inr rfl),.inr ⟨xp,rfl,r⟩⟩
  · rintro x z z' _ (k|⟨_,l,n⟩) (k'|⟨_,l',n'⟩)
    exacts [fun_unique h hf k k', (n' ⟨_,k⟩).elim, (n ⟨_,k'⟩).elim, l.trans l'.symm]
  · rintro x x' z _ _ _ (k|⟨v,l,_⟩) (k'|⟨v',l',_⟩)
    · exact fi _ _ _ k k'
    · exact (irrefl h a (l' ▸ (fun_dom h hf k).2)).elim
    · exact (irrefl h a (l ▸ (fun_dom h hf k').2)).elim
    · exact v.trans v'.symm

theorem finite_row {w S : M} (hw : IsOmega E w) (s : Below E w S) (b : M) :
    ∀ c, E c w → ∃ Y, Below E w Y ∧ Sub E S Y ∧
      ∀ x p, E x c → IsPair E p x b → E p Y := by
  refine ind h (P := fun _ E w S b c ↦ ∃ Y, Below E w Y ∧ Sub E S Y ∧
    ∀ x p, E x c → IsPair E p x b → E p Y) (by define) w S b hw.1.1 ?_
  intro c hc ih
  by_cases ne : ∃ x, E x c
  · obtain ⟨z,hz,step⟩ := pred h (ord_mem hw.1.1 hc) ne (hw.2 _ hc)
    obtain ⟨Y,bY,sub,fill⟩ := ih z hz
    obtain ⟨q,hq⟩ := h.pair z b
    obtain ⟨Z,hZ⟩ := adjoining h Y q
    refine ⟨Z,below_add h hw.1 bY hZ,fun x hx ↦ (hZ _).mpr (.inl (sub _ hx)),?_⟩
    intro x p hx hp
    apply (hZ _).mpr
    rcases (step _).mp hx with g | rfl
    exacts [.inl (fill x p g hp),.inr (pair_unique h hp hq)]
  exact ⟨S,s,fun _ k ↦ k,fun _ _ k ↦ (ne ⟨_,k⟩).elim⟩

theorem finite_rectangle {w a : M} (hw : IsOmega E w) (ha : E a w) :
    ∀ b, E b w → ∃ Y, Below E w Y ∧
      ∀ x y p, E x a → E y b → IsPair E p x y → E p Y := by
  refine ind h (P := fun _ E w a _ b ↦ ∃ Y, Below E w Y ∧
    ∀ x y p, E x a → E y b → IsPair E p x y → E p Y) (by define) w a a hw.1.1 ?_
  intro b hb ih
  by_cases ne : ∃ x, E x b
  · obtain ⟨z,hz,step⟩ := pred h (ord_mem hw.1.1 hb) ne (hw.2 _ hb)
    obtain ⟨S,s,fill⟩ := ih z hz
    obtain ⟨Y,small,sub,last⟩ := finite_row h hw s z a ha
    refine ⟨Y,small,?_⟩
    intro x y p hx hy hp
    rcases (step _).mp hy with g|rfl
    exacts [sub _ (fill _ _ _ hx g hp),last x p hx hp]
  obtain ⟨e, he, _⟩ := empty_in h hw.1.1 hw.1.2.1
  exact ⟨e,⟨e,he,sub_inj h fun _ g ↦ g⟩,fun _ _ _ _ k ↦ (ne ⟨_,k⟩).elim⟩

theorem finite_grid {w a X : M} (hw : IsOmega E w) (ha : E a w) (g : Grid E a a X) :
    Below E w X := by
  obtain ⟨Y,⟨n,hn,inj⟩,cover⟩ := finite_rectangle h hw ha a ha
  refine ⟨n,hn,injects_mono h (fun p hp ↦ ?_) inj⟩
  obtain ⟨x,y,hx,hy,pair⟩ := (g p).mp hp
  exact cover _ _ _ hx hy pair

end Specker
