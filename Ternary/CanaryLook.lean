import Ternary.CanaryBlocks

/-! Extract one or two actual letters, without choosing their names. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
abbrev Query := Seat → Seat → Seat → Bool

def look (p q : Seat) (f : Query) :=
  let xs := shortlist p q
  xs.all fun x => xs.all fun y =>
    !compatible p q x y || f x y (tail p q x y)

variable {f : Query}

theorem Meet.checked (h : Meet p q x y z)
    (a : Real x) (b : Real y) (c : Real z) (u : bill x=46) (v : bill y=46)
    (w : look p q f=true) : f x y z=true := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp w x (h.best a u)) y (h.turn.best b v)
  simpa only [compatible,h.pair,h.recover,h.turn.turn.le,c.good,Bool.and_self,
    Bool.not_true,Bool.false_or] using e

theorem Meet.looked (h : Meet p q x y z)
    (a : Real x) (b : Real y) (c : Real z) (m : paid p q<154) (w : look p q f=true) :
    f x y z=true ∨ f y z x=true ∨ f z x y=true := by
  obtain ⟨_,_⟩ := a.start; obtain ⟨_,_⟩ := b.start; obtain ⟨_,_⟩ := c.start
  have t := h.total; unfold paid at m
  by_cases u : bill x=46
  · by_cases v : bill y=46
    · exact .inl (h.checked a b c u v w)
    exact .inr (.inr (h.turn.turn.checked c a b (by omega) u w))
  exact .inr (.inl (h.turn.checked b c a (by omega) (by omega) w))

def One (f : Seat → Bool) : Query := fun a b c => f a || f b || f c
def Two (f : Seat → Bool) : Query := fun a b _ => f a && f b

def Cut (L : List (Box 5)) (s i j k l : Fin 5) (f : Query) :=
  ∃ (a b c d : Fin 4), Keeps s i a ∧ Keeps s j b ∧ Keeps s k c ∧ Keeps s l d ∧
    Joint.Frame a b c d ∧ ∃ r t w : Z, r≠t ∧
      f (column L s a b c d r) (column L s a b c d t) (column L s a b c d w)=true

theorem find (h : Double L) (fr : Five s i j k l) (e : old L i j k l=p)
    (v : fresh L s i j k l=q) (m : paid p q<154) (t : look p q f=true) :
    Cut L s i j k l f := by
  obtain ⟨d,a,b,c,dl,ai,bj,ck,ad,ab,ac,db,dc,bc,_⟩ := Zinc.remaining (focus fr)
  have u := Zinc.frame_intro ab ac ad bc db.symm dc.symm
  have z (w : Z) := real (restrict_double h s w) u
  have jn := observed L fr ai bj ck dl
  rw [e,v] at jn
  refine ⟨a,b,c,d,ai,bj,ck,dl,u,?_⟩
  rcases jn.looked (z 0) (z 1) (z 2) m t with g|g|g
  · exact ⟨0,1,2,by decide,g⟩
  · exact ⟨1,2,0,by decide,g⟩
  exact ⟨2,0,1,by decide,g⟩

def Seen (L : List (Box 5)) (s i j k l : Fin 5) (f : Seat → Bool) :=
  ∃ (a b c d : Fin 4), Keeps s i a ∧ Keeps s j b ∧ Keeps s k c ∧ Keeps s l d ∧
    Joint.Frame a b c d ∧ ∃ r : Z, f (column L s a b c d r)=true

theorem Cut.one {g : Seat → Bool} (v : Cut L s i j k l (One g)) :
    Seen L s i j k l g := by
  obtain ⟨a,b,c,d,ai,bj,ck,dl,u,r,t,w,_,h⟩ := v
  refine ⟨a,b,c,d,ai,bj,ck,dl,u,?_⟩
  simp only [One,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact ⟨r,h⟩
  · exact ⟨t,h⟩
  exact ⟨w,h⟩

end Ternary.Canary
