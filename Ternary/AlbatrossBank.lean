import Ternary.AlbatrossCatalog

/-! Conserve the four line and six pair counts at all three letters. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Spruce (Rib)

def Join (p q a b c : Ten) : Prop :=
  Rib p.a q.a a.a b.a c.a ∧
  Rib p.b q.b a.b b.b c.b ∧
  Rib p.c q.c a.c b.c c.c ∧
  Rib p.d q.d a.d b.d c.d ∧
  Rib p.e q.e a.e b.e c.e ∧
  Rib p.f q.f a.f b.f c.f ∧
  Rib p.g q.g a.g b.g c.g ∧
  Rib p.h q.h a.h b.h c.h ∧
  Rib p.i q.i a.i b.i c.i ∧
  Rib p.j q.j a.j b.j c.j

def bound (p q a : Ten) :=
  decide (a.a≤p.a+q.a) &&
  decide (a.b≤p.b+q.b) &&
  decide (a.c≤p.c+q.c) &&
  decide (a.d≤p.d+q.d) &&
  decide (a.e≤p.e+q.e) &&
  decide (a.f≤p.f+q.f) &&
  decide (a.g≤p.g+q.g) &&
  decide (a.h≤p.h+q.h) &&
  decide (a.i≤p.i+q.i) &&
  decide (a.j≤p.j+q.j)

def totalOK (p q a b : Ten) :=
  decide (a.a+b.a≤p.a+2*q.a) &&
  decide (a.b+b.b≤p.b+2*q.b) &&
  decide (a.c+b.c≤p.c+2*q.c) &&
  decide (a.d+b.d≤p.d+2*q.d) &&
  decide (a.e+b.e≤p.e+2*q.e) &&
  decide (a.f+b.f≤p.f+2*q.f) &&
  decide (a.g+b.g≤p.g+2*q.g) &&
  decide (a.h+b.h≤p.h+2*q.h) &&
  decide (a.i+b.i≤p.i+2*q.i) &&
  decide (a.j+b.j≤p.j+2*q.j)

def rest (p q a b : Ten) : Ten :=
  ⟨p.a+2*q.a-a.a-b.a,
   p.b+2*q.b-a.b-b.b,
   p.c+2*q.c-a.c-b.c,
   p.d+2*q.d-a.d-b.d,
   p.e+2*q.e-a.e-b.e,
   p.f+2*q.f-a.f-b.f,
   p.g+2*q.g-a.g-b.g,
   p.h+2*q.h-a.h-b.h,
   p.i+2*q.i-a.i-b.i,
   p.j+2*q.j-a.j-b.j⟩

def light (x : Ten) := fits x && (decide (price x≠46) || extra x)

structure Honest (a : Ten) : Prop where
  at_least : price a=46 ∨ 54≤price a
  minimal : price a=46 → a∈catalog
  possible : light a=true

theorem honest {A : List (Box 4)} {i j k l : Fin 4}
    (h : Double A) (e : C A 0=0) (fr : Joint.Frame i j k l) :
    Honest (label A i j k l) := by
  refine ⟨low h e fr,listed h e fr,?_⟩
  simp only [light,fit h e fr,force h e fr,Bool.or_true,Bool.and_self]

variable {p q a b c : Ten}

theorem Join.total (h : Join p q a b c) :
    price a+price b+price c=price p+2*price q := by
  unfold Join Rib at h
  unfold price card1 card2
  omega

theorem Join.turn (h : Join p q a b c) : Join p q b c a := by
  unfold Join Rib at *
  omega

theorem Join.le (h : Join p q a b c) : bound p q a=true := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq]
  unfold Join Rib at h
  omega

theorem Join.pair (h : Join p q a b c) : totalOK p q a b=true := by
  simp only [totalOK,Bool.and_eq_true,decide_eq_true_eq]
  unfold Join Rib at h
  omega

theorem recover_one {p q a b c : Nat} (h : Rib p q a b c) : p+2*q-a-b=c := by
  unfold Rib at h; omega

theorem Join.recover (h : Join p q a b c) : rest p q a b=c := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  unfold rest
  rw [recover_one h0,recover_one h1,recover_one h2,recover_one h3,recover_one h4,
    recover_one h5,recover_one h6,recover_one h7,recover_one h8,recover_one h9]

end Ternary.Albatross
