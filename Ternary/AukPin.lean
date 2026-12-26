import Ternary.AukRectangle

/-! A shared omission forces a full line in the base section. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {F : Map3} {x y z a b c : Ink}

theorem Book.profile (h : Book F)
    (fx : ∀ i, F i y z=1) (fy : ∀ j, F x j z=1) (fz : ∀ k, F x y k=1)
    (ha : F a y c=0) (hb : F x b c=0) :
    (∀ j, F a j c=0) ∧ (∀ i, F i b c=0) ∧
    miss (pageZ F c) a b=2 ∧ c≠z ∧
    ∀ t, t≠c → area (pageZ F t)=8 ∧ miss (pageZ F t) a b=1 := by
  have ex : area (pageY F y)=8 :=
    (h.middle y).full_corner (x:=x) (y:=z)
      (by simp [horiz,pageY,sum3,fz]) (by simp [vert,pageY,sum3,fx])
  have ey : area (pageX F x)=8 :=
    (h.side x).full_corner (x:=y) (y:=z)
      (by simp [horiz,pageX,sum3,fz]) (by simp [vert,pageX,sum3,fy])
  have ez : area (pageZ F z)=8 :=
    (h.top z).full_corner (x:=x) (y:=y)
      (by simp [horiz,pageZ,sum3,fy]) (by simp [vert,pageZ,sum3,fx])
  have ne : c ≠ z := by intro e; subst c; have := fx a; omega
  obtain ⟨t,tc,tz⟩ := last_ink ne
  have et : area (pageZ F t)=8 :=
    (h.top t).full_corner (x:=x) (y:=y)
      ((h.side x).another ey (a:=b) (b:=c) hb t tc)
      ((h.middle y).another ex (a:=a) (b:=c) ha t tc)
  obtain ⟨ra,rb,rm⟩ := (h.top c).rectangle (x:=x) (y:=y) (a:=a) (b:=b) (fz c) ha hb
  refine ⟨ra,rb,rm,ne,?_⟩
  have lc := h.link a b c
  rw [shuffled _ ne tz (Ne.symm tc)] at lc
  have ht := (h.top t).near et a b
  have hu := (h.top z).near ez a b
  intro r hr
  by_cases he : r=z
  · subst r; exact ⟨ez,by omega⟩
  have huq : ∀ c z t r : Ink, c≠z → t≠c → t≠z → r≠c → r≠z → r=t := by decide
  have he' := huq c z t r ne tc tz hr he
  subst r
  exact ⟨et,by omega⟩

theorem Book.pin (h : Book F)
    (fx : ∀ i, F i y z=1) (fy : ∀ j, F x j z=1) (fz : ∀ k, F x y k=1)
    (ha : F a y c=0) (hb : F x b c=0) :
    (∀ j, F a j c=0) ∧ (∀ i, F i b c=0) ∧
    ((∀ j, F a j z=1) ∨ (∀ i, F i b z=1)) := by
  obtain ⟨ra,rb,_,ne,g⟩ := h.profile fx fy fz ha hb
  obtain ⟨ez,hm⟩ := g z (Ne.symm ne)
  refine ⟨ra,rb,?_⟩
  rcases ((h.top z).near ez a b).2.2.2.2 hm with e|e
  · exact .inl ((h.top z).largeH e)
  · exact .inr ((h.top z).largeV e)

theorem Book.has_gap (h : Book F) (fx : ∀ i, F i y z=1) (fz : ∀ k, F x y k=1) :
    ∃ c, c≠z ∧ ∃ a, F a y c=0 := by
  have ex : area (pageY F y)=8 :=
    (h.middle y).full_corner (x:=x) (y:=z)
      (by simp [horiz,pageY,sum3,fz]) (by simp [vert,pageY,sum3,fx])
  obtain ⟨c,a,hc⟩ := (h.middle y).vacant ex
  change F a y c=0 at hc
  exact ⟨c,by intro e; subst c; have := fx a; omega,a,hc⟩

end Ternary.Auk
