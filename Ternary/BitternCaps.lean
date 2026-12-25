import Ternary.BitternOrder

/-! The matching test limits the number of triples omitting any given axis. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (honest Join actual outside inside price focus second_frame card1 card2)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
def cap0 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.a+p.b+p.c+p.d)-15

def cap1 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.a+p.e+p.f+p.g)-15

def cap2 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.b+p.e+p.h+p.i)-15

def cap3 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.c+p.f+p.h+p.j)-15

def cap4 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.d+p.g+p.i+p.j)-15

theorem bounds {p q : Ten} {t : Nat} (m : Spruce.mass q=t) (h : allRows p q=true) :
  q.g+q.h+q.i+q.j≤cap0 p t ∧
  q.d+q.e+q.f+q.j≤cap1 p t ∧
  q.b+q.c+q.f+q.i≤cap2 p t ∧
  q.a+q.c+q.e+q.h≤cap3 p t ∧
  q.a+q.b+q.d+q.g≤cap4 p t := by
  simp only [allRows,pay0,pay1,pay2,pay3,pay4,gate,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨z,_⟩,⟨a,_⟩⟩,⟨b,_⟩⟩,⟨c,_⟩⟩,⟨d,_⟩⟩ := h
  replace a := of_decide_eq_true a
  replace b := of_decide_eq_true b
  replace c := of_decide_eq_true c
  replace d := of_decide_eq_true d
  replace z := of_decide_eq_true z
  simp only [price,card1,card2] at a b c d z
  unfold Spruce.mass at m
  refine ⟨?_,?_,?_,?_,?_⟩
  · clear b c d z
    unfold cap0 Spruce.mass; omega
  · clear a c d z
    unfold cap1 Spruce.mass; omega
  · clear a b d z
    unfold cap2 Spruce.mass; omega
  · clear a b c z
    unfold cap3 Spruce.mass; omega
  · clear a b c d
    unfold cap4 Spruce.mass; omega

end Ternary.Bittern
