import Ternary.RailbirdTest

/-! The low bit has even sum on each four-cut line. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem trace_sum (L : List (Box (d+1))) (w : Window d) :
    total L (vol (d:=d+1) (none,w))=total L (vol (d:=d+1) (some 0,w))+
      total L (vol (d:=d+1) (some 1,w))+total L (vol (d:=d+1) (some 2,w)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have q : overlap none b.1=overlap (some 0) b.1+
        overlap (some 1) b.1+overlap (some 2) b.1 := rfl
    have y (u) : vol (d:=d+1) (u,w) b=overlap u b.1*vol w b.2 := rfl
    simp only [total_cons,y,q,ih,Nat.add_mul]
    omega

def firstBit (A : List (Box d)) : Signal d := sheet A low

theorem low_child (L : List (Box (d+1))) (u) :
    cut (firstBit L) u=firstBit (crop u L) := by
  funext w
  change total L (vol (d:=d+1) (u,w))%2=total (crop u L) (vol w)%2
  rw [crop_total];omega

theorem digit (A : List (Box d)) (w) : firstBit A w≤1 := by unfold firstBit sheet low;omega

theorem sum_even (L : List (Box (d+1))) (w : Window d) :
    Greylag.four (fun u => cut (firstBit L) u w)%2=0 := by
  have e := trace_sum L w
  simp only [Greylag.four,cut_def,firstBit,sheet,low]
  omega

end Ternary.Curassow
