import Ternary.ChukarSeparate

/-! Two outer pivots force distinct stops of the middle triangle. -/
namespace Ternary.Chukar
open Lower Chart
set_option maxHeartbeats 4060000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem reverse_stop (v : Stop a b c k) : Stop c b a k := by
  rintro ⟨i,p,q,r⟩
  exact v ⟨i,r,q,p⟩

theorem swap_stop (v : Stop a b c k) : Stop a c b k := by
  rintro ⟨i,p,q,r⟩
  exact v ⟨i,p,r,q⟩

theorem two (h : CometCore.Twice L) (v : Pivot L x a b p) (w : Pivot L x c b r)
    (t : Mark b c x) (t' : Mark b a x) (f : Can a c)
    (l : Mark p s x) (m : s∈L) (a0 : a∈L) (c0 : c∈L)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ap : a≠p) (bp : b≠p)
    (cp : c≠p) (ar : a≠r) (as' : a≠s) (bs : b≠s) (cs : c≠s) :
    DoubleStop a b c := by
  obtain ⟨k,v⟩ := v
  obtain ⟨j,w⟩ := w
  have b1 := v.stop t f c0 ac bc (Ne.symm cp)
  have f' : Can c a := let ⟨z,e⟩ := f; ⟨z,mark_rev e⟩
  have b2 := w.stop t' f' a0 (Ne.symm ac) (Ne.symm ab) (Ne.symm ar)
  refine ⟨k,j,?_,b1,reverse_stop b2⟩
  rintro rfl
  exact separate h v w b1 l m ap bp cp as' bs cs

theorem rotate (v : DoubleStop a b c) : DoubleStop b a c :=
  let ⟨i,j,e,r,s⟩ := v
  ⟨i,j,e,Greenlet.stop_flip r,Greenlet.stop_flip s⟩

theorem reflect (v : DoubleStop a b c) : DoubleStop a c b :=
  let ⟨i,j,e,r,s⟩ := v
  ⟨i,j,e,swap_stop r,swap_stop s⟩

end Ternary.Chukar
