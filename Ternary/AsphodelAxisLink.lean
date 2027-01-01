import Ternary.AsphodelAxisCommon

/-! The two selected columns at the certified source. -/
namespace Ternary.AsphodelAxis
open Cycle Lift
set_option maxHeartbeats 16210000
set_option maxRecDepth 16216

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
open AsphodelPair
/-- A single row serving two columns at a common destination. -/
structure LinkTwo (L : List (Box d)) (R : Nat) (z : Window d) (t : Ink) (i j k : Fin d) : Prop where
  first : Ray L (child z k t) z i k
  second : Ray L (child z k t) z j k
  good : blemish L i j (child z k t)=0
  line : latch L R k z=1
  left : slot L R (child z k t) i=1
  right : slot L R (child z k t) j=1

theorem link_at (p : Ray L v z i k) (r : Ray L v z j k) (g : blemish L i j v=0)
    (a : latch L R k v=1) (b : slot L R v i=1) (c : slot L R v j=1)
    (x : axis v k=some t) : LinkTwo L R z t i j k := by
  obtain ⟨u,w,_,_,rfl⟩ := p.step
  have e : child (child v k w) k t=v := by rw [child,child,put_twice,←x,put_back]
  constructor
  · rw [e]; exact p
  · rw [e]; exact r
  · rw [e]; exact g
  · rw [child,unchanged]; exact a
  · rw [e]; exact b
  · rw [e]; exact c

end Ternary.AsphodelAxis
