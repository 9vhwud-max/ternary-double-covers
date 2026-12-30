import Ternary.HelmetbirdLedger

/-! Joining unrelated continuation lists by a single fork. -/
namespace Ternary.Helmetbird
open Cycle Lift
set_option maxHeartbeats 6380000
set_option maxRecDepth 6386

open Reedtail Greyshrike
variable {d t : Nat}

private theorem forks {a b p q e f l r m s u v x y : Nat}
    (ba : a+2*b=p+q) (le : a+b=p+e) (ri : a+b=q+f)
    (left : s+2*m=l+2*x) (right : u+2*v=r+2*y) :
    p*(s*r)+q*(l*u) + 2*((p*(m*r)+q*(l*v))+(e*(x*r)+f*(l*y))) =
    a*(l*r)+2*(b*(l*r)+((a+b)*(x*r)+(a+b)*(l*y))) := by
  have w1 := congrArg (fun z => z*(l*r)) ba
  have w2 := congrArg (fun z => z*(x*r)) le
  have w3 := congrArg (fun z => z*(l*y)) ri
  have w4 := congrArg (fun z => p*(z*r)) left
  have w5 := congrArg (fun z => q*(l*z)) right
  grind

theorem joined {a b : Box t} {l r : Box d} {X Y : List (Box d)} {i j : Nat}
    (h : Fork a b) (A : Works l X i) (B : Works r Y j) :
    Works (trio a l r) (bill a b l r X Y) (1+i+j) := by
  obtain ⟨p,q,e,f,H⟩ := h
  obtain ⟨S,M,hs,hm,hl⟩ := A
  obtain ⟨W,Z,hw,hz,hr⟩ := B
  refine ⟨runS p q l r S W,runM p q e f l r M Z X Y,?_,?_,?_⟩
  · rw [countS]; omega
  · rw [countM,bill_length]; omega
  intro x
  obtain ⟨ba,le,ri⟩ := H (view3 d t x).1
  have twice (z : Point t) : tally [a,b] z = hit a z + hit b z := by simp [tally]
  have es : tally (bill a b l r X Y) x =
      hit (trio b l r) x + tally (cube [a,b] X [r] ++ cube [a,b] [l] Y) x := rfl
  rw [es]
  simp only [runS,runM,count_join,cube_tally,trio_hit,tally_one,twice]
  exact forks ba le ri (hl (view3 d t x).2.1) (hr (view3 d t x).2.2)

end Ternary.Helmetbird
