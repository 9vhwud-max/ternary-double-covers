import Ternary.ChickadeeAlone
import Ternary.CurlewBound

/-! A full direction and five quiet directions. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- A transverse width retains the four other unmarked directions. -/
theorem range_at (h : Double L) (m : L.length=78) (d : Violet.Full L s)
    (i : I) : 753≤Skylark.W L ∧ 627+depth L i≤Skylark.W L ∧ Skylark.W L≤755 := by
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d 0)
  have v := widths f.sep L
  have z := (parallel_width h d).1
  have w := Curlew.six L h
  change Skylark.W L + 25 ≤ 10*L.length at w
  obtain ⟨sa,sb,sc,st,sj,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  have := transversal h m d sa; have := transversal h m d sb
  have := transversal h m d sc; have := transversal h m d st
  have := transversal h m d sj
  rcases q i with r|r|r|r|r|r <;> rw [r] <;> omega

theorem notches (h : Double L) (d : Violet.Full L s) (k : Nat) :
    nGap L s k+2*nPair L s (k+1) =
      3*Violet.seven (fun x y z l r => if x+y+z+l+r=k then 1 else 0) := by
  have p (u : Letter) : C (restrictList L s u) k =
      Violet.seven (fun x y z l r => if x+y+z+l+r=k then 1 else 0) := by
    obtain ⟨_,_,_,_,_,f⟩ := frame_of_minimum h (d u)
    exact Chough.project f k
  rw [← Chough.transfer,faceSum,p,p,p]
  omega

theorem bottom (L : List (Box 6)) (s : I) : nPair L s 0=0 := by
  have a : nPair L s 0=total L (fun _ => 0) := by
    unfold nPair
    apply congrArg (total L)
    funext x
    have k : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
    unfold Chough.bar
    split <;> omega
  rw [a,total_const,Nat.zero_mul]

end Ternary.Grouse
