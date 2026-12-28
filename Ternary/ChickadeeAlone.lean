import Ternary.ChickadeeCross

/-! At size 78 a full direction would have to stand alone. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- The balance has a deficit of at least nine even when neither
partner carries a mark. -/
theorem no_aligned (h : Double L) (m : L.length=78) : ¬Aligned L s t j := by
  intro d
  obtain ⟨a,b,c,f⟩ := d 0
  have v := d.balance f
  have z := (parallel_width h d.all).1
  obtain ⟨k,r⟩ := ordinary_rows h m d f
  have := front_floor h d r
  have := back_floor h d f
  omega

/-- If all three parallel planes were minimum, there would be no
minimum plane in any other direction. -/
theorem alone (h : Double L) (m : L.length=78) (d : Violet.Full L s)
    (x : Ready L i) : i=s := by
  have e := (parallel_width h d).2
  rcases Chough.reduced h m (s:=s) (by omega) with r|r
  · obtain ⟨t,j,_,_,_,_,k⟩ := r
    exact False.elim (no_aligned (s:=s) (t:=t) (j:=j) h m (fun v => k v (d v)))
  exact r _ x

theorem transversal (h : Double L) (m : L.length=78) (d : Violet.Full L s)
    (e : s≠i) : 126≤depth L i :=
  quiet_depth h (fun x => e (alone h m d x).symm)

end Ternary.Chickadee
