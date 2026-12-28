import Ternary.KilldeerDemand

/-! Singleton slots, including the two different full-rear fees. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def free (s : I) (x : Box 6) : Nat := 1-bit x s

theorem free_cap (h : Double L) (m : L.length=78) (s : I) :
    total L (free s)+depth L s=156 ∧ total L (free s)≤32 := by
  have k : total L (free s)+depth L s=156 := by
    rw [depth_eq,← total_plus]
    have q : (fun x => free s x+(1+bit x s))=(fun _ : Box 6 => 2) := by
      funext x
      unfold free
      have := bits x s
      omega
    rw [q,total_const,m]
  have := at_least h m s
  omega

theorem single (d : Slot L true s t j u) : cutFee L s u (free j)=17 := by
  obtain ⟨a,b,c,f⟩ := d
  exact f.cost (fun _ _ _ _ z => 1-z)

/-- The two kinds of high entries with singleton transverse sides. -/
def top (s t j : I) (x : Box 6) := rk s t j 3 x * free j x
def knot (s t j : I) (x : Box 6) := rk s t j 3 x * free t x * free j x

theorem costs (d : Slot L true s t j u) :
    cutFee L s u (top s t j)=10 ∧ cutFee L s u (knot s t j)=4 := by
  obtain ⟨a,b,c,f⟩ := d
  constructor
  · have k := f.cost (fun a b c _ z => Kestrel.mark (a+b+c) 3 * (1-z))
    unfold top rk free
    simp only [J_back f]
    exact k
  have k := f.cost (fun a b c y z => Kestrel.mark (a+b+c) 3 * (1-y) * (1-z))
  unfold knot rk free
  simp only [J_back f]
  exact k

end Ternary.Killdeer
