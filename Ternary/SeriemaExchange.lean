import Ternary.SeriemaSwitch

/-! Pay for a missing letter with a pair in either direction. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- Count either direction of a complementary pair which
simultaneously misses the transverse mark and the spare column. -/
def exchange (s t j : I) (α v y : Letter) (x : Box 6) :=
  Cacique.escape s t j α v x * (1-ht x j y) +
  Cacique.escape s j t α y x * (1-ht x t v)

theorem exchange_flip (s t j : I) (α v y : Letter) :
    exchange s t j α v y=exchange s j t α y v := by
  funext x; unfold exchange; omega

theorem pays {x : Box 6} (g : x∈L) (n : Tip s t j a b u w l r x)
    (i : u≠α) (k : w≠y) (q : ht x t v=0) :
    1≤total L (tone a b l r (exchange s t j α v y)) := by
  have sx : ht x s α=0 := by rw [single_flag n.bs n.sx]; simp [Towhee.flag,i]
  have jx : ht x j y=0 := by rw [single_flag n.bj n.jx]; simp [Towhee.flag,k]
  have z := Sora.term g (tone a b l r (exchange s t j α v y))
  have m : tone a b l r (exchange s t j α v y) x=1 := by
    simp [tone,shade,n.ax,n.bx,exchange,Cacique.escape,n.bs,n.bt,n.bj,q,sx,jx,n.high]
  rwa [m] at z

theorem exchanged (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (n : l≠w ∨ r≠z)
    (q : cell L s t j α o ε (ink a b w z)=2)
    (j₀ : Kestrel.count L s t j 3 α o ε=2) (vo : v≠o) (εy : ε≠y) :
    1≤total L (tone a b l r (exchange s t j α v y)) := by
  obtain ⟨u,i,x,uα,px,g,tx⟩ := tip_escape h m d f e p
  by_cases k : i=y
  · subst i
    obtain ⟨X,pX,a₀,i⟩ := switch_axes h m d f e p n q j₀ vo εy uα px g tx
    rw [exchange_flip]
    exact pays pX a₀ uα vo.symm i
  exact pays px g uα k tx

end Ternary.Seriema
