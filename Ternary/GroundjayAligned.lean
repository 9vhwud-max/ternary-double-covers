import Ternary.GroundjayBill

/-! The full exchange is impossible: the J pair is shared. -/
namespace Ternary.Groundjay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem no_exchange (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (f : Frame L s u a b c t j) (g : Frame L s v t j c a b) (r : u≠v) : False := by
  obtain ⟨α,o,n⟩ := third_letter u v
  obtain ⟨sa,sb,sc,st,sj,_⟩ := f.sep
  have k : 192≤four L a b t j :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Palmchat.quiet h m p sa)
      (Palmchat.quiet h m p sb)) (Palmchat.quiet h m p st)) (Palmchat.quiet h m p sj)
  have e₀ : Violet.row L s u a b c t j swapPrice=2876 := f.cost swapPrice
  have e₁ : Violet.row L s v t j c a b swapPrice=2876 := g.cost swapPrice
  have := Palmchat.quiet h m p sc
  have := lower_PL L h
  have := centre_rate h c
  have := spare_rate h s α
  have := cross h f.sep
  have := total_bound f g o n r
  omega

theorem common_J (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (l : Twin L s α) (o : u≠α) (n : v≠α) (z : u≠v) :
    ∃ a b, Slot L true s a b u ∧ Slot L true s a b v := by
  rcases Palmchat.dichotomy h m p l o n z with g|⟨a,b,c,t,j,f,g⟩
  · exact g
  exact False.elim (no_exchange h m p f g z)

theorem aligned (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    ∃ α t j, Band L s t j α := by
  obtain ⟨α,l⟩ := has_skip (Nat.le_antisymm (Grouse.two h m s) p)
  obtain ⟨u,v,o,n,z⟩ := Sora.other α
  obtain ⟨t,j,f,g⟩ := common_J h m p l o n z
  refine ⟨α,t,j,?_⟩
  intro w q
  have k : ∀ a b c d : Letter, a≠d → b≠d → a≠b → c≠d → c=a ∨ c=b := by decide +kernel
  rcases k u v w α o n z q with e|e
  · rwa [e]
  rwa [e]

end Ternary.Groundjay
