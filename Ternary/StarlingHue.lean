import Ternary.StarlingCharges

/-! Concentrate the price on a single missing direction. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def hue (a b i : I) (l r : Letter) :=
  shade b r (shade a l (Chough.gap i 5))

theorem hue_info {x : Box 6} (q : hue a b i l r x≠0) :
    bit x i=0 ∧ dye a b l r x≠0 := by
  by_cases y : notch x a=l <;> by_cases z : notch x b=r <;>
    by_cases g : pairs x=5 <;> rcases flag_alt x i with n|n <;>
    simp [hue,dye,shade,Chough.gap,y,z,g,n] at q ⊢

theorem hue_le (a b i : I) (l r : Letter) (x : Box 6) :
    hue a b i l r x≤dye a b l r x := by
  by_cases y : notch x a=l <;> by_cases z : notch x b=r <;>
    by_cases g : pairs x=5 <;> simp [hue,dye,shade,Chough.gap,y,z,g] <;>
    split <;> decide

theorem hue_apart (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (i : I) (l r : Letter) :
    Apart L s t j (hue a b i l r) (ink a b l r) := by
  intro u k y p
  have q : cell L s t j u k y (hue a b i l r) ≤ cell L s t j u k y (dye a b l r) :=
    cell_le (fun x _ _ _ _ => hue_le a b i l r x)
  have := single_use h m d f e (Nat.lt_of_lt_of_le p q)
  omega

theorem hue_total (L : List (Box 6)) (a b i : I) :
    sum3 (fun l => sum3 (fun r => total L (hue a b i l r)))=nGap L i 5 := by
  simp only [hue,collect_colour,nGap]

end Ternary.Starling
