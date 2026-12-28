import Ternary.ScoterNine

/-! Nine front-only boxes on the common row. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Front-only occurrences in the intersection. -/
def jointFront (s t j : I) (u v : Letter) : Weight :=
  fun x => ht x s u*(ht x t v*rk s t j 0 x)

theorem exactly9 (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (n : Minimum L t v) : total L (jointFront s t j u v)=9 := by
  have d : Slot L true s t j u := ⟨a,b,c,f⟩
  have p (w : Letter) : Kestrel.count L s t j 0 u v w=6 := by
    have a₀ := (alternative h d v w).1
    rw [clean h m f n] at a₀
    omega
  have z : sum3 (Kestrel.count L s t j 0 u v)=2*total L (jointFront s t j u v) := by
    unfold Kestrel.count Kestrel.cell jointFront
    rw [Sora.sum3tot,← total_scale]
    apply Sora.same; intro x mem
    simp only [Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
    rcases hit_cases x s u with i|i
    · simp [i]
    by_cases r : back s t j x=0
    · simp [rk,Kestrel.mark,i,r,((J_shape d mem i).1 r).2,Nat.mul_comm]
    simp [rk,Kestrel.mark,r]
  simp only [sum3,p] at z
  omega

def spare (s t j : I) (u v : Letter) : Weight :=
  fun x => if bit x j=0 ∧ ht x s u=0 ∧ ht x t v=0 then 1 else 0

theorem strip17 (f : Frame L s u a b c t j) :
    cutFee L s u (fun x => 1-bit x j)=17 :=
  f.cost (fun _ _ _ _ j => 1-j)

end Ternary.Lapland
