import Ternary.SunbirdIntersection

/-! Second moment of the pair count via all eighteen sections. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Sum over the eighteen five-dimensional letter sections. -/
def across (L : List (Box 6)) (F : List (Box 5) → Nat) :=
  sumI (fun i => sum3 (fun v => F (restrictList L i v)))

def energy (L : List (Box 6)) := across L (fun B => total B pairs)

theorem swap_sum (L : List (Box 6)) (F : I → Weight) :
    sumI (fun i => total L (F i))=total L (fun x => sumI (fun i => F i x)) := by
  induction L with
  | nil => simp [total,sumI_zero]
  | cons x L ih =>
    simp only [total_cons,sumI_add,ih]

theorem energy_box (x : Box 6) :
    sumI (fun i : I => (1+bit x i)*pairs (shrink x i)) = pairs x*(pairs x+4) := by
  let k := pairs x
  have p (i : I) :
      (1+bit x i)*pairs (shrink x i)+2*bit x i=k+k*bit x i := by
    have v : k=pairs (shrink x i)+bit x i := pairs_shrink x i
    rcases flag_alt x i with z|z <;> simp [z] at v ⊢ <;> omega
  have y := congrArg sumI (funext p)
  have a : sumI (fun i : I => k)=6*k := by simp [sumI]; omega
  have b : sumI (fun i : I => bit x i)=k := sumI_pairs x
  rw [sumI_add,sumI_mul,sumI_add,sumI_mul,a,b] at y
  change sumI (fun i : I => (1+bit x i)*pairs (shrink x i))+2*k=6*k+k*k at y
  apply Nat.add_right_cancel
  exact y.trans (show 6*k+k*k=k*(k+4)+2*k by rw [Nat.mul_add]; omega)

theorem energy_eq (L : List (Box 6)) :
    energy L=total L (fun x => pairs x*(pairs x+4)) := by
  have h (i : I) :
      sum3 (fun v => total (restrictList L i v) pairs)=
        total L (fun x => (1+bit x i)*pairs (shrink x i)) := by
    simp only [restrict_total,Sora.sum3tot]
    apply Sora.same; intro x _
    rw [Kestrel.sum_right]
    exact congrArg (fun b => b*pairs (shrink x i)) (hit_sum x i)
  simp only [energy,across,h,swap_sum,energy_box]

end Ternary.Scoter
