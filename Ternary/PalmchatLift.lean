import Ternary.PalmchatTables

/-! Use the point-line price both before and after a first cut. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- Apply a rank price at one chosen direction, summing its three letters. -/
theorem lift_rank {n b₀ : Nat} (F : Nat → Nat)
    (c₀ : ∀ B : List (Box n), Double B → b₀≤total B (fun x => F (pairs x)))
    {B : List (Box (n+1))} (h : Double B) (i : Fin (n+1)) :
    3*b₀≤total B (fun x => (1+isPair (axis x i))*F (pairs x-isPair (axis x i))) := by
  have k (l : Letter) := c₀ _ (restrict_double h i l)
  have p := Nat.add_le_add (Nat.add_le_add (k 0) (k 1)) (k 2)
  rw [restrict_total,restrict_total,restrict_total,← total_plus,← total_plus] at p
  apply Nat.le_trans (show 3*b₀≤b₀+b₀+b₀ by omega)
  apply Nat.le_trans p
  apply Nat.le_of_eq
  apply congrArg (total B); funext x
  have y : (axis x i).hit 0+(axis x i).hit 1+(axis x i).hit 2=1+isPair (axis x i) :=
    side_mass _
  have z : pairs x=pairs (shrink x i)+isPair (axis x i) := pairs_shrink x i
  rw [← Nat.add_mul,← Nat.add_mul,y,z,Nat.add_sub_cancel]

theorem lower_PL {n : Nat} (B : List (Box n)) (h : Double B) :
    6≤total B (fun x => pointLine (pairs x)) := by
  apply Nat.le_trans (Hazel.base_price h)
  apply Nat.le_of_eq
  unfold C
  rw [← total_scale,← total_scale,← total_plus]
  apply congrArg (total B); funext x
  unfold pointLine
  grind

theorem full_cut (h : Double L) (b : I) :
    18≤total L (fun x => fee (pairs x) (bit x b)) :=
  lift_rank pointLine lower_PL h b

theorem remaining (h : Double L) (α : Letter) (l : s≠a) :
    18≤cutFee L s α (fun x => fee (outsideRank s x) (bit x a)) := by
  have q : ∀ s a : I, s≠a → ∃ i : Fin 5, a=Violet.away s i := by decide +kernel
  obtain ⟨i,rfl⟩ := q s a l
  apply Nat.le_trans (lift_rank pointLine lower_PL (restrict_double h s α) i)
  apply Nat.le_of_eq
  rw [restrict_total]
  unfold cutFee
  apply Sora.same; intro x _
  have z : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  simp only [fee,outsideRank,z,Nat.add_sub_cancel,away_axis,bit]

end Ternary.Palmchat
