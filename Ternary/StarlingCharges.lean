import Ternary.StarlingApart

/-! Single and repeated full colours have different residual capacity. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {F G : Weight}

theorem once_total (q : ∀ x∈L, F x≠0 → bit x s=0) :
    sum3 (fun u => cutFee L s u F)=total L F := by
  unfold cutFee; rw [Sora.sum3tot]
  apply Sora.same; intro x p
  change sum3 (fun w => ht x s w*F x)=_
  rw [Kestrel.sum_right,hit_sum]
  by_cases k : F x=0
  · simp [k]
  rw [q x p k,Nat.add_zero,Nat.one_mul]

theorem charge_one (n : Apart L s t j F G)
    (f : ∀ x∈L, F x≠0 → bit x s=0 ∧ bit x t=1 ∧ bit x j=1)
    (g : ∀ x∈L, G x≠0 → bit x s=1 ∧ bit x t=1 ∧ bit x j=1)
    (y : total L G=1) : total L F≤1 := by
  have k (u : Letter) : cutFee L s u F+cutFee L s u G≤1 := by
    by_cases p : 0<cutFee L s u F
    · have z := occupied_cut n (fun x px q => (f x px q).2)
        (fun x px q => (g x px q).2) p
      have := per_cut n (fun x px q => (f x px q).2) u
      omega
    have := cut_le_total L s u G
    omega
  have p := sum_bound (g:=fun _ => 1) k
  rw [Kestrel.sum_plus,once_total (fun x px q => (f x px q).1),
    twice_total (fun x px q => (g x px q).1),y] at p
  simp only [sum3] at p
  omega

theorem charge_two (n : Apart L s t j F G)
    (f : ∀ x∈L, F x≠0 → bit x s=0 ∧ bit x t=1 ∧ bit x j=1)
    (g : ∀ x∈L, G x≠0 → bit x s=1 ∧ bit x t=1 ∧ bit x j=1)
    (y : ∀ u, 1≤cutFee L s u G) : total L F=0 := by
  have k (u : Letter) : cutFee L s u F=0 := by
    by_cases p : 0<cutFee L s u F
    · have z := occupied_cut n (fun x px q => (f x px q).2)
        (fun x px q => (g x px q).2) p
      have := y u; omega
    omega
  rw [← once_total (fun x px q => (f x px q).1)]
  simp only [sum3,k,Nat.add_zero]

end Ternary.Starling
