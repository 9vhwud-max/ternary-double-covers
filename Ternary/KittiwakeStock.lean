import Ternary.KittiwakeTicket

/-! Total cost of continued tickets in all four children. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


/-- At most one active three-symbol ticket on each future axis.
The other tickets may continue through two children each. -/
noncomputable def bonus (P : Ticket d) (j : Fin d) := if 2 < width (P j) then 1 else 0

structure Stock (C : List (Ticket d)) (S : Fin d → Prop) : Prop where
  pure : ∀ P∈C, ∀ j, ¬S j → ¬P j none
  small : ∀ P∈C, ∀ j, S j → width (P j) ≤ 3
  one : ∀ j, S j → total C (fun P => bonus P j) ≤ 1

variable {S : Fin (d+1) → Prop} {C : List (Ticket (d+1))} {i : Fin (d+1)}

theorem costs (s : Stock C S) (h : S i) :
    Greylag.four (fun u => (route C i u).length) ≤ 2*C.length+1 := by
  rw [route_total]
  have e : total C (fun P => width (P i)) ≤ total C (fun P => 2+bonus P i) := by
    apply total_le;intro P m
    have := s.small P m i h
    unfold bonus;split <;> omega
  rw [total_plus,total_const] at e
  have := s.one i h
  rw [Nat.mul_comm 2];omega

theorem bonus_down (C : List (Ticket (d+1))) (i : Fin (d+1)) (u : Cut) (j : Fin d) :
    total (route C i u) (fun P => bonus P j) ≤ total C (fun P => bonus P (old i j)) := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons P C ih =>
    unfold route at *
    rw [List.filter_cons,total_cons]
    split
    · rw [List.map_cons,total_cons]
      exact Nat.add_le_add_left ih _
    omega

theorem stock_down (s : Stock C S) (i : Fin (d+1)) (u : Cut) :
    Stock (route C i u) (fun j => S (old i j)) := by
  constructor
  · intro Q m j h
    obtain ⟨P,a,_,rfl⟩ := on_route.mp m
    exact s.pure P a _ h
  · intro Q m j h
    obtain ⟨P,a,_,rfl⟩ := on_route.mp m
    exact s.small P a _ h
  exact fun j h => Nat.le_trans (bonus_down _ _ _ _) (s.one _ h)

end Ternary.Kittiwake
