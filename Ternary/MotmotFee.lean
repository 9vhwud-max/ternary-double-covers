import Ternary.MotmotExit

/-! A minimum-colour purchase for each exit, using no other targets. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def fee (A : List (Box d)) (i j : Fin d) :=
  min (tickets A j i 0) (min (tickets A j i 1) (tickets A j i 2))

theorem fee_bound (A : List (Box d)) (i j : Fin d) :
    3*fee A i j≤singlesAt A j := by
  have := tally_tickets A j i
  unfold fee;omega

theorem fee_choice (A : List (Box d)) (i j : Fin d) :
    ∃ v, tickets A j i v=fee A i j := by
  by_cases a : tickets A j i 0=fee A i j
  · exact ⟨0,a⟩
  by_cases b : tickets A j i 1=fee A i j
  · exact ⟨1,b⟩
  exact ⟨2,by unfold fee at *;omega⟩

def Budget (L : List (Box (d+1))) (i : Fin (d+1)) (T : List (Fin (d+1))) (B : List (Box d)) :=
  ∀ j∈T, ∃ v, slip L i j v⊆B

theorem buy (L : List (Box (d+1))) (i : Fin (d+1)) (T : List (Fin (d+1))) :
    ∃ B, B.length=total T (fee L i) ∧ Budget L i T B := by
  induction T with
  | nil => exact ⟨[],rfl,by intro j m;cases m⟩
  | cons a T ih =>
    obtain ⟨B,hb,g⟩ := ih
    obtain ⟨v,hv⟩ := fee_choice L i a
    refine ⟨slip L i a v++B,by rw [total_cons,List.length_append,slip_cost,hv,hb],?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨v,fun _ h => List.mem_append.mpr (.inl h)⟩
    obtain ⟨w,hw⟩ := g _ m
    exact ⟨w,fun _ h => List.mem_append.mpr (.inr (hw h))⟩

theorem repair (g : Minimal L U) {T : List (Fin (d+1))}
    (e : ∀ y, Exit L U i y → y∈T) {B : List (Box d)} (s : Budget L i T B) :
    CheckAt (singles L i) (singles U i++B) 1 := by
  intro x hx
  have ap : Active.count (singles U i++B) x =
      Active.count (singles U i) x+Active.count B x := by simp [Active.count,total]
  by_cases a : Paid (singles L i) (singles U i) x
  · unfold Paid at *
    omega
  rcases hx with z|⟨j,w⟩
  · contradiction
  obtain ⟨v,f⟩ := s _ (e (old i j) ⟨j,x,rfl,w,a⟩)
  obtain ⟨c,hc,t⟩ := slip_witness g.even i x (g.filling _) a j w v
  have := pay_mem (f hc) t
  unfold Paid
  omega

end Ternary.Motmot
