import Ternary.KittiwakeOrder

/-! Earlier three-symbol tickets cannot coincide with new ones. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


variable {i : Fin (d+1)} {S : Fin (d+1) → Prop} {f : Fin (d+1) → Nat}
  {C : List (Ticket (d+1))}

def First (S : Fin d → Prop) (f : Fin d → Nat) (i : Fin d) :=
  S i ∧ ∀ j, S j → f i≤f j

theorem before_old (e : First S f i) {j : Fin d} (t : sub i S j) :
    Before S f i (old i j) := ⟨e.1,t,Ne.symm (old_ne i j),e.2 _ t⟩

def freshRow (L U : List (Box (d+1))) (i : Fin (d+1)) : Ticket d :=
  fun j => display L U i (old i j)

theorem single_wide (s : State L U S f C) (e : First S f i)
    (j : Fin d) (t : sub i S j) (z : 2 < width (freshRow L U i j)) :
    total (route C i none) (fun P => bonus P j) = 0 := by
  have w (Q) (m : Q∈route C i none) : bonus Q j = 0 := by
    obtain ⟨P,a,b,rfl⟩ := on_route.mp m
    apply ite_eq_right
    exact fun h => Nat.not_le_of_lt z (s.links _ a _ _ (before_old e t) b h)
  have g : (route C i none).map (fun P => bonus P j) =
      (route C i none).map (fun _ => 0) := List.map_congr_left w
  exact (congrArg List.sum g).trans (by change total _ _=0;rw [total_const,Nat.zero_mul])

theorem new_stock (p : FlareCut.Balanced L) (s : State L U S f C) (e : First S f i) :
    Stock (freshRow L U i :: route C i none) (sub i S) := by
  have y := stock_down s.stock i none
  constructor
  · intro Q m j t
    rcases List.mem_cons.mp m with rfl|a
    · exact fun x => t (s.mixed _ (star_solo p x (Ne.symm (old_ne i j))))
    exact y.pure _ a _ t
  · intro Q m j t
    rcases List.mem_cons.mp m with rfl|a
    · exact s.order.cap _ _ (before_old e t)
    exact y.small _ a _ t
  intro j t
  rw [total_cons]
  by_cases b : 2 < width (freshRow L U i j)
  · rw [single_wide s e j t b]
    unfold bonus
    split <;> decide
  rw [show bonus (freshRow L U i) j=0 from ite_eq_right b,Nat.zero_add]
  exact y.one _ t

theorem with_new (p : FlareCut.Balanced L) (s : State L U S f C) (e : First S f i) :
    State (singles L i) (singles U i) (sub i S) (sub i f)
      (freshRow L U i :: route C i none) := by
  have y := continued s (child_free L i) (pull_free L U i) none
  refine ⟨y.mixed,y.order,new_stock p s e,?_⟩
  intro Q m k j a b z
  rcases List.mem_cons.mp m with rfl|h
  · exact Nat.le_trans (width_le (shown (pull_free L U i) k j))
      (s.order.separate _ _ _ (before_old e a.1) (before_up a) (Ne.symm (old_ne i j)) b z)
  exact y.links _ h k j a b z

end Ternary.Kittiwake
