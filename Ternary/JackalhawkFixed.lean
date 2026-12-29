import Ternary.ParrotfinchGlue

/-! Two vacant cuts imply a common first side. -/
namespace Ternary.Jackalhawk
open Lower Chart
set_option maxHeartbeats 4790000
set_option maxRecDepth 4796

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch

/-- The slot is constant, without a requirement on the other slots. -/
def Fixed (G : List (Box (d+1))) := ∃ s : Side, ∃ A : List (Box d), G=Nightowl.lift s A

theorem constant (s : Side) (h : ∀ b∈G, b.1=s) :
    ∃ A : List (Box d), G=Nightowl.lift s A := by
  induction G with
  | nil => exact ⟨[],rfl⟩
  | cons b G ih =>
    obtain ⟨A,u⟩ := ih (fun c m => h c (.tail _ m))
    have z := h b (.head _)
    subst s
    exact ⟨b.2::A,by rw [u];cases b;rfl⟩

attribute [local instance] Gouldian.cutAll

theorem avoid_two (s t : Side) (x y : Option (Fin 3)) (n : x≠y)
    (a : port s x=false) (b : port s y=false) (c : port t x=false) (e : port t y=false) :
    t=s := by
  cases s <;> cases t <;> rename_i i j <;> revert i j x y <;> decide +kernel

theorem void_at (z : orders G x=0) {b : Box (d+1)} (m : b∈G) : port b.1 x=false := by
  by_cases f : port b.1 x=true
  · have t : b∈group G x := List.mem_filter.mpr ⟨m,f⟩
    have e : 0<orders G x := List.length_pos_of_mem t
    omega
  exact Bool.eq_false_iff.mpr f

theorem fixed_of_two (e : 0<G.length) (n : x≠y) (u : orders G x=0) (v : orders G y=0) :
    Fixed G := by
  obtain ⟨b,m⟩ := List.exists_mem_of_length_pos e
  exact ⟨b.1,constant b.1 (fun _ q => avoid_two _ _ x y n (void_at u m) (void_at v m)
    (void_at u q) (void_at v q))⟩

end Ternary.Jackalhawk
