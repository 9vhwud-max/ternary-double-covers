import Ternary.FirelarkInduction

/-! The exact reflection law on every query. -/
namespace Ternary.Firelark
open Cycle Lift
set_option maxHeartbeats 6950000
set_option maxRecDepth 6956

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun

theorem tests (A r : Chart d) (P : Family d) (h : Admissible A P) :
    EvenTest A r P ∧ ∀ R, Under R P → Links A R → OddTest A r R := by
  induction d with
  | zero => exact ⟨Nightsun.unit _ _ _,fun _ _ _ => neutral _ _ _⟩
  | succ d ih =>
    obtain ⟨e,o⟩ := ih A.2 r.2 (tails P) h.2.2
    refine ⟨extend_even A r P h e (o _ (tracks _ _) h.2.1),?_⟩
    intro R s l
    exact extend_odd A r P h e R s l (o _ (later s) l.2)

def charge (L : List (Box d)) (f : Flag → Flag → Side → Nat) (A r : Chart d) : Nat :=
  (L.map (product f A r)).sum

theorem read_values (A r : Chart d) (P : Family d) {V : Point d → Int}
    (e : ∀ b, P b → act V b=(product up A r b : Int)+product down A r b)
    (L : List (Box d)) (u : ∀ b∈L, P b) :
    (L.map (act V)).sum=(charge L up A r : Int)+charge L down A r := by
  unfold charge
  induction L with
  | nil => rfl
  | cons b L ih =>
    have z := ih fun c k => u c (List.mem_cons_of_mem _ k)
    simp only [List.map_cons,List.sum_cons,e b (u b (by simp)),z,Int.natCast_add]
    omega

theorem reflect (A r : Chart d) (P : Family d) (h : Admissible A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (c : ∀ x, tally L x=k) :
    charge L up A r + charge L down A r = 2*k*scale r := by
  obtain ⟨V,v,j⟩ := (tests A r P h).1
  have y := read_values A r P j L u
  rw [constant V c,v] at y
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

end Ternary.Firelark
