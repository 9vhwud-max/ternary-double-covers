import Ternary.LobeliaBoundariesMap

/-! Linear cost of an extension, even at zero half count. -/
namespace Ternary.LobeliaPosition
open Cycle Lift
set_option maxHeartbeats 17080000
set_option maxRecDepth 17086

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
/-- A line through a vacancy can have a nonzero charge.
    The page mass controls it without paying a whole shift. -/
theorem mass_reserve (r m s : Nat) : reserve r m s ≤ 102000*m := by
  by_cases e : 5≤m
  · have := reserve_cap r m s
    omega
  have a : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  have c : r=0 ∨ r=2 ∨ r=3 ∨ (r≠0 ∧ r≠2 ∧ r≠3) := by omega
  rcases c with rfl|rfl|rfl|⟨x,y,z⟩
  case inr.inr.inr => simp [LobeliaProfile.reserve,LobeliaProfile.tariff,x,y,z]
  all_goals
    rcases a with rfl|rfl|rfl|rfl|rfl
    all_goals
      by_cases u : s%2=0 <;> simp [LobeliaProfile.reserve,LobeliaProfile.tariff,tagLine,sqGap, *]

theorem receipt (p m i j e h z : Nat) (hh : h≤1) (hp : h≤p) :
    fund ≤ entry p m i j e h z + 343082*p + 204000*m := by
  have a := unshift p m i j e h z hh
  have ai := mass_reserve i m j
  have aj := mass_reserve j m i
  have b := first_cap p m i j e
  have c := next_cap p m i j e
  by_cases h1 : h=1
  · subst h
    have t := Nat.mul_le_mul_left (nextRate p m i j e) (show 3≤4*z+3*1 by omega)
    rw [Nat.mul_one (2*firstRate p m i j e)] at a
    rw [Nat.mul_comm _ 3] at t
    omega
  by_cases x : p=1
  · have y : nextRate p m i j e=0 := by simp [nextRate,x]
    omega
  have y : firstRate p m i j e=0 := by simp [firstRate,x]
  by_cases q : p=2
  · omega
  have y' : nextRate p m i j e=0 := by simp [nextRate,q]
  omega

end Ternary.LobeliaPosition
