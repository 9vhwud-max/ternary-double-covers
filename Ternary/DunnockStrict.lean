import Ternary.DunnockNet

/-! A strict vacancy loss outside the simultaneous equality modulus. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
def exposure (u r f : Nat) :=
  3750*r*separation (7*r) (2*u)+7350*separation (13*f) (5*r)

theorem small_separation {a b : Nat} (e : separation a b=0) : a=b := by
  rw [separation,Nat.pow_two,Nat.pow_two] at e
  have x : b-a=0 := by
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left e) with t|t <;> exact t
  have y : a-b=0 := by
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right e) with t|t <;> exact t
  omega

theorem exact_ratio {u r f : Nat} (a : 13*f=5*r) (b : 7*r=2*u) :
    ∃ t, u=91*t ∧ r=26*t ∧ f=10*t := by
  have z : 91*(2*r+4*f)=92*u := by grind
  have e : u≤2*r+4*f := by clear a b; omega
  have h := Nat.sub_add_cancel e
  refine ⟨2*r+4*f-u,?_⟩
  grind

theorem modulus {u r f : Nat} (hr : 0<r) (h : exposure u r f<7350) :
    ∃ t, u=91*t ∧ r=26*t ∧ f=10*t := by
  unfold exposure at h
  have a := small_separation (a:=13*f) (b:=5*r) (by omega)
  have z : 2≤r := by
    by_cases e : r=1
    · rw [e] at a; clear h; omega
    omega
  clear hr
  have b := Nat.mul_le_mul_right (separation (7*r) (2*u)) (Nat.mul_le_mul_left 3750 z)
  apply exact_ratio a
  apply small_separation
  clear a z; omega

theorem one_exposure (hk : k∈J) (hz : loadAt L v k=0) :
    exposure J.length (stripes L J v) (countOpen L J v k) ≤ defect L J v := by
  have single (f : Fin d → Nat) : f k≤total J f := by
    induction J with
    | nil => simp at hk
    | cons a l ih =>
      rw [total_cons]
      rcases List.mem_cons.mp hk with rfl|hm
      · omega
      have := ih hm
      omega
  apply Nat.add_le_add_left
  have h := Nat.mul_le_mul_left 7350 (single (tallySquare L J v))
  simpa only [tallySquare,silentAt,hz,show bit 0 0=1 from rfl,Nat.mul_one] using h

theorem strict_vacancy (h : Cell L J v) (hp : halfAt L v=0)
    (hr : 0<stripes L J v) (hk : k∈J) (hz : loadAt L v k=0)
    (hu : J.length%91≠0) : prices L J v+7350≤J.length^3*base := by
  have hq := (vacancy_exact h hp).1
  have hb := one_exposure hk hz
  by_cases e : defect L J v < 7350
  · obtain ⟨t,u,_⟩ := modulus hr (Nat.lt_of_le_of_lt hb e)
    exact False.elim (hu (by rw [u,Nat.mul_mod_right]))
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_not_lt e) _) (Nat.le_of_eq hq)

end Ternary.Dunnock
