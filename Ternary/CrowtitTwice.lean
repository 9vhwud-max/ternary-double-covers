import Ternary.CrowtitEnergy

/-! Sum exactly two nonzero contributions to a row. -/
namespace Ternary.Crowtit
open Lower Chart
set_option maxHeartbeats 3960000
set_option maxRecDepth 4096

open scoped Classical
open Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {V : List α} {f : α → Int} {a b : α}

theorem exactly_two (n : V.Nodup) (i : a∈V) (j : b∈V) (e : a≠b)
    (z : ∀ c∈V, c≠a → c≠b → f c=0) : value V f=f a+f b := by
  let g (c : α) := if c=a then f c else 0
  let h (c : α) := f c-g c
  have t := alone (f:=g) n i (fun c _ v => by simp [g,v])
  have u := alone (f:=h) n j (by
    intro c k l
    by_cases v : c=a
    · simp [h,g,v]
    simp [h,g,v,z c k v l])
  have v : value V h=value V f-value V g := subtract ..
  have g' : g a=f a := by simp [g]
  have h' : h b=f b := by simp [h,g,Ne.symm e]
  omega

theorem order (V : List α) {f : α → Int} (z : ∀ a∈V, 0≤f a) : 0≤value V f := by
  have h := mono V (f:=fun _ => 0) z
  rw [empty V (fun _ _ => rfl)] at h
  exact h

end Ternary.Crowtit
