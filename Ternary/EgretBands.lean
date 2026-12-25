import Ternary.EgretRaise

/-! A five-dimensional price with one exceptional point count. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
def band (B : List (Box 5)) := 6*C B 0+5*C B 1+3*C B 2

theorem band_bound (h : Double B) :
    36≤band B ∧ (C B 0≠6 → 39≤band B) ∧ (C B 0≠6 → C B 0≠0 → 42≤band B) := by
  have r := Hazel.mod32 h
  have m := (Petrel.five h).1
  unfold band
  by_cases z : C B 0=0
  · have := (Petrel.free h z).1
    unfold Petrel.price at this
    have := Hazel.base_price h
    omega
  by_cases t : C B 0=2
  · have u := (low_two h t).1
    unfold Petrel.price weak at u
    split at u <;> omega
  by_cases v : C B 0=4
  · have u := (low_four h v).1
    unfold Petrel.price at u
    have := low_mod h
    have : 3≤C B 1 ∨ C B 1=1 := by omega
    by_cases l : C B 1=1
    · have := Avocet.four_one h v l; omega
    omega
  omega

theorem combine {a j x y z u v w : Nat}
    (aa : a=2 ∨ a=4 ∧ j≤3) (e : x+y+z=a+2*j)
    (hx : x≤a+j) (hy : y≤a+j) (hz : z≤a+j)
    (px : 36≤u ∧ (x≠6 → 39≤u) ∧ (x≠6 → x≠0 → 42≤u))
    (py : 36≤v ∧ (y≠6 → 39≤v) ∧ (y≠6 → y≠0 → 42≤v))
    (pz : 36≤w ∧ (z≠6 → 39≤w) ∧ (z≠6 → z≠0 → 42≤w)) :
    120≤u+v+w+2*j := by
  by_cases d : 6≤j
  · omega
  by_cases f : x≠6 ∧ y≠6 ∧ z≠6
  · obtain ⟨r,s,t⟩ := f
    have := px.2.1 r; have := py.2.1 s; have := pz.2.1 t
    have := px.2.2 r; have := py.2.2 s; have := pz.2.2 t
    omega
  have lo : 2≤j := by omega
  by_cases p : 5≤j
  · have : x≠6 ∨ y≠6 ∨ z≠6 := by omega
    omega
  have h : x=6 ∧ y≠6 ∧ z≠6 ∨ y=6 ∧ x≠6 ∧ z≠6 ∨ z=6 ∧ x≠6 ∧ y≠6 := by omega
  rcases h with a|a|a <;> omega

end Ternary.Egret
