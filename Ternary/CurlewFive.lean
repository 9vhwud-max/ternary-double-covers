import Ternary.CurlewLight

/-! Five pairs at seven lines require twenty triples. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Five.wide (F : Five A) (y : Xi A s=5) : spoke A s<5 := by
  have f (i) : 2+8*(if i=s then 1 else 0)≤Xi A i + spoke A i ∨ i=s := by
    by_cases e : i=s
    · exact .inr e
    rw [ite_eq_right e]
    have := Xi_no_one F.double F.a i
    by_cases t : Xi A i=0
    · have := (F.blank t).1
      by_cases z : spoke A i=1
      · have u := (pins F.double F.a t (by rw [F.b,z])).mod s
        have := sp A i s; omega
      omega
    omega
  by_cases q : 5≤spoke A s
  · have r (i) : 2+8*(if i=s then 1 else 0)≤Xi A i+spoke A i := by
      rcases f i with h|rfl
      · exact h
      split <;> omega
    have e := sumI_mono r
    rw [sumI_add,Wagtail.p_one,sumI_mul,sumI_delta,sumI_add,sum_Xi,sp_sum,F.b,F.c] at e
    omega
  omega

theorem Five.rate (F : Five A) (i) : 12≤dues A i+Xi A i := by
  have f := sheet F.double F.a i
  rw [F.b,F.c] at f
  have p := f.room
  have n := not_penultimate F.double F.a i
  have := F.b; have := Xi_no_one F.double F.a i
  by_cases u : Xi A i=7
  · have := taxes F.double F.a F.b F.c u; omega
  have := f.low (by omega)
  by_cases ok : 12≤dues A i+Xi A i
  · exact ok
  rcases show Xi A i=0 ∨ Xi A i=2 ∨ Xi A i=3 ∨ Xi A i=4 ∨ Xi A i=5 by omega
     with q|q|q|q|q
  · have := (F.blank q).2; omega
  · rw [q] at f; have := f.at_two (by omega); omega
  · rw [q] at f; have := f.at_three (by omega); omega
  · rw [q] at f; have := f.at_four (by omega); omega
  · rw [q] at f; have := f.at_five (by omega); have := F.wide q; omega

theorem five_pairs (h : Double A) (a : C A 0=0) (b : C A 1=7)
    (c : C A 2=5) : 20≤C A 3 := by
  have F : Five A := ⟨h,a,b,c⟩
  have q := sumI_mono F.rate
  rw [Wagtail.p_one,sumI_add,sum_dues,sum_Xi] at q
  have := mod32 h; omega

end Ternary.Curlew
