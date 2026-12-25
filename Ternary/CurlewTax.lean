import Ternary.CurlewFrost

/-! Five pairs must all meet a seven-line centre. -/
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
theorem alone (A : List (Box 6)) (e : Xi A s=C A 1) (i) (is' : i≠s) :
    Xi A i=0 := by
  have u := sum_two_le (Xi A) is'
  rw [sum_Xi] at u; omega

theorem taxes (h : Double A) (a : C A 0=0) (b : C A 1=7) (c : C A 2=5)
    (y : Xi A s=7) : spoke A s=5 := by
  classical
  have z := alone A (s:=s) (by omega)
  let g (i) := if i=s then 0 else 1
  have all : sumI g=5 := by
    have u (i) : g i+(if i=s then 1 else 0)=1 := by unfold g; split <;> rfl
    have := congrArg sumI (funext u)
    rw [sumI_add,sumI_delta,sumOne] at this; omega
  have eq (i) : g i≤sumI (tax A i) := by
    unfold g
    split
    · omega
    next ne =>
      have := tax_row h (z i ne); omega
  have fixed := each_eq eq (by rw [all]; have := tax_total h; omega)
  have row (i) (ne : i≠s) : Xij A s i=1 := by
    have q := fixed i
    rw [show g i=1 from ite_eq_right ne] at q
    have x (j) (js : j≠s) : tax A i j=0 := by
      have t := sumI_ge (tax A i) j
      rw [← q] at t
      simp only [tax,z i ne,z j js,ite_true] at t ⊢
      by_cases h : shout A i j <;> simp [h] at t ⊢
    have e : tax A i=fun j => if j=s then tax A i s else 0 := by
      funext j; by_cases t : j=s
      · simp [t]
      simp [t,x j t]
    rw [e,single] at q
    rw [Xij_symm]
    simpa [tax,z i ne,y] using q.symm
  have u : Xij A s=g := by
    funext i; by_cases t : i=s
    · simp [t,g,diag]
    simp [g,t,row i t]
  rw [spoke,u,all]

end Ternary.Curlew
