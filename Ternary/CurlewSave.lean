import Ternary.CurlewParity

/-! Support of a centre with all incident multiplicities at most two. -/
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
theorem saved {s : Fin 5} (h : Double B) (a : C B 0=0) (b : C B 1=3)
    (y : Xi B s=3) (cap : ∀ i, Xij B s i≤2) :
    8+spoke B s ≤ C B 2 := by
  classical
  have z (i) (ne : i≠s) : Xi B i=0 := by
    have q := sum_two_le (Xi B) ne; rw [sum_Xi] at q; omega
  let G (i j) := if i=s then Xij B s j else if j=s then 0 else tax B i j
  let f i := if i=s then spoke B s else 2
  have p (i) : f i≤sumI (G i) := by
    by_cases t : i=s
    · simp [t,f,G,spoke]
    obtain ⟨j,_,d,v⟩ := target h a y z i t
    have js : j≠s := by intro u; subst j; rw [Xij_symm] at d; have := cap i; omega
    obtain ⟨w,o⟩ := v js
    have r : shout B i j := by
      have q := sum3ge (sources B i) w
      rw [source_sum,a,z i t] at q
      have := Y_ne_one h a i (z i t) j w
      exact ⟨w,by omega,by omega⟩
    have q : G i j=2 := by simp [G,t,js,tax,z i t,z j js,r]
    rw [show f i=2 from ite_eq_right t,← q]
    exact sumI_ge _ _
  have q (i j) : G i j+G j i≤Xij B i j := by
    by_cases t : i=s
    · subst i; by_cases u : j=s
      · simp [G,u,Xij]
      simp [G,u]
    by_cases u : j=s
    · simp [G,u,t,Xij_symm B i s]
    simpa only [G,t,u,ite_false] using tax_pair h i j
  have o := (fund B f G p q).1
  have r (i) : f i+2*(if i=s then 1 else 0)=2+spoke B s*(if i=s then 1 else 0) := by
    unfold f; split <;> omega
  have e := congrArg sumI (funext r)
  rw [sumI_add,sumI_mul,sumI_delta,sumI_add,Wagtail.p_one,sumI_mul,sumI_delta] at e
  omega

end Ternary.Curlew
