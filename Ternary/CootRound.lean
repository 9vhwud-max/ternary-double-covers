import Ternary.CootLetters

/-! One extra unit in the exceptional state absorbs the rounding losses. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

theorem rounding {F : List (Sheet d)} (hr : Ready Q) (h : S.length+Q.length≤3)
    (hf : (cutSheets none S).length+F.length≤S.length) :
    total Q extra + Greylag.four (fun u => (child Q F u).length-2) ≤
      1+2*(Q.length-2) := by
  have ⟨h1,h2⟩ := letters Q hr (by omega)
  have h3 := bound_star hf Q
  have h4 : total Q extra+((child Q F none).length-2) ≤ 1+(Q.length-2) := by omega
  have hg (v) : (child Q F (some v)).length = (cutSheets (some v) Q).length := by
    simp [Flycatcher.child]
  simp only [Greylag.four,hg]
  omega

def Limit (A : List (List (Box d))) (M : List (Box d)) (R : List (Sheet d)) :=
  2^d+groups A ≤ size A M+R.length+(R.length-2)

def Good (d : Nat) :=
  ∀ {A : List (List (Box d))} {M : List (Box d)} {R T : List (Sheet d)},
    Solid A → Drawn A T → Filled A M R → T.length+R.length≤3 → Limit A M R

theorem step_ready (ih : Good d) (hs : Solid V) (hd : Drawn V S) (ht : Filled V P Q)
    (hh : S.length+Q.length≤3) (hr : Ready Q) : Limit V P Q := by
  obtain ⟨F,hf,hg⟩ := exchange_bill hs hd
  have hw := four_mono (f:=fun u => 2^d+groups (descend u V))
    (g:=fun u => size (descend u V) (crop u P)+(child Q F u).length+
      ((child Q F u).length-2))
    (fun u => ih (solid_children hs u) (reduced hd u)
      (propagate ht (fun _ => Iff.rfl) hf u) (Nat.le_trans (children_fit hg Q u) hh))
  have c : Greylag.four (fun _ => 2^d) = 4*2^d := by simp only [Greylag.four];omega
  rw [four_add,four_add,four_add,step_cost,c,child_sum,sheet_total] at hw
  have := rounding hr hh hg
  have := hf.2
  unfold Limit
  rw [Nat.pow_succ]
  omega

end Ternary.Coot
