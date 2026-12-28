import Ternary.RobinchatBill

/-! Closing the four-slot price at an actual conflict. -/
namespace Ternary.Robinchat
open Lower Chart
set_option maxHeartbeats 2680000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- A conflict removes at least one ordinary slot at each letter.
The star retains two, so it receives at most two sheets. -/
theorem balance (ho : Oppose S) (hk : S.length+Q.length≤4)
    (hx : Enough S.length Q x) : Pay S Q x := by
  intro F hf
  obtain ⟨h2,hv⟩ := no_full ho
  let g (u : Cut) : Nat := if u=none then 1-total Q extra else 0
  have hr := (slot_count Q).2
  refine ⟨g,?_,?_⟩
  · intro u
    cases u with
    | none =>
      have h4 : (cutSheets none S).length+(child Q F none).length+total Q extra≤4 := by
        rw [Flycatcher.child,ite_eq_left rfl,List.length_append]
        omega
      simp only [Enough,g,ite_true]
      exact ⟨fun _ => by omega,by omega,by omega⟩
    | some v =>
      have ht := hv v
      have hb := cut_bound S none
      have hc := cut_bound Q (some v)
      simp only [Flycatcher.child,Enough,Option.some_ne_none,ite_false,List.append_nil]
      exact ⟨fun _ => by omega,by omega,by omega⟩
  have hh := hx.2.2
  have hb := cut_bound S none
  simp [Greylag.four,g]
  by_cases hn : Q.length=2
  · have := hh hn (by omega);omega
  omega

def Allowed (d : Nat) :=
  ∀ {L M : List (Box d)} {T R : List (Sheet d)} {x : Nat},
    Even L → Uses L T → Filled [L] M R → T.length+R.length≤4 →
    Enough T.length R x → Price [L] M R x

theorem opposed (ih : Allowed d) (hs : Even B) (hd : Uses B S) (ht : Filled [B] P Q)
    (hh : S.length+Q.length≤4) (hx : Enough S.length Q x) (ho : Oppose S)
    (hp : Occupied B) : Price [B] P Q x := by
  obtain ⟨F,hf,hg⟩ := bill hs hd ho hp (by omega)
  obtain ⟨g,he,hn⟩ := balance ho hh hx F hg
  have hw := four_mono (f:=fun u => 2^d+groups (descend u [B]))
    (g:=fun u => size (descend u [B]) (crop u P)+(child Q F u).length+g u)
    (fun u => ih (even_crop hs u) (survive hd u)
      (propagate ht (fun _ => Iff.rfl) hf u) (Nat.le_trans (children_fit hg Q u) hh) (he u))
  have c : Greylag.four (fun _ => 2^d) = 4*2^d := by simp only [Greylag.four];omega
  rw [four_add,four_add,four_add,step_cost,c,child_sum,sheet_total] at hw
  have := hf.2
  unfold Price
  rw [Nat.pow_succ]
  omega

end Ternary.Robinchat
