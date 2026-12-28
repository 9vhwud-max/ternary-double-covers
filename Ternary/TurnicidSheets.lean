import Ternary.TurnicidCost

/-! Closing the five-slot induction with at least one incoming sheet. -/
namespace Ternary.Turnicid
open Lower Chart
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem branch (ih : Mid d) (hs : Even B) (hd : Uses B S) (ht : Filled [B] P Q)
    (ho : Oppose S) (hh : S.length+Q.length≤5)
    {F : List (Sheet d)} (hf : Issue [B] F)
    (hg : (cutSheets none S).length+F.length≤S.length) (u : Cut) :
    Price [crop u B] (crop u P) (child Q F u) (charges Q F u) := by
  have he := even_crop hs u
  have hc := survive hd u
  have hp : Filled [crop u B] (crop u P) (child Q F u) :=
    propagate ht (fun _ => Iff.rfl) hf u
  have hn := children_fit hg Q u
  cases u with
  | none =>
    have hb := (no_full ho).1
    have hr := (slot_count Q).2
    have hv : (child Q F none).length=(cutSheets none Q).length+F.length := by
      simp [Flycatcher.child]
    rw [charges]
    split
    · exact unordered d he hc hp (by omega) ⟨fun _ => by omega,by omega,by omega⟩
    exact ih he hc hp (by omega) (by omega)
  | some v =>
    have hb := (no_full ho).1
    have hv := (no_full ho).2 v
    have hc' := cut_bound S none
    have hm := cut_bound Q (some v)
    have hy : (child Q F (some v)).length=(cutSheets (some v) Q).length := by
      simp [Flycatcher.child]
    apply unordered d he hc hp (by omega)
    simp only [Enough,hy,charges,atLetter]
    split <;> exact ⟨fun _ => by omega,by omega,by omega⟩

theorem with_sheets (ih : Mid d) (hs : Even B) (hd : Uses B S) (ht : Filled [B] P Q)
    (ho : Oppose S) (hp : Occupied B) (hh : S.length+Q.length≤5) (hq : 1≤Q.length) :
    Price [B] P Q Q.length := by
  obtain ⟨F,hf,hg⟩ := bill hs hd ho hp (by omega)
  have hw := four_mono (f:=fun u => 2^d+groups (descend u [B]))
    (g:=fun u => size (descend u [B]) (crop u P)+(child Q F u).length+charges Q F u)
    (branch ih hs hd ht ho hh hf hg)
  have he : Greylag.four (fun _ => 2^d) = 4*2^d := by simp only [Greylag.four];omega
  rw [four_add,four_add,four_add,step_cost,he,child_sum,sheet_total] at hw
  have := spend ho hh hq hg
  have := hf.2
  unfold Price
  rw [Nat.pow_succ]
  omega

end Ternary.Turnicid
