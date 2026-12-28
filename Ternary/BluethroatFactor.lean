import Ternary.BluethroatDelete

/-! A fixed singleton slot exactly doubles the parity mass. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

variable {v : Fin 3}

theorem same_letters (h : ∀ b∈L, axis b i=.one v) (u : Fin 3) :
    restrictList L i u =
      if u=v then L.map (fun b => shrink b i) else [] := by
  by_cases k : u=v
  · rw [ite_eq_left k,restrictList]
    apply congrArg (List.map _)
    exact List.filter_eq_self.mpr (fun b m => by simp [h b m,Side.hit,k])
  rw [ite_eq_right k,restrictList]
  have e : L.filter (fun x => decide ((axis x i).hit u=1))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b m
    have y := List.mem_filter.mp m
    simp [h b y.1,Side.hit,k] at y
  rw [e];rfl

theorem letter_length (h : ∀ b∈L, axis b i=.one v) :
    (restrictList L i v).length=L.length := by
  rw [same_letters h,ite_eq_left rfl,List.length_map]

theorem star_is_letter (h : ∀ b∈L, axis b i=.one v) (w : Window d) :
    bit L (KiteFace.star i w)=bit (restrictList L i v) w := by
  rw [←LimeHue.fixedBit]
  unfold bit
  have u : total L (vol (KiteFace.star i w))=
      total L (vol (extendAt w i (some v))) := by
    unfold total;apply congrArg List.sum
    apply List.map_congr_left;intro b m
    rw [KiteFace.free,LimeHue.fixedVol,h b m]
    simp only [(by decide : ∀ v, size (.one v)=1) v]
    simp [Side.hit]
  rw [u]

theorem factor (h : ∀ b∈L, axis b i=.one v) :
    CometCore.weight L=2*CometCore.weight (restrictList L i v) := by
  have z : CometCore.weight ([] : List (Box d))=0 := by
    have p : Twice ([] : List (Box d)) := fun _ => .inl rfl
    have y := (Shearwater.twelve d _ p (by simp)).1
    simpa using y
  rw [LimeHue.splitWeight L i]
  have u := funext (star_is_letter h)
  rw [u]
  change CometCore.weight (restrictList L i v)+_=_
  simp only [sum3,same_letters h]
  rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;> simp [z,Nat.two_mul]

end Ternary.Bluethroat
