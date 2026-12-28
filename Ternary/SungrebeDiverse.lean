import Ternary.SungrebeAligned

/-! A cut shared by some but not all of the singleton patterns. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem one_bill (f : Fin 3 → Nat) (i : Fin 3) (h : ∀ j, j≠i → f j=0)
    (hi : f i≤1) : f 0+f 1+f 2 ≤ 1 := by
  rcases (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) i with rfl|rfl|rfl
  · rw [h 1 (by decide),h 2 (by decide)]; omega
  · rw [h 0 (by decide),h 2 (by decide)]; omega
  rw [h 0 (by decide),h 1 (by decide)]; omega

theorem mixed_bill (hk : S.length+Q.length≤4) (hl : Q.length≤3)
    (ho : Split Q) (hx : 1≤x) : Pay S Q x := by
  obtain ⟨⟨a,ha,he⟩,b,hb,hh⟩ := ho
  have hc := keeps_one ha he
  have hs := misses hb (u:=none) (by omega)
  have ht := (slot_count Q).2
  obtain ⟨i,hi⟩ := sole ha he
  intro F hf
  let g (u : Cut) : Nat := if u=none then 2-(Q.length-(cutSheets none Q).length)
    else if (cutSheets u Q).length<Q.length then 0 else 1
  refine ⟨g,?_,?_⟩
  · intro u
    cases u with
    | none =>
      have hn : (child Q F none).length=(cutSheets none Q).length+F.length := by
        simp [Flycatcher.child]
      simp only [Enough,g,ite_true]
      exact ⟨fun _ => by omega,by omega,by omega⟩
    | some v =>
      have hd := cut_bound S (some v)
      have hq := cut_bound Q (some v)
      simp only [Enough,g,Flycatcher.child,Option.some_ne_none,ite_false,List.append_nil]
      split <;> exact ⟨fun _ => by omega,by omega,by omega⟩
  have hh := one_bill (fun j => g (some j)) i
    (fun j hj => by simp [g,hi j hj]) (by simp [g];split <;> decide)
  have hn : g none=2-(Q.length-(cutSheets none Q).length) := by simp [g]
  unfold Greylag.four
  omega

end Ternary.Sungrebe
