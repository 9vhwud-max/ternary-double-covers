import Ternary.SungrebePure

/-! Light sheet states and common-pattern clashes. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem light (hk : S.length+Q.length≤4) (hl : Q.length≤1)
    (hp : 1≤(cutSheets none S).length) : Pay S Q x := by
  intro F hf
  let g (u : Cut) : Nat := if u=none then 1-total Q extra else 0
  have hr := (slot_count Q).2
  refine ⟨g,?_,?_⟩
  · intro u
    have ha := children_fit hf Q u
    cases u with
    | none =>
      have h4 : (cutSheets none S).length+(child Q F none).length+total Q extra≤4 := by
        rw [Flycatcher.child,ite_eq_left rfl,List.length_append]
        omega
      simp only [Enough,g,ite_true]
      exact ⟨fun _ => by omega,by omega,by omega⟩
    | some v =>
      have hc := cut_bound Q (some v)
      simp only [Flycatcher.child,Enough,Option.some_ne_none,ite_false,List.append_nil]
      exact ⟨fun _ => by omega,by omega,by omega⟩
  simp [Greylag.four,g]
  omega

theorem count_open (Q : List (Sheet (d+1))) (ho : Oppose Q) (hu : Uniform Q) :
    total Q extra=0 := by
  apply nothing_extra
  intro e he hn
  have := all_pinned hu ho _ he
  simp [hn,admits] at this

theorem block (hk : S.length+Q.length≤4) (hl : 2≤Q.length) (hh : Q.length≤3)
    (ho : Oppose Q) (hu : Uniform Q) (hx : 1≤x) : Pay S Q x := by
  intro F _
  let g (u : Cut) : Nat := if u=none then 2 else 0
  refine ⟨g,?_,?_⟩
  · intro u
    cases u with
    | none =>
      exact ⟨fun _ => .inr ⟨twins_next hu ho hl,Nat.le_refl 2⟩,fun _ => by simp [g],
        fun _ _ => by simp [g]⟩
    | some v =>
      have hc := (no_full ho).2 v
      have ht := cut_bound S (some v)
      simp only [Flycatcher.child,Enough,Option.some_ne_none,ite_false,List.append_nil]
      exact ⟨fun _ => by omega,by omega,by omega⟩
  simp [Greylag.four,g,count_open Q ho hu]
  omega

end Ternary.Sungrebe
