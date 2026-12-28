import Ternary.OilbirdClique

/-! One fewer clique after taking an occurrence and its neighbours. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def FourApart (L : List (Box j)) :=
  ∃ b∈L, ∃ c∈L, ∃ x∈L, ∃ y∈L,
  ¬Meet b c ∧ ¬Meet b x ∧ ¬Meet b y ∧ ¬Meet c x ∧ ¬Meet x y ∧ ¬Meet c y

/-- Delete one whole clique and apply the two-clique decomposition
without ever assuming the remaining occurrences fill the cube. -/
theorem peel (hf : ¬Fork L) (hs : ¬FourApart L) (b : Box j) (hb : b∈L) :
    ∃ C R : List (Box j), AllMeet C ∧ Apart C R ∧ ¬Fork R ∧ ¬Scattered R ∧
      C≠[] ∧ C.length+R.length=L.length ∧ ∀ x, tally (C++R) x=tally L x := by
  classical
  have trans (u) (hu : u∈L) (v) (hv : v∈L) (w) (hw : w∈L)
      (p : Meet u v) (q : Meet v w) : Meet u w :=
    Classical.byContradiction (fun hn => hf ⟨u,hu,v,hv,w,hw,p,q,hn⟩)
  let p := fun x => decide (Meet b x)
  let C := L.filter p
  let R := L.filter (fun c => !(p c))
  have left (c) : c∈C ↔ c∈L ∧ Meet b c := by simp [C,p]
  have right (c) : c∈R ↔ c∈L ∧ ¬Meet b c := by simp [R,p]
  obtain ⟨hl,ht⟩ := cut_list L p
  refine ⟨C,R,?_,?_,?_,?_,?_,hl,fun x => (joined C R x).trans (ht x)⟩
  · intro u hu v hv
    have h := (left _).mp hu
    have w := (left _).mp hv
    exact trans u h.1 b hb v w.1 (meet_swap h.2) w.2
  · intro u hu v hv h
    have a := (left _).mp hu
    have t := (right _).mp hv
    exact t.2 (trans b hb u a.1 v t.1 a.2 h)
  · rintro ⟨u,x,v,y,w,z,h⟩
    exact hf ⟨u,((right _).mp x).1,v,((right _).mp y).1,w,((right _).mp z).1,h⟩
  · rintro ⟨u,x,v,y,w,z,h⟩
    obtain ⟨xu,ju⟩ := (right _).mp x
    obtain ⟨xv,jv⟩ := (right _).mp y
    obtain ⟨xw,jw⟩ := (right _).mp z
    exact hs ⟨b,hb,u,xu,v,xv,w,xw,ju,jv,jw,h⟩
  exact List.ne_nil_of_mem ((left _).mpr ⟨hb,meet_self _⟩)

end Ternary.Oilbird
