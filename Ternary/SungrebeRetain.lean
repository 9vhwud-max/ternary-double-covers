import Ternary.SungrebeTwin

/-! A conflict retains two sheets at the star but not all at any letter. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem keeps_one {a : Sheet (d+1)} (ha : a∈Q) (h : admits none a.1=1) :
    1≤(cutSheets none Q).length :=
  List.length_pos_of_mem (cut_mem.mpr ⟨a,ha,h,rfl⟩)

theorem keeps_two {a b : Sheet (d+1)} (ha : a∈Q) (hb : b∈Q) (hn : a≠b)
    (h : admits none a.1=1) (k : admits none b.1=1) :
    2≤(cutSheets none Q).length := by
  induction Q with
  | nil => cases ha
  | cons c Q ih =>
    rw [cutSheets]
    rcases List.mem_cons.mp ha with rfl|ha'
    · have hx := keeps_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hn)) k
      rw [ite_eq_left h,List.length_cons]
      omega
    rcases List.mem_cons.mp hb with rfl|hb'
    · have hx := keeps_one ha' h
      rw [ite_eq_left k,List.length_cons]
      omega
    have := ih ha' hb'
    split
    · rw [List.length_cons]; omega
    assumption

theorem no_full (ho : Oppose Q) :
    2≤(cutSheets none Q).length ∧
    ∀ v, (cutSheets (some v) Q).length<Q.length := by
  obtain ⟨a,ha,b,hb,i,j,hi,hj,hn⟩ := ho
  have hh : a≠b := by
    rintro rfl
    rw [hi] at hj
    simp at hj
    exact hn hj
  refine ⟨keeps_two ha hb hh (by rw [hi];exact star_one i) (by rw [hj];exact star_one j),?_⟩
  intro v
  have hx : ∀ x y : Fin 3, x≠y → admits (some x) (some (.one y))≠1 := by decide
  by_cases h : v=i
  · subst v
    exact misses hb (by rw [hj]; exact hx i j hn)
  exact misses ha (by rw [hi]; exact hx v i h)

/-- In the presence of a singleton, only its letter can keep all sheets. -/
theorem sole {a : Sheet (d+1)} (ha : a∈Q) (h : admits none a.1=1) :
    ∃ x : Fin 3, ∀ y : Fin 3, y≠x → (cutSheets (some y) Q).length<Q.length := by
  obtain ⟨i,hi⟩ := pinned h
  refine ⟨i,?_⟩
  intro v hn
  have hx : ∀ x y : Fin 3, x≠y → admits (some x) (some (.one y))≠1 := by decide
  exact misses ha (by rw [hi];exact hx _ _ hn)

end Ternary.Sungrebe
