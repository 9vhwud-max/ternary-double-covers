import Ternary.PetroniaProject

/-! Counting the original labels retained before suffix identification. -/
namespace Ternary.Petronia
open Lower Chart
set_option maxHeartbeats 2710000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem keeps_three {a b c : Sheet (d+1)} (ha : a∈Q) (hb : b∈Q) (hc : c∈Q)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : admits none a.1=1) (k : admits none b.1=1) (l : admits none c.1=1) :
    3≤(cutSheets none Q).length := by
  induction Q with
  | nil => cases ha
  | cons e Q ih =>
    rw [cutSheets]
    rcases List.mem_cons.mp ha with rfl|ha'
    · have hx := keeps_two ((List.mem_cons.mp hb).resolve_left (Ne.symm hab))
        ((List.mem_cons.mp hc).resolve_left (Ne.symm hac)) hbc k l
      rw [ite_eq_left h,List.length_cons]
      omega
    rcases List.mem_cons.mp hb with rfl|hb'
    · have hx := keeps_two ha' ((List.mem_cons.mp hc).resolve_left (Ne.symm hbc)) hac h l
      rw [ite_eq_left k,List.length_cons]
      omega
    rcases List.mem_cons.mp hc with rfl|hc'
    · have hx := keeps_two ha' hb' hab h k
      rw [ite_eq_left l,List.length_cons]
      omega
    have := ih ha' hb' hc'
    split
    · rw [List.length_cons]; omega
    assumption

theorem shown_one {a : Box (d+1)} {i : Fin 3} (he : (label a).1=some (.one i)) :
    a.1=.one i := by
  have hx : ∀ s : Side, lid s=some (.one i) → s=.one i := by
    clear he;intro s; cases s <;> rename_i j <;> revert i j <;> decide
  exact hx a.1 he

theorem only_two {a z : Box (d+1)} (hd : Uses B S) (ha : a∈B) (hz : z∈B)
    (hc : Clash (label a) (label z)) (hl : (cutSheets none S).length≤2) :
    TwoHeads B a z := by
  obtain ⟨i,j,hi,hj,hij⟩ := hc
  have hai : shows none a.1=1 := by rw [shown_one hi];exact star_one i
  have hzj : shows none z.1=1 := by rw [shown_one hj];exact star_one j
  have hn : label a≠label z := by
    intro hh;rw [hh,hj] at hi;simp at hi;exact hij hi.symm
  intro t ht hk
  obtain ⟨A,hA,hm⟩ := hd _ ha
  obtain ⟨Z,hZ,hp⟩ := hd _ hz
  obtain ⟨E,hE,hq⟩ := hd _ ht
  rw [normalize hm,normalize hp] at hn
  rw [normalize hm,normalize hp,normalize hq]
  by_cases he : A=E
  · exact .inl (congrArg widen he)
  by_cases he' : Z=E
  · exact .inr (congrArg widen he')
  have := keeps_three hA hZ hE (fun e => hn (congrArg widen e)) he he'
    (marked_head hm hai) (marked_head hp hzj) (marked_head hq hk)
  omega

end Ternary.Petronia
