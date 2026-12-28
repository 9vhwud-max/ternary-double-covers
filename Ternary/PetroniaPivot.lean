import Ternary.PetroniaCount

/-! Choosing a defect rather than an arbitrary colour clash. -/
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

def Tight (B : List (Box (d+1))) (S : List (Sheet (d+1))) :=
  (cutSheets none S).length≤2 → ∃ e, Uses (crop none B) [e]

theorem fixed_sheet {a : Box (d+1)} {t : Sheet (d+1)} {i : Fin 3}
    (hm : Matches t a) (hi : (label a).1=some (.one i)) : t.1=some (.one i) := by
  rw [normalize hm] at hi
  simp only [widen] at hi
  split at hi
  · exact hi
  cases hi

theorem at_front {D : List (Box (d+1))} {a z : Box (d+1)}
    (hd : Uses B S) (hD : D ⊆ B) (hs : Even D) (ha : a∈D) (hz : z∈D)
    (hc : Clash (label a) (label z)) (hal : Aligned (label a) (label z))
    (hn : ¬Even (D.filter (like a))) :
    Oppose S ∧ Occupied B ∧ 3≤lives B ∧ Tight B S := by
  obtain ⟨e,he,hm⟩ := hd _ (hD ha)
  obtain ⟨f,hf,hg⟩ := hd _ (hD hz)
  obtain ⟨i,j,hi,hj,hij⟩ := hc
  have hp := singleton_used (hD ha) hm (fixed_sheet hm hi)
  refine ⟨⟨e,he,f,hf,i,j,fixed_sheet hm hi,fixed_sheet hg hj,hij⟩,hp,
    three_lit hp _ _ hij (lit (hD ha) (shown_one hi)) (lit (hD hz) (shown_one hj)),?_⟩
  intro hl
  have hc : Clash (label a) (label z) := ⟨i,j,hi,hj,hij⟩
  have ht := only_two hd (hD ha) (hD hz) hc hl
  have hh := coincide hs hc hal (fun _ h => ht _ (hD h)) hn
  refine ⟨label a.2,?_⟩
  intro t hu
  obtain ⟨b,hb,hb',rfl⟩ := retained hu
  have heq : label a.2=label b.2 := by
    rcases ht _ hb hb' with h|h
    · exact congrArg (fun e : Sheet (d+1) => e.2) h
    exact hh.trans (congrArg (fun e : Sheet (d+1) => e.2) h)
  exact ⟨_,List.mem_cons_self,by rw [heq];exact own _⟩

/-- If separate label classes do not suffice, a conflict can be
chosen so that two surviving slots compress to a single label. -/
theorem pivot (hs : Even B) (hd : Uses B S) :
    Sorted B ∨ ∃ r : Motion (d+1), Direct r ∧ Oppose (S.map r.tag) ∧
      Occupied (B.map r.box) ∧ 3≤lives (B.map r.box) ∧ Tight (B.map r.box) (S.map r.tag) := by
  rcases classify hs with h|⟨D,hD,he,b,hb,c,hc,hal,hdiff,hn⟩
  · exact .inl h
  obtain ⟨r,hr,hcl⟩ := location hal hdiff
  have hu := hr.stable.2 _ _ hal
  rw [←hr.lab,←hr.lab] at hcl hu
  have hm : D.map r.box ⊆ B.map r.box := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (hD ht)
  exact .inr ⟨r,hr.stable.1,at_front (turn r hd) hm (even_move r he)
    (List.mem_map_of_mem hb) (List.mem_map_of_mem hc) hcl hu (still_bad hr hn)⟩

end Ternary.Petronia
