import Ternary.PomarineDistinct

/-! A conflict of actual templates makes the star and two letters live. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

def lives (B : List (Box (d+1))) :=
  Greylag.four (fun u => Greylag.live (crop u B))

theorem lit {a : Box (d+1)} {i : Fin 3} (ha : a∈B) (he : a.1=.one i) :
    1≤Greylag.live (crop (some i) B) := by
  have h : ∀ v, shows (some v) (.one v)=1 := by decide
  have hu := crop_shows ha (some i)
  rwa [he,h] at hu

theorem three_lit (hp : Occupied B) (i j : Fin 3) (hi : i≠j)
    (he : 1≤Greylag.live (crop (some i) B)) (hf : 1≤Greylag.live (crop (some j) B)) :
    3≤lives B := by
  have hs : Greylag.live (crop none B)=1 := by
    unfold Occupied at hp
    simp [Greylag.live,hp]
  have all : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2 := by decide
  simp only [lives,Greylag.four]
  rcases all i with rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl <;> first | contradiction | omega

theorem first_slot (hd : Uses B S) (hn : ¬Unique B) :
    ∃ r : Motion (d+1), Direct r ∧ Oppose ((S.map widen).map r.tag) ∧
      Occupied (B.map r.box) ∧ 3≤lives (B.map r.box) := by
  have ex : ∃ a∈B, ∃ c∈B, Aligned (label a) (label c) ∧ label a≠label c := by
    apply Classical.byContradiction
    intro no
    exact hn (fun a ha c hc he => Classical.byContradiction (fun ne => no ⟨a,ha,c,hc,he,ne⟩))
  obtain ⟨a,ha,c,hc,he,ne⟩ := ex
  obtain ⟨r,hr,hcl⟩ := labelled_clash he ne
  have lab (u) (hu : u∈B) : r.tag (label u)∈(S.map widen).map r.tag := by
    obtain ⟨t,ht,hm⟩ := hd u hu
    rw [normalize hm]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩
  refine ⟨r,hr.1,⟨_,lab a ha,_,lab c hc,hcl⟩,?_⟩
  obtain ⟨i,j,hi,hj,hij⟩ := hcl
  have ma := List.mem_map_of_mem (f:=r.box) ha
  have mc := List.mem_map_of_mem (f:=r.box) hc
  have hp := singleton_used ma (r.fits _ _ (own a)) hi
  have h1 : (r.box a).1=.one i := by simpa [hi] using (r.fits _ _ (own a)).1
  have h2 : (r.box c).1=.one j := by simpa [hj] using (r.fits _ _ (own c)).1
  exact ⟨hp,three_lit hp _ _ hij (lit ma h1) (lit mc h2)⟩

end Ternary.Pomarine
