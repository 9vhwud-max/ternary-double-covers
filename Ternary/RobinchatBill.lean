import Ternary.RobinchatMissing

/-! Charging two lost-test sheets jointly to one undivided list. -/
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

theorem solo (h : Even L) : Solid [L] := by
  intro C hc
  rwa [List.mem_singleton.mp hc]

/-- All transitions use at most two fresh sheets. Their cost is met
by the actual ordinary list, even when no label class is even. -/
theorem bill (hs : Even B) (hd : Uses B S) (ho : Oppose S) (hp : Occupied B)
    (hh : S.length≤4) :
    ∃ F, Issue [B] F ∧ (cutSheets none S).length+F.length≤S.length := by
  have hs' (u : Cut) : groups (descend u [B])=Greylag.live (crop u B) := by
    simp [groups,descend]
  have hg : groups [B]=Greylag.live B := by simp [groups]
  by_cases hz : ∃ w, Triple B w
  · obtain ⟨z,hz⟩ := hz
    have hn := (no_full ho).1
    have hm := divide S
    have hl : Greylag.live (crop none B)=1 := by
      unfold Occupied at hp
      simp [Greylag.live,hp]
    refine ⟨lostTags S,⟨?_,?_⟩,Nat.le_of_eq hm⟩
    · rintro w ⟨⟨C,hc,ha⟩,hx⟩
      rw [List.mem_singleton.mp hc] at ha
      exact colour_sheet hd w (all_colours hs ha
        (fun hu => hx ⟨_,List.mem_map.mpr ⟨B,List.mem_cons_self,rfl⟩,hu⟩))
    simp only [hs',hg]
    have := three_children hz
    omega
  refine ⟨[],⟨?_,?_⟩,cut_bound S none⟩
  · rintro w ⟨⟨C,hc,ha⟩,hx⟩
    rw [List.mem_singleton.mp hc] at ha
    exact False.elim (hz ⟨w,all_colours hs ha
      (fun hu => hx ⟨_,List.mem_map.mpr ⟨B,List.mem_cons_self,rfl⟩,hu⟩)⟩)
  simp only [hs',hg,List.length_nil,Nat.add_zero]
  exact crop_live B

end Ternary.Robinchat
