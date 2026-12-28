import Ternary.OilbirdPalette

/-! Pull a bound back through a common change of coordinates. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem carry_fill {r : Motion j} (c : Carries r) {R : List (Sheet j)}
    (h : Filled A M R) : Filled (moved r A) (M.map r.box) (R.map r.tag) := by
  intro w
  have y : mark w ∘ r.box=mark (r.wd w) := by
    funext b
    simp [mark,r.area]
  have x : vol w ∘ r.box=vol (r.wd w) := funext fun b => r.area b w
  rcases h (r.wd w) with ⟨e,t,u⟩|⟨C,t,u⟩|u
  · exact .inl ⟨_,List.mem_map.mpr ⟨e,t,rfl⟩,c e w u⟩
  · refine .inr (.inl ⟨_,List.mem_map.mpr ⟨C,t,rfl⟩,?_⟩)
    simpa [Flycatcher.Active,bit,total,x,y] using u
  exact .inr (.inr (by simpa [total,y] using u))

theorem move {X Y : Palette j} {r : Motion j} (p : Carries r)
    (t : ∀ a e, X a e → Y a (r.tag e)) (z : Bound Y) :
    Bound X := by
  intro A M R he hc hr h
  have e : Solid (moved r A) := by
    intro C a
    obtain ⟨B,b,rfl⟩ := List.mem_map.mp a
    exact even_move r (he _ b)
  have u : Cold Y (moved r A) := by
    intro C a f
    obtain ⟨B,b,rfl⟩ := List.mem_map.mp a
    obtain ⟨w,g,q⟩ := hc _ b (by rintro rfl;exact f rfl)
    exact ⟨_,t _ _ g,tail_form r q⟩
  have y (e) (m : e∈R.map r.tag) : Y true e := by
    obtain ⟨w,a,rfl⟩ := List.mem_map.mp m
    exact t _ _ (hr w a)
  have := z e u y (carry_fill p h)
  rwa [carry_groups,carry_cost,List.length_map] at this

end Ternary.Oilbird
