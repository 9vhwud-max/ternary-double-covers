import Ternary.PratincoleLayer

/-! Static sharing on the unfiltered projections suffices at every prefix. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem private_ok (hs : Solid V) {U : Region j} (hu : bill U≤1) (h : Desk V U) :
    2*groups V+bill (Lost V) ≤ Greylag.four (fun u => groups (descend u V))+1 := by
  have hl : bill (Lost V) ≤ bill (display V U) := by
    apply restrict
    rintro w ⟨⟨B,hb,hc⟩,hp⟩
    exact .inr ⟨B,hb,all_colours (hs _ hb) hc
      (fun ha => hp ⟨_,List.mem_map.mpr ⟨B,hb,rfl⟩,ha⟩)⟩
  have := layer h
  omega

theorem lift_triple {C : List (Box (j+1))} (hb : B ⊆ C) {w : Window j}
    (h : Triple B w) : Triple C w := by
  intro a
  obtain ⟨b,hm,hx,hw⟩ := h a
  exact ⟨b,hb hm,hx,hw⟩

theorem reserve {E : List (List (Box j))} (h : Share E) (hs : Solid A)
    (hk : ∀ B∈A, ∃ C∈E, B ⊆ C) : within A (mail A) := by
  induction j with
  | zero => trivial
  | succ d ih =>
    obtain ⟨⟨U,hu,hv⟩,ht⟩ := h
    rw [mail,within]
    refine ⟨private_ok hs hu ?_,?_⟩
    · intro B hb
      obtain ⟨C,hc,he⟩ := hk B hb
      obtain ⟨Y,hy,hm⟩ := hv C hc
      exact ⟨Y,hy,fun w hw => hm w (lift_triple he hw)⟩
    intro u
    apply ih ht (solid_children hs u)
    intro L hl
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hl
    obtain ⟨C,hc,hg⟩ := hk B hb
    exact ⟨_,List.mem_map.mpr ⟨C,hc,rfl⟩,crop_sub hg u⟩

theorem broadcast (h : DawnMix.Mixed A.flatten M) (he : Solid A)
    (ha : Share A) : 2^j+groups A ≤ A.flatten.length+M.length :=
  posted h he (reserve ha he (fun B hb => ⟨B,hb,fun _ h => h⟩))

end Ternary.Pratincole
