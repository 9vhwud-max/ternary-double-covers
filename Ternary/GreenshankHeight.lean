import Ternary.GreenshankSpectrum

/-! Choosing the most heavily covered point separately for each group. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {A : List (List (Box d))} {V : List (List (Box (d+1)))}

def top : {d : Nat} → (Point d → Nat) → Nat
  | 0, f => f ()
  | d+1, f =>
      let g := fun a : Fin 3 => top (d:=d) (fun x => f (a,x))
      max (max (g 0) (g 1)) (g 2)

theorem top_hit (f : Point d → Nat) : ∃ x, top f=f x := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    let g (a : Fin 3) := top (d:=d) (fun x => f (a,x))
    have h : ∃ a, max (max (g 0) (g 1)) (g 2) = g a := by
      by_cases u : g 2≤max (g 0) (g 1)
      · by_cases v : g 0≤g 1
        · exact ⟨1,by omega⟩
        exact ⟨0,by omega⟩
      exact ⟨2,by omega⟩
    obtain ⟨a,e⟩ := h
    obtain ⟨x,w⟩ := ih (fun x => f (a,x))
    exact ⟨(a,x),e.trans w⟩

theorem top_ge (f : Point d → Nat) (x : Point d) : f x ≤ top f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨a,x⟩ := x
    have h := ih (fun x => f (a,x)) x
    have v : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) a
    simp only [top]
    rcases v with rfl|rfl|rfl
    · exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans h (Nat.le_max_right _ _)

def height (L : List (Box d)) := top (peakAt L)

theorem height_step (e : Even B) :
    2*height B ≤ Greylag.four (fun u => height (crop u B)) := by
  obtain ⟨⟨i,x⟩,h⟩ := top_hit (peakAt B)
  unfold height
  rw [h]
  exact Nat.le_trans (pinch e i x) (four_mono fun _ => top_ge _ _)

theorem height_drop (p : Pure B) : height (crop none B)=0 := by
  obtain ⟨x,h⟩ := top_hit (peakAt (crop none B))
  unfold height
  rw [h,star_drop p]
  simp [peakAt,live,tally]

theorem height_live (L : List (Box d)) : live L ≤ height L :=
  Nat.le_trans (Nat.le_max_left _ _) (top_ge (peakAt L) (origin d))

end Ternary.Greenshank
