import Ternary.OilbirdSharp

/-! A recursive ceiling price for a set of suffix windows. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


abbrev Region (j : Nat) := Window j → Prop

/-- The terminal price is a bit. At a split only the sum of
the four child prices matters. -/
noncomputable def bill : {j : Nat} → Region j → Nat
  | 0, Z => if Z () then 1 else 0
  | k+1, Z => (Greylag.four (fun u => bill (j:=k) (fun w => Z (u,w)))+1)/2

theorem up (Z : Region (j+1)) :
    Greylag.four (fun u => bill (j:=j) (fun w => Z (u,w))) ≤ 2*bill Z := by
  rw [bill];omega

theorem down {Z : Region (j+1)} {n : Nat}
    (h : Greylag.four (fun u => bill (j:=j) (fun w => Z (u,w))) ≤ 2*n) :
    bill Z≤n := by
  rw [bill];omega

theorem no_charge (j : Nat) : bill (j:=j) (fun _ => False)=0 := by
  induction j with
  | zero => simp [bill]
  | succ j ih => rw [bill];simp only [Greylag.four,ih]

theorem restrict {Y Z : Region j} (h : ∀ w, Y w → Z w) : bill Y ≤ bill Z := by
  induction j with
  | zero => have := h ();simp only [bill];split <;> split <;> grind
  | succ j ih =>
    exact down (Nat.le_trans (four_mono (fun u => ih (fun w => h (u,w)))) (up Z))

theorem add {Y Z : Region j} :
    bill (fun w => Y w ∨ Z w) ≤ bill Y+bill Z := by
  induction j with
  | zero => simp only [bill];split <;> split <;> split <;> grind
  | succ j ih =>
    apply down
    have h := four_mono (fun u => ih (Y:=fun w => Y (u,w)) (Z:=fun w => Z (u,w)))
    rw [four_add] at h
    have := up Y
    have := up Z
    omega

theorem free_of_empty {Z : Region j} (g : ∀ w, ¬ Z w) : bill Z=0 := by
  have := restrict (Z:=fun _ => False) (fun w => g w)
  rw [no_charge] at this
  omega

end Ternary.Pratincole
