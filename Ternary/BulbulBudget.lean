import Ternary.BulbulFlow

/-! The exceptional colour never needs a second allowance. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem pay_letters (c : Clean B) (q : Three B) (a : Nat) :
    Greylag.four (fun u => slack (crop u B) (if u=none then 1 else a)) ≤ 1 := by
  have p (v : Fin 3) := free_full (all_letters q c v) a
  simpa [Greylag.four,p] using small (crop none B) 1

theorem two_paid (l : a≤1) (B : List (Box (d+1))) :
    Greylag.four (fun u => slack (crop u B) (if u=none then 0 else a)) ≤
      2*slack B a+1 := by
  have z := small (crop none B) 0
  have x := small (crop (some 0) B) a
  have y := small (crop (some 1) B) a
  have t := small (crop (some 2) B) a
  simp only [Greylag.four,reduceCtorEq,ite_true,ite_false]
  by_cases f : Full B
  · obtain ⟨i,p⟩ := two_letters f
    have b (j : Fin 3) (e : j≠i) := free_full (p j e) a
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · have := b 1 (by decide);have := b 2 (by decide); omega
    · have := b 0 (by decide);have := b 2 (by decide); omega
    · have := b 0 (by decide);have := b 1 (by decide); omega
  rw [show slack B a=a from ite_eq_right f]
  omega

theorem select (e : Even B) (g : Back B U V k a) (c : Clean B) (l : a≤1) :
    ∃ b : Cut → Nat, (∀ u, b u≤1) ∧
      (∀ u, Back (crop u B) (crop u U) (crop u V) k (b u)) ∧
      Greylag.four (fun u => slack (crop u B) (b u)) ≤ 2*slack B a+1 := by
  by_cases q : Three B
  · refine ⟨fun u => if u=none then 1 else a,fun u => ?_,?_,?_⟩
    · cases u <;> simp [l]
    · rintro (_|v)
      · exact star1 e g c
      · exact back_letter g v
    exact Nat.le_trans (pay_letters c q a) (Nat.le_add_left _ _)
  refine ⟨fun u => if u=none then 0 else a,fun u => ?_,?_,two_paid l B⟩
  · cases u <;> simp [l]
  · rintro (_|v)
    · exact star0 e g q
    · exact back_letter g v

end Ternary.Bulbul
