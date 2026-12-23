import Ternary.NettleCross

/-! Three simultaneous equality cases in the last-axis cut. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {B : Fin 3 → List (Box 3)} {L : List (Box 4)}

def tri (A : List (Box 3)) := Xij A 0 1 + Xij A 0 2 + Xij A 1 2

def top (B : Fin 3 → List (Box 3)) : Prop :=
    sum3 (fun w => C (B w) 0) = 6 ∧ sum3 (fun w => Xi (B w) 0) = 0 ∧
    sum3 (fun w => Xi (B w) 1) = 0 ∧ sum3 (fun w => Xi (B w) 2) = 0 ∧
    sum3 (fun w => Xij (B w) 0 1) = 8 ∧ sum3 (fun w => tri (B w)) = 21

theorem top_data (h : Modular L) (r : remnant (table L)) :
    top (restrictList L 3) ∧ ∀ w, C (restrictList L 3 w) 0 ≤ 3 := by
  have m : total3 (restrictList L 3) =
      Xylem.mass (l430 (table L)) (l431 (table L)) := margins h 3
  have cap (w : Fin 3) : C (restrictList L 3 w) 0 ≤
      c30 (add (l430 (table L)) (l431 (table L))) := by
    rw [← freq_zero]
    exact Joint.cap L 3 _ w
  refine ⟨?_,?_⟩
  · rcases r with e|e <;> rw [e] at m
    · change total3 (restrictList L 3) = shape 6 0 0 8 0 3 10 10 at m
      simp only [total3,shape,Prod.mk.injEq,sum3,P0] at m
      simp only [top,tri,sum3]; omega
    · change total3 (restrictList L 3) = shape 6 0 0 8 0 9 4 10 at m
      simp only [total3,shape,Prod.mk.injEq,sum3,P0] at m
      simp only [top,tri,sum3]; omega
  intro w
  have := cap w
  rcases r with e|e <;> rw [e] at this <;> exact this

private theorem no_three (a b c : Nat) (ha : a=0 ∨ a=3 ∨ a=4)
    (hb : b=0 ∨ b=3 ∨ b=4) (hc : c=0 ∨ c=3 ∨ c=4) (eq : a+b+c=8) :
    a≠3 ∧ b≠3 ∧ c≠3 := by omega

theorem all_arms (h : ∀ w, Modular (B w)) (sz : top B) (cap : ∀ w, C (B w) 0 ≤ 3) :
    ∀ w, arm (B w) := by
  obtain ⟨a,i,j,k,p,q⟩ := sz
  simp only [sum3] at a i j k p q
  have lo (w) : C (B w) 0 ≤ 2 := by
    have := even0 (h w)
    have := cap w
    omega
  have at_w (w : Fin 3) : C (B w) 0=2 ∧ Xi (B w) 0=0 ∧
      Xi (B w) 1=0 ∧ Xi (B w) 2=0 := by
    have := lo 0; have := lo 1; have := lo 2
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have cond (w : Fin 3) : 7 ≤ tri (B w) ∧
      (tri (B w)=7 → perm034 (Xij (B w) 0 1) (Xij (B w) 0 2) (Xij (B w) 1 2)) := by
    have g := test3 (h w)
    rw [raw_view] at g
    obtain ⟨eo,ei,ej,ek⟩ := at_w w
    simp only [gate3,view,shape,c30,eo,ei,ej,ek] at g
    exact seven g
  have pm (w : Fin 3) : perm034 (Xij (B w) 0 1) (Xij (B w) 0 2) (Xij (B w) 1 2) := by
    apply (cond w).2
    have := (cond 0).1; have := (cond 1).1; have := (cond 2).1
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have allowed (w : Fin 3) : Xij (B w) 0 1 = 0 ∨ Xij (B w) 0 1 = 3 ∨ Xij (B w) 0 1 = 4 := by
    have := pm w
    unfold perm034 at this
    omega
  have no := no_three _ _ _ (allowed 0) (allowed 1) (allowed 2) p
  intro w
  obtain ⟨ea,ei,ej,ek⟩ := at_w w
  refine ⟨ea,ei,ej,ek,pm w,?_⟩
  rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl
  · exact no.1
  · exact no.2.1
  · exact no.2.2

end Ternary.Nettle
