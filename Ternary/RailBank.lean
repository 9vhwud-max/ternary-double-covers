import Ternary.RailTable

/-! The cost of lines and pairs, including the exceptional edge of weight three. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

open Wagtail (line line_total)

set_option maxHeartbeats 2600000 in
theorem arms_eq (a : Four i j k l) :
    arm i j k l = fun b => line l b + pair i l b + pair j l b + pair k l b := by
  funext b
  have := four_wide a b
  unfold arm strand residual line pair width at *
  rcases wide_bit b l with x|x <;> rcases wide_bit b i with y|y <;>
    rcases wide_bit b j with z|z <;> rcases wide_bit b k with w|w <;>
    simp only [x,y,z,w] at * <;> grind

set_option maxHeartbeats 3400000 in
theorem arm_mass (L : List (Box d)) (a : Four i j k l) :
    tray L (arm i j k l) i j k=Xi L l+2*Xij L i l+2*Xij L j l+2*Xij L k l := by
  rw [tray_formula,←line_total,←Sora.pair_total L a.il,←Sora.pair_total L a.jl,
    ←Sora.pair_total L a.kl]
  simp only [←total_scale,←total_plus]
  apply same; intro b _
  have := four_wide a b
  unfold arm strand residual line pair width at *
  rcases wide_bit b l with x|x <;> rcases wide_bit b i with y|y <;>
    rcases wide_bit b j with z|z <;> rcases wide_bit b k with w|w <;>
    simp only [x,y,z,w] at * <;> grind

theorem spent_upper (L : List (Box d)) (a : Four i j k l) :
    3*mass (spent L i j k l) ≤ Xi L l+2*Xij L i l+2*Xij L j l+2*Xij L k l := by
  rw [←arm_mass L a,←times]
  apply mono; intro v w u
  unfold spent; omega

def Soft (L : List (Box d)) :=
  ∀ {i l : Fin d}, i≠l → Xi L l=0 → Xij L i l=3 → ∀ v, freqAt L (pair i l) i v ≤ 2

def oldPrice (b x y z : Nat) :=
  if b=0 ∧ (x=3 ∧ y=0 ∧ z=0 ∨ x=0 ∧ y=3 ∧ z=0 ∨ x=0 ∧ y=0 ∧ z=3) then 0
  else (b+2*x+2*y+2*z)/3

theorem cells_bound (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    cells L F i j k v w u ≤ freqAt L F i v :=
  Nat.le_trans (cells_sub L F i j k v w u) (face_sub L F i j v w)

theorem cells_total (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    cells L F i j k v w u ≤ total L F :=
  Nat.le_trans (cells_bound L F i j k v w u) (freq_sub L F i v)

theorem old_bound (H : Soft L) (a : Four i j k l) :
    mass (spent L i j k l) ≤ oldPrice (Xi L l) (Xij L i l) (Xij L j l) (Xij L k l) := by
  unfold oldPrice
  split
  · next h =>
    have t (v w u) : spent L i j k l v w u=0 := by
      have e {F : Box d → Nat} (s : total L F=0) : cells L F i j k v w u=0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (cells_total ..) (Nat.le_of_eq s))
      rcases h with ⟨p,t⟩
      unfold spent
      rw [arms_eq a,cell_add,cell_add,cell_add,e (F:=line l) p]
      have x := Sora.pair_total L a.il
      have y := Sora.pair_total L a.jl
      have z := Sora.pair_total L a.kl
      rcases t with ⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩
      · rw [e (y.trans s),e (z.trans t)]
        have := H a.il p r v
        have := cells_bound L (pair i l) i j k v w u; omega
      · rw [e (x.trans r),e (z.trans t),cells12]
        have := H a.jl p s w
        have := cells_bound L (pair j l) j i k w v u; omega
      · rw [e (x.trans r),e (y.trans s)]
        have g : cells L (pair k l) i j k v w u=cells L (pair k l) k i j u v w := by
          unfold cells; rw [face_flip]; exact cells12 ..
        rw [g]
        have := H a.kl p t u
        have := cells_bound L (pair k l) k i j u v w; omega
    simp only [mass,sum3,t,Nat.add_zero]; exact Nat.le_refl _
  · have := spent_upper L a; omega

end Ternary.Rail
