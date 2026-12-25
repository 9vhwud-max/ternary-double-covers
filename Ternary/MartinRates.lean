import Ternary.MartinBranches

/-! The same d minus two slope holds at nine. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

variable {A : List (Box 9)} {x y : Fin 9} {z : Fin 9 → Z} {π : Fin 9 → Fin 9}
theorem assets_nine (H : Hub A x z) :
    plane (seen A x)+sumT (reserveAt A)+7*mass A red+
      (4*degree A heavy x+2*degree A unit x+4*degree A two x) ≤
    14*C A 2+8*mass A heavy+mass A two := by
  have w (p : Nat) : 8*present p+9*pot p+7*red p ≤
      7*p+2*pot p+8*heavy p+unit p+two p := by
    unfold pot rate present red heavy unit two; grind
  have t := sumI_mono fun i => sumI_mono fun j => w (Xij A i j)
  simp only [sumI_add,sumI_mul,sum_Xij] at t
  change 8*mass A present+9*mass A pot+7*mass A red ≤
    7*(2*C A 2)+2*mass A pot+8*mass A heavy+mass A unit+mass A two at t
  have := seen_mass A x
  have := reserve_sum A
  have := split_present A x
  have := unit_mass H
  omega

theorem aggregate (H : Hub A x z) (F : Routing A x π) (c : C A 2≤33) :
    8*mass A heavy+mass A two+2*sumT (credit A)+8 ≤
      72+7*mass A red+2*sumT (due A)+
        (4*degree A heavy x+2*degree A unit x+4*degree A two x)+4 := by
  have t : sumI (request A x)≤sumI (return9 A x)+4 := by
    by_cases p : degree A unit x≤2
    · exact sparse H F p
    exact abundant H F (by omega) c
  unfold request return9 at t
  simp only [sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one] at t
  exact t

theorem nine (h : Double A) (a : C A 0=0) (b : C A 1=3) :
    1190≤35*C A 2+12*C A 3 := by
  by_cases p : 34≤C A 2
  · omega
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have := net_gross H
  have := paid H
  have := demand_sum s
  have := assets_nine H
  have := aggregate H F (by omega)
  omega

theorem ranks (h : Double A) (a : C A 0=0) (b : C A 1=3) :
    (C A 2=20 → 42≤C A 3) ∧ (C A 2=22 → 35≤C A 3) ∧
    (C A 2=24 → 30≤C A 3) ∧ (C A 2=26 → 25≤C A 3) ∧
    (C A 2=28 → 18≤C A 3) ∧ (C A 2=30 → 13≤C A 3) ∧
    (C A 2=32 → 6≤C A 3) := by
  have t := nine h a b
  have v := low_residue h
  rw [a,b] at v
  omega

end Ternary.Martin
