import Ternary.BluefinchSum

/-! Collect charges and preserve the all-letter correction. -/
namespace Ternary.Bluefinch
open Lower Chart
set_option maxHeartbeats 3670000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
variable {B₀ : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}
variable {G : Window (r+k) → Prop}

theorem descend (f : LowStar r b c) (m : I.length=r) (n : I.Nodup)
    (p : FlareCut.Balanced B₀) (h : Guard I G q) (t : Protected B₀ I Z G) :
    Price b 0 c k B₀.length q Z.length := by
  induction k generalizing q with
  | zero =>
    simpa only [Price,Nat.pow_zero,Nat.zero_mul,Nat.mul_one,Nat.add_zero,Nat.one_mul]
      using base f p m n h t
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at m
    have nd : K.Nodup := Rosyfinch.distinct n
    obtain ⟨a,v,g⟩ := divide h
    have y (u : Cut) := ih m nd (take_even p j u) (g u) (restrict t u)
    exact collect _ _ _ (Hawkfinch.balance B₀ j) v (rows_sum Z j)
      (fun r => y (some r)) (y none)

theorem exact_price (f : LowStar r b c) (a : ExactFloor r (b+e))
    (m : I.length=r) (n : I.Nodup) (p : Double B₀)
    (h : Guard I G q) (t : Protected B₀ I Z G) :
    Price b e c k B₀.length q Z.length := by
  induction k generalizing q with
  | zero =>
    have u := a _ p
    simp only [Price,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at m
    have nd : K.Nodup := Rosyfinch.distinct n
    obtain ⟨w,v,g⟩ := divide h
    have y (r : Fin 3) := ih m nd (restrict_double p j r) (g (some r)) (restrict t (some r))
    have s := descend f m nd (take_even (of_double p).balanced j none) (g none) (restrict t none)
    exact collect _ _ _ (Hawkfinch.balance B₀ j) v (rows_sum Z j) y s

end Ternary.Bluefinch
