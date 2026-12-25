import Ternary.AlbatrossSlot

/-! The two cuts see one and the same three-dimensional line count. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
theorem swap_cut {u v w x : Fin 4} (L : List (Box 5))
    (a : Keeps i k u) (b : Keeps i j v)
    (c : Keeps k i w) (d : Keeps k j x) (e : u≠v) (f : w≠x) (r t : Z) :
    Y (restrictList L i r) u v t = Y (restrictList L k t) w x r := by
  simp only [Y,e,f,ite_false,restrict_total]
  apply congrArg (total L)
  funext m
  rw [a m,b m,c m,d m]
  have hi := pairs_shrink m i
  have hk := pairs_shrink m k
  split <;> split
  · rw [← Nat.mul_assoc,Nat.mul_comm (Side.hit (axis m i) r),Nat.mul_assoc]
  · omega
  · omega
  · simp

def roof (x : Ten) := decide (x.c+x.h≤2 ∧ x.d+x.i≤2)
def base (x : Ten) := decide (x.a=0 ∧ x.b+x.e≤2)

theorem no_cross (h : Double L)
    (u : Seen L i j k l s roof) (v : Seen L k i j l s base) : False := by
  obtain ⟨r,a,b,c,d,aj,bk,cl,ds,f,_,p⟩ := u
  obtain ⟨t,w,x,y,z,wi,_,yl,zs,g,h₀,q⟩ := v
  unfold roof at p; unfold base at q
  replace p := of_decide_eq_true p
  replace q := of_decide_eq_true q
  simp only [label] at p q
  have ⟨_,_,_,bc,bd,_⟩ := f
  have ⟨wx,wy,wz,_⟩ := g
  let A := restrictList L k t
  have hA := restrict_double h k t
  have hB := restrict_double hA w r
  have e : C (restrictList A w r) 0=0 := by
    have := one_cut A w r
    change Xi A w=0 ∧ _ at q
    change C A 0=0 at h₀
    omega
  have parity := Wren.low_parity hB
  change (C (restrictList A w r) 0+2*C (restrictList A w r) 1)%4=2 at parity
  rw [e,← sumY A w r,four_sum g,Wren.diag] at parity
  have x₀ : Y A w x r=0 ∨ Y A w x r=2 := by
    have m : Y A w x r≠1 := Wren.no_unit hA w x r e
    have n := Y_cap A w x wx r
    change Xi A w=0 ∧ Xi A x+Xij A w x≤2 at q
    have cap := q.2
    omega
  have y₀ : Y A w y r=0 ∨ Y A w y r=2 := by
    have m : Y A w y r≠1 := Wren.no_unit hA w y r e
    have n := Y_cap (restrictList L i r) b c bc t
    rw [swap_cut L bk cl wi yl bc wy r t] at n
    change Y A w y r≤_ at n
    omega
  have z₀ : Y A w z r=0 ∨ Y A w z r=2 := by
    have m : Y A w z r≠1 := Wren.no_unit hA w z r e
    have n := Y_cap (restrictList L i r) b d bd t
    rw [swap_cut L bk ds wi zs bd wz r t] at n
    change Y A w z r≤_ at n
    omega
  omega

end Ternary.Albatross
