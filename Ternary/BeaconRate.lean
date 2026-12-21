import Ternary.BeaconEnd

namespace Ternary.Beacon
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Aurora AuroraPay
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {A : Bands d} {b : Box d}

/-- Lower bound on the share of all marked occurrences not eligible for
the simultaneous premium. The test uses only support masks, not colours. -/
def Share (A : Bands d) (L : List (Box d)) (u v : Nat) :=
  0 < v ∧ u ≤ v ∧ u*(32^A.length*L.length) ≤ v*total L (avoid A)

theorem shareHit (q : Good A) {u v} (a : Share A L u v) :
    u*(2^d*L.length) ≤ v*census 1 1 (exempt A L) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<32) (n:=A.length))
  rw [Nat.mul_left_comm _ v,exactExempt q,Nat.mul_left_comm _ u,
    Nat.mul_left_comm _ (2^d),Nat.mul_left_comm u (2^d),Nat.mul_left_comm v (2^d)]
  exact Nat.mul_le_mul_left _ a.2.2

theorem rate (h : Double L) (w : Five L) (q : Covers L A) {u v} (a : Share A L u v) :
    60*v*4^d + 110*v*census 1 1 (dark L) + 40*v*census 1 1 (residue L) +
      10*v*census 1 1 (Junction.large L) < (66*v-u)*(2^d*L.length) := by
  have y := Nat.mul_le_mul_left v (Beacon.ledger h w q)
  have s := shareHit q.1 a
  have p : 1 ≤ v*census 1 1 (single L) :=
    Nat.mul_pos a.1 (compulsory h)
  have := a.2.1
  rw [Nat.sub_mul]
  simp only [Nat.mul_add,Nat.mul_left_comm v (720:Nat),Nat.mul_left_comm v (792:Nat),
    Nat.mul_left_comm v (16:Nat),Nat.mul_left_comm v (1320:Nat),
    Nat.mul_left_comm v (480:Nat),Nat.mul_left_comm v (120:Nat),
    Nat.mul_left_comm v (12:Nat)] at y
  simp only [Nat.mul_assoc]
  omega

theorem ratio (h : Double L) (w : Five L) (q : Covers L A) {u v} (a : Share A L u v) :
    60*v*2^d < (66*v-u)*L.length := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm (2^d),←Nat.mul_pow,show 2*2=4 by rfl,
    Nat.mul_left_comm (2^d)]
  have := rate h w q a;omega

theorem shareTest (h : Double L) (w : Five L) (q : Covers L A) {u v} (a : Share A L u v)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (p : (6*v-u)*4^d + 110*v*Prism.chosen g ≤
      110*v*census 1 1 (Prism.seen g) + 40*v*census 1 1 (residue L) +
      10*v*census 1 1 (Junction.large L)) :
    2^d < L.length := by
  apply Classical.byContradiction;intro le
  have c := rate h w q a
  have b := Nat.mul_le_mul_left (110*v) (Prism.union h ok)
  rw [Nat.mul_add] at b
  have e := Nat.mul_le_mul_left (2^d) (Nat.le_of_not_gt le)
  rw [←Nat.mul_pow,show 2*2=4 by rfl] at e
  have y := Nat.mul_le_mul_left (66*v-u) e
  rw [show 66*v-u=60*v+(6*v-u) by have := a.2.1;omega,Nat.add_mul] at c y
  rw [Nat.add_mul] at y
  omega

/-- Component masks with at least one singleton refund at least one half
per block, or three quarters with at least two. -/
theorem half (M : Band d) (b : Box d) (p : widthOn M b ≤ 4) :
    16 ≤ factor32 M b := by
  rcases (show widthOn M b ≤ 2 ∨ widthOn M b=3 ∨ widthOn M b=4 by omega) with e|e|e
  · simp [factor32,show ¬3 ≤ widthOn M b by omega]
  all_goals rw [factor32,e];decide

theorem productFloor (A : Bands d) (b : Box d) (p : ∀ M ∈ A, widthOn M b ≤ 4) :
    16^A.length ≤ avoid A b := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons M A ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,avoid]
    exact Nat.mul_le_mul (half M b (p M (List.mem_cons_self ..)))
      (ih fun N k => p N (List.mem_cons_of_mem _ k))

theorem everyBlock (A : Bands d) (L : List (Box d)) (p : ∀ b ∈ L, ∀ M ∈ A, widthOn M b ≤ 4) :
    Share A L 1 (2^A.length) := by
  refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),?_⟩
  have s := total_le L (fun _ => 16^A.length) (avoid A) (fun b m => productFloor A b (p b m))
  rw [total_const] at s
  have k := Nat.mul_le_mul_left (2^A.length) s
  rwa [←Nat.mul_assoc,←Nat.mul_pow,show 2*16=32 by rfl,←Nat.one_mul (32^A.length * _)] at k

theorem twoMixed (h : Double L) (w : Five L) (q : Covers L A) (r : A.length = 2)
    (p : ∀ b ∈ L, ∀ M ∈ A, widthOn M b ≤ 4) :
    240*2^d < 263*L.length := by
  have a := everyBlock A L p
  rw [r] at a
  exact ratio h w q a

theorem twoTriggers (h : Double L) (w : Five L) (q : Covers L A) (r : A.length = 2)
    (p : ∀ b ∈ L, ∀ M ∈ A, widthOn M b ≤ 4)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (net : 23*4^d + 440*Prism.chosen g ≤ 440*census 1 1 (Prism.seen g)) :
    2^d < L.length := by
  have a := everyBlock A L p
  rw [r] at a
  apply shareTest h w q a ok
  omega

end Ternary.Beacon
