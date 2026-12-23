import Ternary.Ray

/-! A numerical witness for a union of disjoint layers. One
singleton projection introduces at most three colours. Taking
an arbitrary number of fixed faces adds no further colours. -/
namespace Ternary.Sail
open Lower Chart DawnMix HaloAxis HaloLiftAxis Active CometInd SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {r : Nat}

def Single (U : List (Box d)) := ∀ x, tally U x ≤ 1

def Palette (M : List (Box d)) (r : Nat) :=
  ∀ f : Box d → Nat, (∀ U : List (Box d), Single U → total U f ≤ 1) → total M f ≤ r

theorem one (h : Mixed A M) : Palette M 1 := by
  intro f t
  exact t M (fun x => by have := h x;omega)

theorem packed (U : List (Box d)) (p : Single U) : total U bonus ≤ 1 := by
  induction U with
  | nil => simp
  | cons b L ih =>
    have e (x) : hit b x + tally L x ≤ 1 := p x
    have t := ih (fun x => by have := e x;omega)
    rw [total_cons]
    by_cases y : bonus b=1
    · by_cases l : total L bonus=0
      · omega
      obtain ⟨c,m,u⟩ := witness l
      have w : bonus c=1 := by unfold bonus at *;split at u <;> simp_all
      obtain ⟨x,a,k⟩ := NovaDistance.meet ((complete b).mp y) ((complete c).mp w)
      have z : hit c x ≤ tally L x := member (fun b => hit b x) m
      have := e x;omega
    have z : bonus b=0 := by unfold bonus at *;split at y <;> simp_all
    omega

theorem cap (p : Palette M r) : total M bonus ≤ r := p bonus packed

variable {A M : List (Box (d+1))}

theorem face (p : Palette M r) (i : Fin (d+1)) (v : Fin 3) :
    Palette (restrictList M i v) r := by
  intro f h
  rw [restrict_total]
  apply p
  intro U a
  rw [←restrict_total]
  apply h
  intro x
  change total (restrictList U i v) (fun b => hit b x) ≤ 1
  rw [restrict_total]
  simp only [←Peak.hitExtend]
  exact a _

theorem split (M : List (Box (d+1))) (i : Fin (d+1)) (f : Box d → Nat) :
    total (singles M i) f = total M (fun b => flag i b*f (shrink b i)) := by
  induction M with
  | nil => rfl
  | cons b L ih =>
    rw [show singles (b::L) i = List.replicate (flag i b) (shrink b i) ++ singles L i
      by simp [singles],total_cons,←ih]
    simp [total]

theorem free (p : Palette M r) (i : Fin (d+1)) : Palette (singles M i) (3*r) := by
  intro f h
  have t (v) := face p i v f h
  rw [split]
  have u : total M (fun b => flag i b*f (shrink b i)) ≤
      sum3 (fun v => total (restrictList M i v) f) := by
    simp only [sum3,restrict_total,←total_plus]
    apply total_le
    intro b _
    rw [←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    unfold flag;cases axis b i <;> rename_i v <;> revert v <;> decide
  have := t 0;have := t 1;have := t 2
  dsimp only [sum3] at u;omega

end Ternary.Sail
