import Ternary.LimeCoreExchange
import Ternary.KiteEight

/-! At ordinary sizes eight and nine, every nonchanging coordinate
is a common singleton, even without price minimality. -/
namespace Ternary.LimeCore
open Lower Chart DawnMix CometCore HaloAxis KiteCore
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

private theorem factor (b : Box (d+1)) (t : Point (d+1)) (i : Fin (d+1)) :
    hit b t = (axis b i).hit (axis t i) * hit (shrink b i) (shrink t i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change b.1.hit t.1 * hit b.2 t.2 =
        (axis b.2 j).hit (axis t.2 j) * (b.1.hit t.1 * hit (shrink b.2 j) (shrink t.2 j))
      rw [ih b.2 t.2 j,Nat.mul_left_comm]

private theorem selected (A : List (Box (d+1))) (i : Fin (d+1)) (s : Side) (x : Point (d+1)) :
    tally (A.filter fun b => decide (axis b i=s)) x =
    s.hit (axis x i) * tally (bucket A i s) (shrink x i) := by
  induction A with
  | nil => simp [tally,bucket]
  | cons b L ih =>
    unfold bucket tally at ih ⊢
    by_cases e : axis b i=s <;> simp [e,ih,Nat.mul_add,factor b x i]

def SmallerFloor (A : List (Box (d+1))) : Prop :=
  ∀ B N : List (Box (d+1)), Mixed B N → B.length+2 ≤ A.length → 2^(d+1) ≤ B.length+N.length

theorem uniformSmall (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (small : A.length ≤ 11) (control : SmallerFloor A ∨ (JadeDist.Optimal A M ∧ A.length ≤ 10))
    (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    ∃ v, ∀ b ∈ A, axis b i = .one v := by
  have u := countCap A i
  obtain ⟨v,s⟩ := (largeLetter h quiet lo bad).resolve_left (by omega)
  let f := fun b : Box (d+1) => decide (axis b i=.one v)
  let B := A.filter f
  let C := A.filter fun b => !f b
  have r : A.Perm (B++C) := (List.filter_append_perm f A).symm
  have k : 7 ≤ B.length := by simpa [amount,bucket,B,f] using s
  have l := r.length_eq
  rw [List.length_append] at l
  have t : Twice C := by
    intro x
    have m := EmberLift.twice h x
    rw [tallyPerm r,Cycle.count_join] at m
    have p : tally B x = (Side.one v).hit (axis x i)*tally (bucket A i (.one v)) (shrink x i) :=
      selected A i (.one v) x
    have a := classTwice (EmberLift.twice h) quiet (.one v) (shrink x i)
    rcases a with a|a <;> rw [a] at p <;> omega
  have z : C = [] := by
    apply List.length_eq_zero_iff.mp
    apply Nat.eq_zero_of_not_pos
    intro w
    obtain ⟨a,N,m,y,p⟩ := dropSmall h r t (by omega) w
    rcases control with u|⟨u,v⟩
    · have := u B N m (by omega);omega
    have := u.2 B N m
    omega
  refine ⟨v,?_⟩
  intro b m
  have a := r.mem_iff.mp m
  rw [z,List.append_nil] at a
  exact of_decide_eq_true (List.mem_filter.mp a).2

theorem uniform (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (small : A.length≤9) (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    ∃ v, ∀ b ∈ A, axis b i = .one v := by
  refine uniformSmall lo h bad (by omega) (.inl ?_) i quiet
  exact fun B N m e => Kite.sparseFloor m (by omega)

theorem chargeGap (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (small : A.length ≤ 11) (control : SmallerFloor A ∨ (JadeDist.Optimal A M ∧ A.length ≤ 10))
    {g : Nat} (price : A.length+M.length+g ≤ 2^(d+1)) (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    (A.length + 2*g)*2^(d+1) ≤ CometCore.weight A := by
  obtain ⟨v,t⟩ := uniformSmall lo h bad small control i quiet
  have a := total_le A (fun _ => 1) (flag i) (fun b m => by
    unfold flag;rw [t b m]
    have e : size (.one v)=1 := side_mass (.one v)
    omega)
  rw [total_const,Nat.one_mul] at a
  have b := Nat.mul_le_mul_left (2^d) (show total A (flag i) + total M (flag i) + 2*g ≤ 2^d from by
    have := lo i;rw [Nat.pow_succ] at price;omega)
  have y := Nat.mul_le_mul_left (2^d) a
  have c := starPrice h i
  have r := twiceStar (EmberLift.twice h) i
  rw [Nat.pow_succ];grind

theorem chargeSmall (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (small : A.length ≤ 11) (control : SmallerFloor A ∨ (JadeDist.Optimal A M ∧ A.length ≤ 10))
    (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    (A.length + 2)*2^(d+1) ≤ CometCore.weight A := by
  exact chargeGap lo h bad small control (g:=1) (by omega) i quiet

theorem eleven (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (s : A.length=9) (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    11*2^(d+1) ≤ CometCore.weight A := by
  have a := chargeSmall lo h bad (by omega) (Or.inl (fun B N m e => Kite.sparseFloor m (by omega))) i quiet
  rw [s] at a
  exact a

end Ternary.LimeCore
