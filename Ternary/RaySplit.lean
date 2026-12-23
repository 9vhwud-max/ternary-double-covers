import Ternary.RayLift

/-! A necessary joint price on three actual children. For nineteen
singletons all but one of the fixed-letter lists must vanish. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}
open HaloLiftAxis Quartz
variable {M : List (Box d)}

open Peak
variable {A M : List (Box (d+1))}

theorem splitBill (h : Mixed A M) (i : Fin (d+1)) {w : Nat}
    (room : total M (flag i)+w ≤ 2^d) (k : Nat) :
    6*2^(k+1)*w ≤ sum3 (fun v => rate k (lengths A i v)) := by
  have z := (freeDemand h i room).1
  unfold MintChain.freeBill at z
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have e := LimeFree.children p i
  have u (v) : 6*2^(k+1)*CometCore.weight (restrictList A i v) ≤ 2^d*rate k (lengths A i v) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (NovaCover.dominates _))
      (logarithmic (LimeProfile.fixed p i v) k)
  have t := Nat.mul_le_mul_left (6*2^(k+1)) (Nat.le_trans z e)
  have := u 0;have := u 1;have := u 2
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  simp only [sum3,Nat.mul_add] at t ⊢
  rw [Nat.mul_left_comm] at t;omega

private theorem smallSum (m : Fin 3 → Nat) (a : sum3 m=19)
    (b : ∀ v, m v ≠ 1) (c : ∀ v, m v≠19) :
    sum3 (fun v => rate 2 (m v)) < 48*22 := by
  have := b 0;have := b 1;have := b 2
  have := c 0;have := c 1;have := c 2
  dsimp only [sum3] at a ⊢
  have h (x : Nat) (k : x≤17) : rate 2 x ≤ 56*x ∧
      (x=0 ∨ x=17 ∨ rate 2 x+16 ≤ 56*x) :=
    (by decide +kernel : ∀ v : Fin 18, rate 2 v.val ≤ 56*v.val ∧
      (v.val=0 ∨ v.val=17 ∨ rate 2 v.val+16 ≤ 56*v.val)) ⟨x,by omega⟩
  have := h (m 0) (by omega);have := h (m 1) (by omega);have := h (m 2) (by omega)
  omega

theorem common (h : Mixed A M) (i : Fin (d+1)) (s : A.length=19)
    (full : total A (flag i)=19) (room : total M (flag i)+22 ≤ 2^d) :
    ∃ v, lengths A i v=A.length := by
  have t := splitBill h i room 2
  change 48*22 ≤ _ at t
  have a := axisLengths A i
  have u (v) : lengths A i v ≠ 1 :=
    Mint.noUnit (A:=restrictList A i v) (fun x => by have := sliceMixed h i v x;omega)
  apply Classical.byContradiction;intro no
  exact Nat.not_lt_of_ge t (smallSum _ (by omega) u (fun v w => no ⟨v,by omega⟩))

theorem identify (i : Fin (d+1)) (v : Fin 3) (full : total A (flag i)=A.length)
    (big : lengths A i v=A.length) : singles A i=restrictList A i v := by
  have e := List.length_filter_eq_length_iff.mp ((OpalMerge.selected A i).1.trans full)
  unfold lengths restrictList at big
  rw [List.length_map] at big
  have u := List.length_filter_eq_length_iff.mp big
  clear big full
  induction A with
  | nil => rfl
  | cons b L ih =>
    have g : flag i b=1 := of_decide_eq_true (e _ List.mem_cons_self)
    have t := u _ List.mem_cons_self
    have k := ih (fun c m => e c (List.mem_cons_of_mem b m)) (fun c m => u c (List.mem_cons_of_mem b m))
    simp only [singles,restrictList,List.flatMap_cons,List.filter_cons,t,g,ite_true,
      List.replicate_one,List.cons_append,List.nil_append,List.map_cons] at k ⊢
    rw [k]

end Ternary.Ray
