import Ternary.PipitLeaves

/-! Tensor products of masks on disjoint named axes. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def splice (J : Ax) (a b : Crate) : Crate := fun i => if i ∈ J then a i else b i
def prod (J : Ax) (M N : Cargo) := M.flatMap fun a => N.map (splice J a)

theorem visits_append (I : Ax) (M N : Cargo) (x : W) :
    visits I (M++N) x = visits I M x + visits I N x := by
  simp [visits,total]

theorem visits_pair (I : Ax) (x t : W) : visits I [pairBox x] t = hitOn I x t := by
  simp [visits,total_cons,lit_pair]

theorem prod_len (J : Ax) (M N : Cargo) : (prod J M N).length = M.length * N.length := by
  induction M with
  | nil => simp [prod]
  | cons a M ih =>
    simp only [prod,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem lit_splice (d : I.Nodup) (r : I.Perm (J++K)) (a b : Crate) (w : W) :
    lit I (splice J a b) w = lit J a w * lit K b w := by
  rw [lit_perm r,lit_append]
  have l : lit J (splice J a b) w = lit J a w :=
    lit_congr (fun _ h => ite_eq_left h) _
  have q : lit K (splice J a b) w = lit K b w :=
    lit_congr (fun i hi => ite_eq_right (fun u => (List.nodup_append.mp
      (r.nodup_iff.mp d)).2.2 i u i hi rfl)) _
  rw [l,q]

theorem visits_prod (d : I.Nodup) (r : I.Perm (J++K)) (M N : Cargo) (w : W) :
    visits I (prod J M N) w = visits J M w * visits K N w := by
  induction M with
  | nil => simp [prod,visits]
  | cons a M ih =>
    have y : visits I (N.map (splice J a)) w = lit J a w * visits K N w := by
      clear ih
      induction N with
      | nil => simp [visits]
      | cons b N h =>
        rw [List.map_cons]
        change lit I (splice J a b) w + visits I (N.map (splice J a)) w =
          lit J a w * (lit K b w + visits K N w)
        rw [lit_splice d r,h,Nat.mul_add]
    change visits I (N.map (splice J a) ++ prod J M N) w =
      (lit J a w + visits J M w) * visits K N w
    rw [visits_append,y,ih,Nat.add_mul]

end Ternary.Pipit
