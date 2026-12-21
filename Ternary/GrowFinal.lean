import Ternary.GrowLocal
import Ternary.FreeGlobal
/-! Two different reserve rates. Keep the exact surplus of any chosen
productive-closed exterior before applying the uniform tests. -/
namespace Ternary.Active.Refine.Foot.Offset.Grow
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem combine (h : Double L) (bin : ∀ x, K x ≤ 1) (const : ClosedOn L K)
    (A B C D : Nat) (size : A + B ≤ 2*C)
    (each : ∀ k a i, Island L k a i →
      A*census 1 1 k + B*subtotal k (single L) ≤ C*subtotal k (count L) + D*subtotal k (lateHole L)) :
    A*census 1 1 K + B*subtotal K (single L) ≤ C*subtotal K (count L) + D*subtotal K (lateHole L) := by
  let R := K
  let f (x : Window d) := A + B*single L x
  let g (x : Window d) := C*count L x + D*lateHole L x
  suffices subtotal R f ≤ subtotal R g by
    simp only [subtotal,f,g,R,Nat.mul_add,Nat.mul_left_comm _ B,Nat.mul_left_comm _ C,
      Nat.mul_left_comm _ D,Nat.mul_comm _ A,census_add,census_mul] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  unfold subtotal at bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨x,t,k⟩ : ∃ x, K x ≠ 0 ∧ R x ≠ 0 := by
    apply Classical.byContradiction; intro n
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases q : K x=0
    · simp [q]
    simp [show R x=0 from Classical.byContradiction fun p => n ⟨x,q,p⟩]
  have same (y) (u : Walk L x y) : R y = R x := by
    induction u with
    | here => rfl
    | step _ e v ih => exact (const _ _ e v).trans ih
  have eq (y) : K y * R y = K y := by
    by_cases n : K y=0
    · simp [n]
    have p : R x=1 := by have z : R x≤1 := bin x; omega
    rw [same _ (path x y t n),p,Nat.mul_one]
  simp only [←Nat.mul_assoc (K _) (R _),eq] at loss
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases n : K x = 0
    · simp [n]
    apply Nat.mul_le_mul_left
    have m : count L x ≠ 0 := fun e => no ⟨x,n,e⟩
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have s : single L x ≤ 1 := by unfold single; split <;> omega
    have l := Nat.mul_le_mul_left C (show 2 ≤ count L x by omega)
    have a1 := Nat.mul_le_mul_left B s
    unfold f g
    omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := each _ _ _ s
  simp only [f,g,Nat.mul_add,Nat.mul_left_comm _ B,Nat.mul_left_comm _ C,
    Nat.mul_left_comm _ D,Nat.mul_comm _ A,census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e




theorem closed (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) :
    (2754*census 1 1 K + 1176*subtotal K (single L) ≤
      3027*subtotal K (count L) + 960*subtotal K (lateHole L)) ∧
    (806*census 1 1 K + 294*subtotal K (single L) ≤
      886*subtotal K (count L) + 240*subtotal K (lateHole L)) :=
  ⟨combine h bin cl _ _ _ _ (by decide) (fun _ _ _ s => (island h w s).1),
   combine h bin cl _ _ _ _ (by decide) (fun _ _ _ s => (island h w s).2)⟩

theorem exterior (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) :
    let R := Cascade.outside K
    (2754*4^d + 3027*subtotal R (count L) + 960*subtotal R (lateHole L) <
      3027*(2^d*L.length) + 2754*census 1 1 R + 1176*subtotal R (single L)) ∧
    (806*4^d + 886*subtotal R (count L) + 240*subtotal R (lateHole L) <
      886*(2^d*L.length) + 806*census 1 1 R + 294*subtotal R (single L)) := by
  dsimp only
  have n := closed h w bin cl
  have l : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
  have p := compulsory h
  have g := partition bin (count L)
  rw [census_count] at g
  have a := partition bin (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const] at a
  rw [Nat.one_mul] at a
  change census 1 1 K + census 1 1 (Cascade.outside K) = 4^d at a
  have f := partition bin (single L)
  have o := partition bin (lateHole L)
  omega



theorem conserved (h : Double L) (w : Five L) :
    let R := rest L
    let X := surplus L + subtotal R (thinMass L)
    (2754*4^d + 172*census 1 1 R + 24*X + 960*subtotal R (lateHole L) < 3027*(2^d*L.length)) ∧
    (48360*4^d + 4800*census 1 1 R + 443*X + 80*subtotal R (single L) +
      14400*subtotal R (lateHole L) < 53160*(2^d*L.length)) := by
  dsimp only
  have bound (x) : 2*single L x ≤ count L x := by
    have p : count L x%4+2*carry L x=2 := carry_formula h x
    unfold single; split <;> omega
  have up := census_mono 1 1 (fun x => Nat.mul_le_mul_left (rest L x) (bound x))
  simp only [Nat.mul_left_comm _ 2,census_mul] at up
  change 2*subtotal (rest L) (single L) ≤ subtotal (rest L) (count L) at up
  have ext : 120*subtotal (rest L) (count L) = 120*census 1 1 (rest L) +
      40*subtotal (rest L) (single L) + subtotal (rest L) (thinMass L) + surplus L := by
    have := needy_rest h
    unfold surplus due rest at *
    omega

  have a := exterior h w (needy_bin L) (needy_closed L)
  unfold rest at *
  omega

theorem uniform (h : Double L) (w : Five L) : 918*2^d < 1009*L.length := by
  have := (conserved h w).1
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm]
  omega

noncomputable def retained (L : List (Box d)) :=
  15*census 1 1 (rest L) + 2*surplus L + 2*subtotal (rest L) (thinMass L)

theorem enough (h : Double L) (w : Five L)
    (credit : 9600*4^d ≤ 443*retained L) :
    2^d < L.length := by
  have := (conserved h w).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  unfold retained at *
  omega

theorem charge (h : Double L) (w : Five L)
    {C : List (Dual.Pair d)} (idx : Free.Index L C) :
    106320 * Lower.total C (Free.volume L) + 1329*retained L +
      8865*census 1 1 (rest L) + 480*subtotal (rest L) (single L) +
      86400*subtotal (rest L) (lateHole L) < 53160*Free.credit L C + 28800*4^d := by
  have e := Free.conservation h idx
  have := (conserved h w).2
  unfold retained
  omega


theorem settles (h : Double L) (w : Five L)
    {C : List (Dual.Pair d)} (idx : Free.Index L C)
    (paid : 9600*4^d ≤ 443*retained L + 2955*census 1 1 (rest L) +
      160*subtotal (rest L) (single L) + 28800*subtotal (rest L) (lateHole L)) :
    2 * Lower.total C (Free.volume L) < Free.credit L C ∧ 2^d < L.length := by
  have c := charge h w idx
  have e := Free.conservation h idx
  constructor
  · omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Foot.Offset.Grow
