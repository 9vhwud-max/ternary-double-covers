import Ternary.HaloAxis
import Ternary.EmberLiftSeven

/-! A mixed cover attaining the floor cannot use an ordinary occurrence
in dimensions zero through three. -/
namespace Ternary.Jade
open Lower Chart DawnMix EmberPattern FlarePick SupportCode HaloAxis
open CometCore Active Active.Refine CometInd Beacon
open scoped Classical
set_option maxHeartbeats 2000000

variable {d : Nat} {A M : List (Box d)}

private theorem pairsCap (L : List (Box d)) :
    2*CometInd.edges L + L.length ≤ L.length*L.length := by
  unfold CometInd.edges
  induction L with
  | nil => simp [duos]
  | cons b L ih =>
    have u := total_le L (adj b) (fun _ => 1) (fun c _ => by unfold adj; split <;> omega)
    rw [total_const,Nat.one_mul] at u
    rw [duos,List.length_cons]
    grind

theorem small (h : Mixed A M) (e : A.length + M.length ≤ 2^d) (p : 0 < A.length) :
    5 ≤ A.length := by
  have := pairsCap A
  have := EmberLift.edgeDemand (k:=0) h (by omega)
  apply Classical.byContradiction;intro no
  have := Nat.mul_le_mul_left A.length (show A.length ≤ 4 by omega)
  omega

theorem floorTwo : Floor 2 := by
  intro A M h
  apply Classical.byContradiction;intro no
  have := EmberLift.sizeSeven h (by omega)
  omega

private theorem zero {α : Type} (L : List α) (f g : α → Nat) (h : total L f = 0) :
    total L (fun b => f b * g b) = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [total_cons] at h
    rw [total_cons,ih (by omega),show f b = 0 by omega,Nat.zero_mul]

/-- An axis with at most one singleton cannot have even one ordinary
singleton. The remaining line prices then force many ordinary boxes. -/
theorem thin {X Y : List (Box (d+1))} (h : Mixed X Y) (i : Fin (d+1))
    (c : total X (HaloAxis.flag i) ≤ 1) :
    total X (HaloAxis.flag i) = 0 ∧ 3*2^d ≤ X.length + 3*total Y (HaloAxis.flag i) := by
  have r (x : Window d) : R X i x ≤ 0 := by
    have b : R X i x ≤ total X (HaloAxis.flag i) :=
      total_le _ _ _ (fun t _ => by have := Nat.mul_le_mul_left (HaloAxis.flag i t) (show traceAt i x t%2 ≤ 1 by omega);simpa using this)
    have := (localPrice h i x).1
    omega
  have f : total X (HaloAxis.flag i) = 0 := by
    have b := census_mono 1 1 r
    rw [(counts X i).2,census_const] at b
    have := Nat.two_pow_pos d
    grind
  have a (x : Window d) : 6 ≤ 2*K X i x + 6*R Y i x := by
    have b : S X i x = 0 := zero X _ _ f
    have := (localPrice h i x).2
    simp only [blocked,b] at this
    have := r x
    split at * <;> omega
  have u := census_mono 1 1 a
  simp only [census_add,census_mul,census_const,(counts X i).1,(counts Y i).2,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at u
  refine ⟨f,Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos d)⟩
  grind

private theorem price (L : List (Box (d+1))) (i : Fin (d+1)) :
    total L (HaloAxis.flag i) + tri (fun v => (restrictList L i v).length) = 2*L.length := by
  have e (v : I) : (restrictList L i v).length = total L (fun b => (axis b i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using
      restrict_total L i v (fun _ => 1)
  simp only [tri,e,←total_plus]
  rw [←total_const]
  apply congrArg (total L);funext b
  have := Flare.sizes (axis b i);unfold HaloAxis.flag;simp only [size,tri] at *;omega

theorem strictThree {X Y : List (Box 3)} (h : Mixed X Y) (p : 0 < X.length) :
    9 ≤ X.length + Y.length := by
  apply Classical.byContradiction;intro no
  have := small h (by omega) p
  let i : Fin 3 := 0
  have b (v : I) : 5 ≤ (restrictList X i v).length + (restrictList Y i v).length := by
    have a := sliceMixed h i v
    have c : (restrictList Y i v).length ≤ Y.length := by
      have u := total_le Y (fun t => (axis t i).hit v) (fun _ => 1)
        (fun t _ => by cases axis t i <;> simp [Side.hit] <;> split <;> omega)
      have z := restrict_total Y i v (fun _ => 1)
      simp only [total_const,Nat.one_mul,Nat.mul_one] at z u
      rw [z];exact u
    apply Classical.byContradiction;intro bad
    have := floorTwo _ _ a
    have := small a (by omega) (by omega)
    omega
  have := b 0;have := b 1;have := b 2
  have := price X i;have := price Y i
  simp only [tri] at *
  have := thin h i (by omega)
  omega

theorem floorThree : Floor 3 := by
  intro X Y h
  apply Classical.byContradiction;intro no
  have := EmberLift.sizeSeven h (by omega)
  have := strictThree h (by omega)
  omega

end Ternary.Jade
