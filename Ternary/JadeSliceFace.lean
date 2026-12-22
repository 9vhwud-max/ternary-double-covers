import Ternary.JadeSliceDuos
import Ternary.GaleTieFace

/-! Slice prices after independent savings. Each letter gets an
independent certificate in each direction, even if the original
occurrences are reused. -/
namespace Ternary.JadeSlice
open Lower Chart DawnMix
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {A M B N C L : List (Box d)} {r s : Nat}

section
variable {X Y : List (Box (d+1))}

def faceMass (L : List (Box (d+1))) (i : Fin (d+1)) :=
  total L (fun b => 1 + isPair (axis b i))

def Good (X Y : List (Box (d+1))) (i : Fin (d+1)) (r : Fin 3 → Nat) :=
  ∀ v, Saves (restrictList X i v) (restrictList Y i v) (r v)

private theorem letters (L : List (Box (d+1))) (i : Fin (d+1)) :
    faceMass L i = sum3 (fun v => (restrictList L i v).length) := by
  have e (v : Fin 3) : (restrictList L i v).length = total L (fun b => (axis b i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using restrict_total L i v (fun _ => 1)
  simp only [sum3,e,←total_plus,side_mass,faceMass]

theorem slot (lo : Floor d) (h : Mixed X Y) (i : Fin (d+1)) {r : Fin 3 → Nat}
    (good : Good X Y i r) : 3*2^d + sum3 r ≤ faceMass X i + faceMass Y i := by
  have b (v) := (good v).fee (HaloAxis.sliceMixed h i v) lo
  have := b 0;have := b 1;have := b 2
  rw [letters,letters];simp only [sum3];omega

theorem axisFee (lo : Floor d) (h : Mixed X Y) (i : Fin (d+1)) {r : Fin 3 → Nat}
    (good : Good X Y i r) :
    total X (HaloAxis.flag i) + total Y (HaloAxis.flag i) + sum3 r + 3*2^d ≤
      2*(X.length+Y.length) := by
  have fee (L : List (Box (d+1))) :
      total L (HaloAxis.flag i)+faceMass L i = 2*L.length := by
    unfold faceMass
    rw [←total_plus,←total_const]
    apply congrArg (total L); funext b
    have e : size (axis b i) = 1 + isPair (axis b i) := side_mass (axis b i)
    have := Flare.sizes (axis b i)
    unfold HaloAxis.flag
    omega
  have := fee X;have := fee Y;have := slot lo h i good
  omega

theorem settled (lo : Floor d) (h : Mixed X Y) (i : Fin (d+1)) {r : Fin 3 → Nat}
    (good : Good X Y i r)
    (paid : 2^d ≤ total X (HaloAxis.flag i) + total Y (HaloAxis.flag i) + sum3 r + 1) :
    2^(d+1) ≤ X.length + Y.length := by
  have := axisFee lo h i good
  rw [Nat.pow_succ];omega

theorem duplicateAxis (h : Mixed X Y) (i : Fin (d+1)) :
    Good X Y i (fun v => repeats (restrictList X i v)) :=
  fun v => duplicates (HaloAxis.sliceMixed h i v)

end

open FlarePick GaleTie
variable {X Y : List (Box (d+3))}

def Valid (X Y : List (Box (d+3))) (r : Fin d → Fin 3 → Nat) :=
  ∀ i, Good X Y i.succ.succ.succ (r i)

def savings (r : Fin d → Fin 3 → Nat) := sumI (fun i => sum3 (r i))

noncomputable def duos (X : List (Box (d+3))) (i : Fin d) (v : Fin 3) :=
  repeats (restrictList X i.succ.succ.succ v)

theorem automatic (h : Mixed X Y) : Valid X Y (duos X) :=
  fun i => duplicateAxis h i.succ.succ.succ

private theorem constant (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem axes (lo : Floor (d+2)) (h : Mixed X Y)
    {r : Fin d → Fin 3 → Nat} (g : Valid X Y r) :
    d*(3*2^(d+2))+savings r ≤ massTail X + massTail Y := by
  have step (i : Fin d) :
      3*2^(d+2)+sum3 (r i) ≤ total X (fun b => 1 + isPair (axis (tail b) i)) +
      total Y (fun b => 1 + isPair (axis (tail b) i)) := slot lo h i.succ.succ.succ (g i)
  have e := sumI_mono step
  rw [sumI_add,constant,sumI_add,sumI_swap,sumI_swap] at e
  simp only [sumI_add,constant,Nat.mul_one,sumI_pairs] at e
  exact e

theorem moment (lo : Floor (d+2)) (h : Mixed X Y)
    {r : Fin d → Fin 3 → Nat} (g : Valid X Y r) :
    12*d*4^d + 2^d*savings r + 2*census 1 1 (fun x => stars x * qty X Y x) ≤
      2*d*2^d*(X.length+Y.length) := by
  have t := Nat.mul_le_mul_left (2^d) (axes lo h g)
  have e : 2^d * (d * (3 * 2^(d+2))) = 12*d*4^d := by
    rw [Nat.pow_add,show 4^d = 2^d*2^d from Nat.mul_pow 2 2 d]
    grind
  rw [Nat.mul_add,e,Nat.mul_add] at t
  rw [Nat.mul_add _ X.length,←tailMoment X,←tailMoment Y]
  simp only [qty,data,Nat.mul_add,census_add]
  omega

end Ternary.JadeSlice
