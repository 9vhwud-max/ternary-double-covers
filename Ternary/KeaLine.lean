import Ternary.JayReserve

/-! Read a balanced triple as an equation in a single three-letter column. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Flat (A : List (Box d)) (j : Fin d) :=
  ∀ b∈A, ∀ c∈A, axis b j=axis c j

def Paired (A : List (Box d)) (j : Fin d) :=
  ∀ b∈A, ∃ v, axis b j=.omitOne v

theorem force_side {s t : Side} {p q : Nat} (a : p=0 ∨ p=1) (b : q=0 ∨ q=1)
    (h : ∀ v, (s.hit v+t.hit v*p+t.hit v*q)%2=0) : s=t := by
  have ne : ∃ v, s.hit v=1 := by clear h;cases s <;> rename_i i <;> revert i <;> decide +kernel
  obtain ⟨w,hw⟩ := ne
  have g := h w
  have u := Goldcrest.side01 t w
  apply side_ext
  intro v
  have f := h v
  have r := Goldcrest.side01 s v
  have e := Goldcrest.side01 t v
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> omega

variable {a b c : Box (d+1)}

def Equation (a b c : Box (d+1)) (i : Fin (d+1)) :=
  ∀ (x : Point d) (v : Fin 3),
    ((axis a i).hit v * hit (shrink a i) x +
     (axis b i).hit v * hit (shrink b i) x +
     (axis c i).hit v * hit (shrink c i) x)%2=0

theorem equation (p : FlareCut.Balanced [a,b,c]) (i : Fin (d+1)) :
    Equation a b c i := by
  intro x v
  have h := LimeProfile.fixed p i v x
  change total (restrictList [a,b,c] i v) (fun b => hit b x)%2=0 at h
  rw [restrict_total] at h
  simpa only [total_cons,Nat.add_zero,Nat.add_assoc,show
      total ([] : List (Box (d+1))) (fun b => (axis b i).hit v * hit (shrink b i) x)=0 from rfl] using h

theorem swap_left (p : Equation a b c i) : Equation b a c i := by
  intro x v
  rw [Nat.add_comm ((axis b i).hit v * hit (shrink b i) x)]
  exact p x v

theorem swap_right (p : Equation a b c i) : Equation a c b i := by
  intro x v
  rw [Nat.add_right_comm]
  exact p x v

end Ternary.Kea
