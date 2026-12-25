import Ternary.GodwitPure

/-! Exact-support parity after fixing three or four letters. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def width (i j k : Fin d) (b : Box d) := wide b i+wide b j+wide b k

def hit3 (i j k : Fin d) (v w u : Z) (b : Box d) := touch b i v*touch b j w*touch b k u

def planar (i j k : Fin d) (b : Box d) := if pairs b=width i j k b then 1 else 0

def residual (i j k : Fin d) (b : Box d) := if pairs b=width i j k b+1 then 1 else 0

def hit4 (L : List (Box d)) (F : Box d → Nat) (i j k l : Fin d) (v w u x : Z) :=
  cells L (tap F l x) i j k v w u

def planar4 (i j k l : Fin d) (b : Box d) :=
  if pairs b=width i j k b+wide b l then 1 else 0

structure Four (i j k l : Fin d) : Prop where
  ij : i≠j
  ik : i≠k
  il : i≠l
  jk : j≠k
  jl : j≠l
  kl : k≠l

theorem Four.three (a : Four i j k l) : Distinct i j k := ⟨a.ij,a.ik,a.jk⟩

theorem Four.swap (a : Four i j k l) : Four j i k l :=
  ⟨a.ij.symm,a.jk,a.jl,a.ik,a.il,a.kl⟩

theorem Four.flip (a : Four i j k l) : Four i k j l :=
  ⟨a.ik,a.ij,a.il,a.jk.symm,a.kl,a.jl⟩

theorem Four.turn (a : Four i j k l) : Four i j l k :=
  ⟨a.ij,a.il,a.ik,a.jl,a.jk,a.kl.symm⟩

theorem Four.rot (a : Four i j k l) : Four j k l i := a.swap.flip.turn

theorem gone {i j k : Fin (d+1)} {p q : Fin d} (t : j≠k)
    (a : ∀ b : Box (d+1), axis (shrink b i) p=axis b j)
    (c : ∀ b : Box (d+1), axis (shrink b i) q=axis b k) : p≠q := by
  intro e
  subst q
  obtain ⟨b,hb⟩ := realize (fun l => if l=j then .one 0 else .omitOne 0)
  have r := (a b).symm.trans (c b)
  simp [hb,t.symm] at r

theorem dots_eq (L : List (Box d)) (i j k : Fin d) (v w u : Z) :
    dots L i j k v w u=cells L (planar i j k) i j k v w u := by
  apply same
  intro b _
  unfold planar width
  dsimp only [tap]
  split <;> simp_all only [Nat.zero_mul,Nat.one_mul]

theorem plane_even (h : Double L) (a : Distinct i j k) (v w u : Z) :
    cells L (planar i j k) i j k v w u %2=0 := by
  rw [←dots_eq]
  exact dots_even h a.1 a.2.1 a.2.2 v w u

theorem fourth_even (h : Double L) (a : Four i j k l) (v w u x : Z) :
    hit4 L (planar4 i j k l) i j k l v w u x %2=0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨p,hp⟩ := keep l i a.il.symm
    obtain ⟨q,hq⟩ := keep l j a.jl.symm
    obtain ⟨r,hr⟩ := keep l k a.kl.symm
    have z : hit4 L (planar4 i j k l) i j k l v w u x =
        dots (restrictList L l x) p q r v w u := by
      unfold hit4 cells face tap dots
      rw [restrict_total]
      apply congrArg (total L); funext b
      unfold planar4 width wide touch
      rw [pairs_shrink b l,hp,hq,hr]
      grind
    rw [z]
    exact dots_even (restrict_double h l x) (gone a.ij hp hq) (gone a.ik hp hr)
      (gone a.jk hq hr) v w u

end Ternary.Rail
