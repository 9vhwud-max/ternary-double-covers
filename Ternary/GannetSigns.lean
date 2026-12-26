import Ternary.GannetMass

/-! Count signed support vertices, with the root-face multiplicities. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def pos (x : Int) : Nat := if 0 < x then 1 else 0

def tallyPos (r : Point d) (b : Box d) :=
  maskSum d (fun m => pos (raw r b m))

def tallyNeg (r : Point d) (b : Box d) :=
  maskSum d (fun m => pos (-raw r b m))

theorem count (r : Point d) (b : Box d) :
    tallyPos r b + tallyNeg r b = 2^Root.agreement r b ∧
    tallyPos r b = 2^(Root.agreement r b - 1) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    have ⟨ht,hp⟩ := ih r.2 b.2
    have hb := structure_cell r.1 b.1
    unfold tallyPos tallyNeg at *
    simp only [maskSum,Root.agreement]
    change maskSum d (fun m => pos (cell r.1 b.1 false * raw r.2 b.2 m)) +
      maskSum d (fun m => pos (cell r.1 b.1 true * raw r.2 b.2 m)) +
      (maskSum d (fun m => pos (-(cell r.1 b.1 false * raw r.2 b.2 m))) +
      maskSum d (fun m => pos (-(cell r.1 b.1 true * raw r.2 b.2 m)))) = _ ∧
      maskSum d (fun m => pos (cell r.1 b.1 false * raw r.2 b.2 m)) +
      maskSum d (fun m => pos (cell r.1 b.1 true * raw r.2 b.2 m)) = _
    split
    · next e =>
      rw [ite_eq_left e] at hb
      simp only [hb.1,hb.2,Int.one_mul,Int.neg_mul,Int.neg_neg,Nat.pow_succ,
        Nat.add_sub_cancel]
      omega
    · next e =>
      rw [ite_eq_right e] at hb
      have dbl (x : Int) : pos (2*x) = pos x := by unfold pos; split <;> split <;> omega
      have dn (x : Int) : pos (-(2*x)) = pos (-x) := by unfold pos; split <;> split <;> omega
      rcases hb with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
        simp only [u,v,Int.one_mul,Int.zero_mul,Int.neg_zero,show pos 0 = 0 by decide,
          dbl,dn,mask_zero,Nat.zero_add,Nat.add_zero] <;> exact ⟨ht,hp⟩

end Ternary.Gannet
